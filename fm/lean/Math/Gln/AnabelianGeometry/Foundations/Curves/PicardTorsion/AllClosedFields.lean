import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.PicardMap
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.CountableModel
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.Statement

noncomputable section
namespace PadicSections
namespace G
namespace PicardTorsionClosedField
open PadicSections.B UltralimitFunctionField

theorem core (K F : Type) [Field K] [Field F] [Algebra K F] (hK : IsAlgClosed K)
    (hF : IsFunField K F) (S : Set (PicardZero K F)) (hS : S.Countable) :
    ∃ (k1 F1 : Type) (_ : Field k1) (_ : Field F1) (_ : Algebra k1 F1),
      IsAlgClosed k1 ∧ Countable k1 ∧ IsFunField k1 F1 ∧ (∀ p, CharP K p → CharP k1 p) ∧
      (∀ g : ℤ, IsGenus K F g → IsGenus k1 F1 g) ∧
      ∃ φ : PicardZero k1 F1 →+ PicardZero K F, Function.Injective φ ∧ S ⊆ Set.range φ := by
  classical
  let rep : PicardZero K F → DegreeZeroDivisors K F := fun x => Quotient.out x
  let Z : Set (HPlace K F) := ⋃ x ∈ S, ((rep x : HDiv K F).support : Set (HPlace K F))
  have hZ : Z.Countable := hS.biUnion fun x _ => Finset.countable_toSet _
  obtain ⟨k1, F1, i1, i2, i3, i4, i5, i6, i7, i8, hM, hk1c, -, hoff⟩ :=
    ConstantExtensionModelExists.c0 K F hK hF ∅ Z Set.countable_empty hZ
  refine ⟨k1, F1, i1, i2, i4, hM.1, hk1c, hM.2.2.1, ?_, ?_, PicardMapConstantExtension.picMap hM,
    PicardMapConstantExtension.picMap_inj hM, ?_⟩
  · intro p hp
    exact (RingHom.charP_iff_charP (algebraMap k1 K) p).2 hp
  · intro g hg
    exact ((finrank_and_genus_eq_of_constant_extension hM (PicardMapConstantExtension.ext hM) (PicardMapConstantExtension.ext_over hM)).2 g).2 hg
  · intro x hx
    have h := PicardMapConstantExtension.picMap_range hM (rep x)
      (fun V hV hV' => hoff V (Set.mem_biUnion hx hV) hV')
    have hx' : (QuotientAddGroup.mk (rep x) : PicardZero K F) = x := Quotient.out_eq x
    rwa [hx'] at h

theorem picAll (hA : UltralimitFunctionField.PicAny) : UltralimitFunctionField.PicAll := by
  intro K F _ _ _ p l g hK hp hpK hl hlp hF hg
  have hfin : ∀ N : ℕ, 1 ≤ N → Finite (Pic0Tors K F N) := by
    intro N hN
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    let emb := Infinite.natEmbedding (Pic0Tors K F N)
    obtain ⟨k1, F1, _, _, _, hk, hkc, hF1, hch, hgen, φ, hφ, hS⟩ :=
      core K F hK hF (Set.range fun n => (emb n : PicardZero K F)) (Set.countable_range _)
    have hP := (hA k1 F1 p l g hk hkc hp (hch p hpK) hl hlp hF1 (hgen g hg)).1
    choose c hc using fun n => hS ⟨n, rfl⟩
    have hct : ∀ n, c n ∈ Pic0Tors k1 F1 N := by
      intro n
      show N • c n = 0
      apply hφ
      rw [map_nsmul, map_zero, hc]
      exact (emb n).2
    haveI := hP.2 N hN
    have hinj : Function.Injective (fun n => (⟨c n, hct n⟩ : Pic0Tors k1 F1 N)) := by
      intro a b hab
      have h1 : c a = c b := congrArg Subtype.val hab
      have h2 : (emb a : PicardZero K F) = emb b := (hc a).symm.trans ((congrArg φ h1).trans (hc b))
      exact emb.injective (Subtype.ext h2)
    haveI := Finite.of_injective _ hinj
    exact not_finite ℕ
  refine ⟨⟨fun N hN x => ?_, hfin⟩, ?_⟩
  · obtain ⟨k1, F1, _, _, _, hk, hkc, hF1, hch, hgen, φ, hφ, hS⟩ :=
      core K F hK hF {x} (Set.countable_singleton x)
    have hP := (hA k1 F1 p l g hk hkc hp (hch p hpK) hl hlp hF1 (hgen g hg)).1
    obtain ⟨c, hc⟩ := hS (Set.mem_singleton x)
    obtain ⟨y, hy⟩ := hP.1 N hN c
    exact ⟨φ y, by rw [← map_nsmul, hy, hc]⟩
  · haveI := hfin l hl.one_lt.le
    obtain ⟨k1, F1, _, _, _, hk, hkc, hF1, hch, hgen, φ, hφ, hS⟩ :=
      core K F hK hF (Pic0Tors K F l : Set (PicardZero K F)) (Set.toFinite _).countable
    have hA1 := (hA k1 F1 p l g hk hkc hp (hch p hpK) hl hlp hF1 (hgen g hg)).2
    rw [← hA1]
    have hmem : ∀ c : Pic0Tors k1 F1 l, φ c ∈ Pic0Tors K F l := by
      intro c
      show l • φ c = 0
      rw [← map_nsmul]
      have h : l • (c : PicardZero k1 F1) = 0 := c.2
      rw [h, map_zero]
    refine (Nat.card_eq_of_bijective (fun c : Pic0Tors k1 F1 l => (⟨φ c, hmem c⟩ : Pic0Tors K F l)) ⟨?_, ?_⟩).symm
    · intro a b hab
      exact Subtype.ext (hφ (congrArg Subtype.val hab))
    · intro x
      obtain ⟨c, hc⟩ := hS x.2
      have hct : c ∈ Pic0Tors k1 F1 l := by
        show l • c = 0
        apply hφ
        rw [map_nsmul, map_zero, hc]
        exact x.2
      exact ⟨⟨c, hct⟩, Subtype.ext hc⟩

end PicardTorsionClosedField
end G
end PadicSections
