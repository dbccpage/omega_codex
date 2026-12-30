import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.PicardAction

noncomputable section

namespace PadicSections
namespace G
namespace PicardTorsionDescent

open B UltralimitFunctionField PicZeroMapGaloisAction

variable {k1 KK F1 F : Type} [Field k1] [Field KK] [Field F1] [Field F]
  [Algebra k1 KK] [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F]
  [IsScalarTower k1 KK F] [IsScalarTower k1 F1 F]

def toPic (K F : Type) [Field K] [Field F] [Algebra K F] : PicardZero K F →+ Pic K F :=
  QuotientAddGroup.map _ _ (DegreeZeroDivisors K F).subtype fun D hD => by
    rw [AddSubgroup.mem_comap]
    exact AddSubgroup.mem_addSubgroupOf.1 hD

theorem phi_surj (hM : IsModel k1 KK F1 F) (hc : Countable k1) (hu : Uncountable KK) (g : ℤ)
    (hg : IsGenus k1 F1 g) (e : HPlace k1 F1 → HPlace KK F) (he : ∀ x, Over x (e x))
    (hdeg1 : ∀ V : HPlace k1 F1, V.deg = 1) (hdeg : ∀ V : HPlace KK F, V.deg = 1)
    (hprin : Prin KK F ≤ DegreeZeroDivisors KK F) (c : PicardZero KK F)
    (hfin : (Set.range fun s : {σ : F ≃ₐ[F1] F // σ ∈ GG KK F1 F} => act hdeg s.1 s.2 c).Finite) :
    ∃ x, phi hM g hg e he hdeg1 hdeg x = c := by
  have hC4 := invariantDivisorClasses_of_constantExtension (place_extension_of_linearDisjoint (linearIndependent_algebraMap_model hM)) UltralimitFunctionField.transitive_on_places_off_rational_points hM hc hu e he
  induction c using QuotientAddGroup.induction_on with
  | H D =>
    have hsub : {c : Pic KK F | ∃ σ, ∃ hσ : σ ∈ GG KK F1 F,
        c = QuotientAddGroup.mk ((D : HDiv KK F).mapDomain (galoisActPlace σ hσ))} ⊆
        toPic KK F '' (Set.range fun s : {σ : F ≃ₐ[F1] F // σ ∈ GG KK F1 F} =>
          act hdeg s.1 s.2 (QuotientAddGroup.mk D)) := by
      rintro c ⟨σ, hσ, rfl⟩
      exact ⟨act hdeg σ hσ (QuotientAddGroup.mk D), ⟨⟨σ, hσ⟩, rfl⟩, rfl⟩
    obtain ⟨D1, hD1⟩ := hC4 (D : HDiv KK F) ((hfin.image _).subset hsub)
    have hdeg0 : HDiv.deg D1 = 0 := by
      have h1 : HDiv.deg ((D : HDiv KK F) - D1.mapDomain e) = 0 :=
        AddMonoidHom.mem_ker.1 (hprin hD1)
      have h2 : HDiv.deg (D : HDiv KK F) = 0 := AddMonoidHom.mem_ker.1 D.2
      have h3 : HDiv.deg ((D : HDiv KK F) - D1.mapDomain e) =
          HDiv.deg (D : HDiv KK F) - HDiv.deg (D1.mapDomain e) := (degHom KK F).map_sub _ _
      rw [← PrincipalUnderConstantExtension.deg_map hdeg1 hdeg e D1]
      linarith
    refine ⟨QuotientAddGroup.mk ⟨D1, AddMonoidHom.mem_ker.2 hdeg0⟩, ?_⟩
    rw [phi_mk, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_add,
      AddSubgroup.coe_neg, coe_mapDegreeZeroDivisor, neg_add_eq_sub]
    exact hD1

end PicardTorsionDescent
end G
end PadicSections

namespace PadicSections
namespace G
namespace PicardTorsionDescent

open B UltralimitFunctionField PicZeroMapGaloisAction

variable {k1 KK F1 F : Type} [Field k1] [Field KK] [Field F1] [Field F]
  [Algebra k1 KK] [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F]
  [IsScalarTower k1 KK F] [IsScalarTower k1 F1 F]

theorem descent (hM : IsModel k1 KK F1 F) (hc : Countable k1) (hu : Uncountable KK) (g : ℤ)
    (hg : IsGenus k1 F1 g) (hP : PicHyp KK F) :
    PicHyp k1 F1 ∧ ∀ N : ℕ, 1 ≤ N → Nat.card (Pic0Tors k1 F1 N) = Nat.card (Pic0Tors KK F N) := by
  have hC1 := place_extension_of_linearDisjoint (linearIndependent_algebraMap_model hM) hM
  choose e he using fun x => (hC1.1 x).exists
  have hC2 := finrank_and_genus_eq_of_constant_extension (k1 := k1) (KK := KK) (F1 := F1) (F := F) hM e he
  have hgF : IsGenus KK F g := (hC2.2 g).1 hg
  obtain ⟨hdeg1, -⟩ := riemann_roch_input_of_genus g k1 F1 hM.1 hM.2.2.1 hg
  obtain ⟨hdeg, -, -, -, hprin, -⟩ := riemann_roch_input_of_genus g KK F hM.2.1 hM.2.2.2.1 hgF
  have hinj := phi_inj hM g hg e he hdeg1 hdeg
  have hsurj := fun c hfin => phi_surj hM hc hu g hg e he hdeg1 hdeg hprin c hfin
  have tors : ∀ N, 1 ≤ N → ∃ f : Pic0Tors k1 F1 N → Pic0Tors KK F N, Function.Bijective f := by
    intro N hN
    haveI := hP.fin N hN
    refine ⟨fun x => ⟨phi hM g hg e he hdeg1 hdeg x, ?_⟩, ?_, ?_⟩
    · show N • phi hM g hg e he hdeg1 hdeg x = 0
      rw [← map_nsmul, show N • (x : PicardZero k1 F1) = 0 from x.2, map_zero]
    · intro x y hxy
      exact Subtype.ext (hinj (congrArg Subtype.val hxy))
    · intro c
      have hfin : (Set.range fun s : {σ : F ≃ₐ[F1] F // σ ∈ GG KK F1 F} =>
          act hdeg s.1 s.2 c).Finite := by
        refine (Set.toFinite (Pic0Tors KK F N : Set (PicardZero KK F))).subset ?_
        rintro _ ⟨s, rfl⟩
        show N • act hdeg s.1 s.2 c = 0
        rw [← map_nsmul, show N • (c : PicardZero KK F) = 0 from c.2, map_zero]
      obtain ⟨x, hx⟩ := hsurj c hfin
      refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
      show N • x = 0
      apply hinj
      rw [map_nsmul, hx, map_zero]
      exact c.2
  refine ⟨⟨fun N hN x => ?_, fun N hN => ?_⟩, fun N hN => ?_⟩
  · obtain ⟨y, hy⟩ := hP.div N hN (phi hM g hg e he hdeg1 hdeg x)
    haveI := hP.fin N hN
    have hfin : (Set.range fun s : {σ : F ≃ₐ[F1] F // σ ∈ GG KK F1 F} =>
        act hdeg s.1 s.2 y).Finite := by
      refine ((Set.toFinite (Pic0Tors KK F N : Set (PicardZero KK F))).image fun w => y + w).subset ?_
      rintro _ ⟨s, rfl⟩
      refine ⟨act hdeg s.1 s.2 y - y, ?_, by abel⟩
      show N • (act hdeg s.1 s.2 y - y) = 0
      rw [smul_sub, ← map_nsmul, hy, act_phi, sub_self]
    obtain ⟨y1, hy1⟩ := hsurj y hfin
    exact ⟨y1, hinj (by rw [map_nsmul, hy1, hy])⟩
  · obtain ⟨f, hf⟩ := tors N hN
    haveI := hP.fin N hN
    exact Finite.of_injective f hf.1
  · obtain ⟨f, hf⟩ := tors N hN
    exact Nat.card_eq_of_bijective f hf

end PicardTorsionDescent
end G
end PadicSections
