import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.KummerSelmerCount.Defs

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem card_quotient_range_zsmul_eq_card_ker {A : Type} [AddCommGroup A] [Finite A] (n : ℤ) :
    Nat.card (A ⧸ (zsmulAddGroupHom n : A →+ A).range) =
      Nat.card (zsmulAddGroupHom n : A →+ A).ker := by
  set f := (zsmulAddGroupHom n : A →+ A)
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.range
  have h2 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker
  have h3 : Nat.card (A ⧸ f.ker) = Nat.card f.range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv
  rw [h3] at h2
  have hpos : 0 < Nat.card f.range := Nat.card_pos
  have : Nat.card (A ⧸ f.range) * Nat.card f.range = Nat.card f.ker * Nat.card f.range := by
    rw [← h1, h2, mul_comm]
  exact Nat.eq_of_mul_eq_mul_right hpos this

theorem card_pic0Tors_eq_card_ker_zsmul {ka K : Type} [Field ka] [Field K] [Algebra ka K] (n : ℕ) :
    Nat.card (B.Pic0Tors ka K n) =
      Nat.card (zsmulAddGroupHom (n : ℤ) : B.PicardZero ka K →+ B.PicardZero ka K).ker := by
  have h : B.Pic0Tors ka K n = (zsmulAddGroupHom (n : ℤ) : B.PicardZero ka K →+ B.PicardZero ka K).ker := by
    ext x
    simp [B.Pic0Tors, natCast_zsmul]
  rw [h]

theorem finite_pic0_of_baseP_of_finP {ka K : Type} [Field ka] [Field K] [Algebra ka K]
    (hB : FunctionFieldBasicProperties ka K) (hF : DivisorPlaceFiniteness ka K) : Finite (B.PicardZero ka K) := by
  obtain ⟨S, hS⟩ := hF.2.1 0
  let T := {D : B.HDiv ka K // D ∈ S ∧ D.deg = 0}
  have : Finite T := by
    refine Finite.of_injective (fun D : T => (⟨D.1, D.2.1⟩ : S)) ?_
    intro a b h
    have h' : a.1 = b.1 := Subtype.mk.inj h
    exact Subtype.ext h'
  refine Finite.of_surjective (fun D : T =>
    (QuotientAddGroup.mk (⟨D.1, D.2.2⟩ : B.DegreeZeroDivisors ka K) : B.PicardZero ka K)) ?_
  intro c
  induction c using QuotientAddGroup.induction_on with
  | H D =>
    have hD0 : (D : B.HDiv ka K).deg = 0 := D.2
    obtain ⟨D', hD'S, f, hf, hdiv⟩ := hS D hD0
    have h1 : (D.1 - D').deg = 0 := hB.2.2.2.2.2.1 f _ hf hdiv
    have h2 : (D.1 - D').deg = D.1.deg - D'.deg := (B.degHom ka K).map_sub D.1 D'
    have hdeg' : D'.deg = 0 := by omega
    refine ⟨⟨D', hD'S, hdeg'⟩, ?_⟩
    apply QuotientAddGroup.eq.2
    show -(⟨D', _⟩ : B.DegreeZeroDivisors ka K) + D ∈ (B.Prin ka K).addSubgroupOf (B.DegreeZeroDivisors ka K)
    rw [AddSubgroup.mem_addSubgroupOf]
    have : ((-(⟨D', hdeg'⟩ : B.DegreeZeroDivisors ka K) + D : B.DegreeZeroDivisors ka K) : B.HDiv ka K) = D.1 - D' := by
      simp [neg_add_eq_sub]
    rw [this]
    exact ⟨f, hf, hdiv⟩

theorem tameCharacterCount_of (hR : ArtinReciprocityCharacters) (hI : ChebotarevGaloisCharacterUnique) (hB : Base) (hF : FunctionFieldDivisorFiniteness) (hH : HeckeCharacterCountUpperBound)
    (hS : SelmerGroupCardLowerBound) (hK : KummerSelmerInjection) : TameCharacterCount := by
  intro l p _ hp hlp ka K _ _ _ _ _ hKf M n norms_le_uniformBound
  obtain ⟨hfin, hcard⟩ := hH l p hp hlp ka K hKf M n norms_le_uniformBound
  have hBP := hB ka K hKf
  choose t ht using hBP.1
  have ht0 : ∀ V, t V ≠ 0 := fun V h0 => by
    have := B.Voc_unif_ne_zero V (ht V)
    rw [h0, map_zero] at this
    exact this rfl
  let pi : B.HPlace ka K → Kˣ := fun V => Units.mk0 (t V) (ht0 V)
  have hpi : ∀ V, B.IsUnif V (pi V : K) := fun V => ht V
  have hR' := hR l p hp hlp ka K hKf pi hpi M n norms_le_uniformBound.1 (Or.inl norms_le_uniformBound.2.1)
  have hFiniteAdelicSubgroup : (GaloisCharacterSet l M n).Finite := by
    haveI : Finite (HeckeCharacterSet l M n) := hfin.to_subtype
    let f : GaloisCharacterSet l M n → HeckeCharacterSet l M n := fun et =>
      ⟨(hR' et.1 et.2).choose, (hR' et.1 et.2).choose_spec.1⟩
    have hf : ∀ et, GalOf pi M (f et : Ide ka K →* (PadicAlgCl l)ˣ) et.1 := fun et =>
      (hR' et.1 et.2).choose_spec.2
    have inj : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      have hb := hf b
      rw [← hab] at hb
      exact hI l p hp hlp ka K hKf pi hpi M _ _ _ (hf a) hb
    haveI : Finite (GaloisCharacterSet l M n) := Finite.of_injective f inj
    exact Set.toFinite _
  obtain ⟨-, hScard⟩ := hS p hp ka K hKf M n norms_le_uniformBound
  have hk := hK l p hp hlp ka K hKf M n norms_le_uniformBound hFiniteAdelicSubgroup
  haveI := finite_pic0_of_baseP_of_finP hBP (hF ka K hKf)
  have hq : Nat.card (PicZeroModN ka K n) = Nat.card (B.Pic0Tors ka K n) := by
    rw [card_pic0Tors_eq_card_ker_zsmul]; exact card_quotient_range_zsmul_eq_card_ker (n : ℤ)
  refine ⟨hfin, ?_⟩
  calc Nat.card (HeckeCharacterSet l M n) ≤ n * Nat.card (PicZeroModN ka K n) * n ^ (M.card - 1) := hcard
    _ = n * Nat.card (B.Pic0Tors ka K n) * n ^ (M.card - 1) := by rw [hq]
    _ ≤ Nat.card (KummerSelmerGroup ka K M n) := hScard
    _ ≤ Nat.card (GaloisCharacterSet l M n) := hk

end FunctionFieldLFunctionRoots
end G
end PadicSections
