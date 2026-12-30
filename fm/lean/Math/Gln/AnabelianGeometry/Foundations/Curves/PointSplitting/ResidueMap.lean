import Gln.AnabelianGeometry.Foundations.Curves.PointSplitting.Statement

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData

section
variable {K : Type} [Field K] {k : Type} [Field k] [Algebra k K]

def ConstToResidueField (v : ValuationSubring K) (hv : ∀ a : k, algebraMap k K a ∈ v) :
    k →+* IsLocalRing.ResidueField v :=
  (IsLocalRing.residue v).comp ((algebraMap k K).codRestrict v hv)

theorem resid_eq_residue₂ (v : ValuationSubring K) (b : K) (hb : b ∈ v) :
    resid v b = IsLocalRing.residue v ⟨b, hb⟩ := by
  unfold resid; rw [dif_pos hb]

theorem resid_algebraMap (v : ValuationSubring K) (hv : ∀ a : k, algebraMap k K a ∈ v) (a : k) :
    resid v (algebraMap k K a) = ConstToResidueField v hv a := by
  rw [resid_eq_residue₂ v _ (hv a)]; rfl

theorem constToResidueField_bijective [Finite k] (v : ValuationSubring K) (hv : ∀ a : k, algebraMap k K a ∈ v)
    (hc : Nat.card (IsLocalRing.ResidueField v) = Nat.card k) :
    Function.Bijective (ConstToResidueField v hv) := by
  have : Finite (IsLocalRing.ResidueField v) := by
    apply Nat.finite_of_card_ne_zero
    rw [hc]; exact Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩
  exact (Nat.bijective_iff_injective_and_card _).2 ⟨(ConstToResidueField v hv).injective, hc.symm⟩

def ResidueFieldEquivConst [Finite k] (v : ValuationSubring K) (hv : ∀ a : k, algebraMap k K a ∈ v)
    (hc : Nat.card (IsLocalRing.ResidueField v) = Nat.card k) : IsLocalRing.ResidueField v ≃+* k :=
  (RingEquiv.ofBijective _ (constToResidueField_bijective v hv hc)).symm

theorem constToResidueField_e [Finite k] (v : ValuationSubring K) (hv : ∀ a : k, algebraMap k K a ∈ v)
    (hc : Nat.card (IsLocalRing.ResidueField v) = Nat.card k) (r : IsLocalRing.ResidueField v) :
    ConstToResidueField v hv (ResidueFieldEquivConst v hv hc r) = r :=
  (RingEquiv.ofBijective _ (constToResidueField_bijective v hv hc)).apply_symm_apply r

theorem eq_algebraMap_residueFieldEquivConst [Finite k] (v : ValuationSubring K) (hv : ∀ a : k, algebraMap k K a ∈ v)
    (hc : Nat.card (IsLocalRing.ResidueField v) = Nat.card k)
    (φ : IsLocalRing.ResidueField v →+* AlgebraicClosure k)
    (hφ : ∀ a : k, φ (resid v (algebraMap k K a)) = algebraMap k (AlgebraicClosure k) a)
    (r : IsLocalRing.ResidueField v) :
    φ r = algebraMap k (AlgebraicClosure k) (ResidueFieldEquivConst v hv hc r) := by
  conv_lhs => rw [← constToResidueField_e v hv hc r]
  rw [← hφ, resid_algebraMap v hv]

theorem resid_prod {I : Type} [Fintype I] (v : ValuationSubring K) (h : I → K)
    (hm : ∀ i, h i ∈ v) (x : I → ℕ) :
    resid v (∏ i, h i ^ x i) = ∏ i, resid v (h i) ^ x i := by
  have hmem : (∏ i, h i ^ x i) ∈ v := prod_mem fun i _ => pow_mem (hm i) _
  rw [resid_eq_residue₂ v _ hmem]
  simp_rw [resid_eq_residue₂ v _ (hm _)]
  rw [show (⟨∏ i, h i ^ x i, hmem⟩ : v) = ∏ i, (⟨h i, hm i⟩ : v) ^ x i from Subtype.ext (by simp),
    map_prod]
  simp only [map_pow]

theorem mem_and_resid_ne_zero_of_valuation_eq_one (v : ValuationSubring K) (b : K) (hb : v.valuation b = 1) :
    b ∈ v ∧ resid v b ≠ 0 := by
  have hm : b ∈ v := v.mem_of_valuation_le_one b hb.le
  refine ⟨hm, ?_⟩
  rw [resid_eq_residue₂ v b hm]
  have hu : IsUnit (⟨b, hm⟩ : v) := (v.valuation_eq_one_iff _).2 hb
  exact (hu.map (IsLocalRing.residue v)).ne_zero

end

end Hzk
end G
end PadicSections
