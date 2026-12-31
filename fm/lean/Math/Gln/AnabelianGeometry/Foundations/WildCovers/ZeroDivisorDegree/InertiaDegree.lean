import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.ZeroDivisorDegree.ResidueMapSurjective

namespace PadicSections
namespace Y
open PadicSections.B IsDedekindDomain

section
variable {K F' F : Type} [Field K] [Field F'] [Field F] [Algebra K F'] [Algebra K F]
  [Algebra F' F] [IsScalarTower K F' F] [FiniteDimensional F' F] [CharZero F']
  (P : HPlace K F') [Algebra P.1 F] [IsScalarTower P.1 F' F] [IsDiscreteValuationRing P.1]

attribute [local instance] PadicSections.H.isDedekindDomain_integralClosure_place₃ PadicSections.H.LNormE_frac PadicSections.H.LNormF_fin PadicSections.H.isTorsionFree_place_integralClosure

noncomputable def ConstantInResidueField (c : K) : P.1 ⧸ IsLocalRing.maximalIdeal P.1 :=
  Ideal.Quotient.mk _ ⟨algebraMap K F' c, P.2.1 c⟩

theorem constantInResidueField_bij (hres : ∀ a : F', a ∈ P.1 → ∃ c : K, P.1.valuation (a - algebraMap K F' c) < 1) :
    Function.Bijective (ConstantInResidueField P) := by
  constructor
  · intro c1 c2 h
    by_contra hne
    have hm : (⟨algebraMap K F' c1, P.2.1 c1⟩ : P.1) - ⟨algebraMap K F' c2, P.2.1 c2⟩ ∈
        IsLocalRing.maximalIdeal P.1 := Ideal.Quotient.eq.1 h
    have hc : c1 - c2 ≠ 0 := sub_ne_zero.2 hne
    refine (IsLocalRing.mem_maximalIdeal _).1 hm
      (IsUnit.of_mul_eq_one ⟨algebraMap K F' (c1 - c2)⁻¹, P.2.1 _⟩ ?_)
    apply Subtype.ext
    push_cast
    rw [← map_sub]
    exact mul_inv_cancel₀ ((map_ne_zero _).2 hc)
  · intro m
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective m
    obtain ⟨c, hc⟩ := hres a a.2
    refine ⟨c, Ideal.Quotient.eq.2 ?_⟩
    rw [ValuationSubring.valuation_lt_one_iff]
    push_cast
    rw [Valuation.map_sub_swap]
    exact hc

variable (w : HeightOneSpectrum (integralClosure P.1 F))
  [w.asIdeal.LiesOver (IsLocalRing.maximalIdeal P.1)]

theorem primeQuotientResidueMap_smul (c : K) (n : integralClosure P.1 F ⧸ w.asIdeal) :
    PrimeQuotientResidueMap P w (ConstantInResidueField P c • n) = c • PrimeQuotientResidueMap P w n := by
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective n
  rw [ConstantInResidueField, Algebra.smul_def, Ideal.Quotient.algebraMap_mk_of_liesOver, ← map_mul, primeQuotientResidueMap_mk,
    primeQuotientResidueMap_mk]
  change Submodule.Quotient.mk _ = c • Submodule.Quotient.mk _
  rw [← Submodule.Quotient.mk_smul]
  congr 1
  apply Subtype.ext
  have e1 : ((algebraMap P.1 (integralClosure P.1 F) ⟨algebraMap K F' c, P.2.1 c⟩ :
      integralClosure P.1 F) : F) = algebraMap K F c := by
    rw [IsScalarTower.algebraMap_apply K F' F]
    exact (PadicSections.H.LNormE_alg P _ (P.2.1 c)).symm
  change ((algebraMap P.1 (integralClosure P.1 F) ⟨algebraMap K F' c, P.2.1 c⟩ :
      integralClosure P.1 F) : F) * (s : F) = c • (s : F)
  rw [e1, Algebra.smul_def]

theorem placeOver_deg_eq_inertiaDegree (hres : ∀ a : F', a ∈ P.1 → ∃ c : K, P.1.valuation (a - algebraMap K F' c) < 1) :
    (PadicSections.H.LNormE_Q P w).deg =
      Module.finrank (P.1 ⧸ IsLocalRing.maximalIdeal P.1) (integralClosure P.1 F ⧸ w.asIdeal) := by
  let e := AddEquiv.ofBijective (PrimeQuotientResidueMap P w) ⟨primeQuotientResidueMap_inj P w, primeQuotientResidueMap_surjective P w⟩
  have hc : ∀ (c : K) m, e.symm (c • m) = ConstantInResidueField P c • e.symm m := by
    intro c m
    apply e.injective
    rw [AddEquiv.apply_symm_apply]
    change c • m = PrimeQuotientResidueMap P w (ConstantInResidueField P c • e.symm m)
    rw [primeQuotientResidueMap_smul]
    change c • m = c • e (e.symm m)
    rw [AddEquiv.apply_symm_apply]
  unfold HPlace.deg Module.finrank
  exact congrArg Cardinal.toNat (rank_eq_of_equiv_equiv (ConstantInResidueField P) e.symm (constantInResidueField_bij P hres) hc)

end
end Y
end PadicSections
