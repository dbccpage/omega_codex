import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLQuotient.AdmissibleSubgroups
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AdditiveRelation.InfiniteConstants
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesAboveCount.InertiaFixesConstants

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

variable {K : Type} [Field K] (p l : ℕ)

theorem fixes_constants_of_mem_geometricProLKernelSet [Fact p.Prime] [CharP K p] {X : Cv K} (hX : FiniteDimensional K X.F) {g : HE.GK K}
    (hg : g ∈ GeometricProLKernelSet p l X) :
    ∀ c ∈ HE.kSet (K := K) p, g c = c := by
  rintro c ⟨n, hn, hc⟩
  set R : Set (HE.Cl K) := {y | y ^ p ^ n = y} with hRdef
  have hq : 2 ≤ p ^ n := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
  have hR : R.Finite := InfinitelyManyPlacesLemmas.fix_fin hq
  haveI : FiniteDimensional K X.F := hX
  haveI : Finite R := hR.to_subtype
  set E := IntermediateField.adjoin K R
  haveI : FiniteDimensional K E :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  let U : Subgroup (HE.GK K) := X.G ⊓ fixingSubgroup (HE.GK K) R
  have hU : IsAdmissibleSubgroup p l X U := by
    refine ⟨?_, inf_le_left, ?_, ?_, ?_⟩
    · apply Subgroup.isOpen_mono (H₁ := (X.F ⊔ E).fixingSubgroup) _ (X.F ⊔ E).fixingSubgroup_isOpen
      intro σ hσ
      rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
      refine ⟨(IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => hσ x (le_sup_left (b := E) hx),
        (mem_fixingSubgroup_iff _).2 fun y hy => ?_⟩
      rw [AlgEquiv.smul_def]
      exact hσ y (le_sup_right (a := X.F) (IntermediateField.subset_adjoin K R hy))
    · intro h hh u hu
      refine ⟨X.G.mul_mem (X.G.mul_mem hh hu.1) (X.G.inv_mem hh), (mem_fixingSubgroup_iff _).2 fun y hy => ?_⟩
      have hy' : h⁻¹ • y ∈ R := by
        rw [AlgEquiv.smul_def]
        change (h⁻¹ y) ^ p ^ n = h⁻¹ y
        rw [← map_pow, show y ^ p ^ n = y from hy]
      have h2 := (mem_fixingSubgroup_iff _).1 hu.2 _ hy'
      rw [mul_smul, mul_smul, h2, ← mul_smul, mul_inv_cancel, one_smul]
    · intro w _ i hi hin
      refine ⟨hi, (mem_fixingSubgroup_iff _).2 fun y hy => ?_⟩
      rw [AlgEquiv.smul_def]
      exact inertiaFixesConstants_holds p K i w hin y ⟨n, hn, hy⟩
    · intro h hh
      refine ⟨0, ?_⟩
      simp only [pow_zero, pow_one]
      refine ⟨hh.1, (mem_fixingSubgroup_iff _).2 fun y hy => ?_⟩
      rw [AlgEquiv.smul_def]
      exact hh.2 y ⟨n, hn, hy⟩
  have h3 := (mem_geometricProLKernelSet_iff p l).1 hg U hU
  have h4 := (mem_fixingSubgroup_iff _).1 h3.2 c hc
  rwa [AlgEquiv.smul_def] at h4


end AffineCurveCorrespondences
end G
end PadicSections
