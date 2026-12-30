import Gln.ArtinConjecture.GaloisFields.Analysis.WhitneyForms.Statement
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Topology.Algebra.Module.Alternating.Topology
set_option autoImplicit false
open scoped ContDiff
open Filter
noncomputable section
namespace ArtinGaloisProofs.WhitneyFormSplit

section
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

def alternatingSmulRightCLM (c : V) : (E [⋀^Fin n]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin n]→L[ℝ] V) :=
  ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E ℝ V (Fin n) ((1 : ℝ →L[ℝ] ℝ).smulRight c)

theorem alternatingSmulRightCLM_apply (c : V) (f : E [⋀^Fin n]→L[ℝ] ℝ) : alternatingSmulRightCLM c f = f.smulRight c := by
  ext v; simp [alternatingSmulRightCLM]

theorem extDeriv_fin {τ : Type} (T : Finset τ) (G : τ → E → E [⋀^Fin n]→L[ℝ] ℝ) (c : τ → V) {x : E}
    (hG : ∀ i ∈ T, DifferentiableAt ℝ (G i) x) (v : Fin (n + 1) → E) :
    extDeriv (fun y => ∑ i ∈ T, (G i y).smulRight (c i)) x v = ∑ i ∈ T, extDeriv (G i) x v • c i := by
  have e : (fun y => ∑ i ∈ T, (G i y).smulRight (c i)) = fun y => ∑ i ∈ T, alternatingSmulRightCLM (c i) (G i y) := by
    funext y; simp only [alternatingSmulRightCLM_apply]
  rw [e]
  have hf : fderiv ℝ (fun y => ∑ i ∈ T, alternatingSmulRightCLM (c i) (G i y)) x = ∑ i ∈ T, (alternatingSmulRightCLM (c i)).comp (fderiv ℝ (G i) x) := by
    have hdi : ∀ i ∈ T, DifferentiableAt ℝ (fun y => alternatingSmulRightCLM (c i) (G i y)) x := fun i hi =>
      (alternatingSmulRightCLM (c i)).differentiableAt.comp x (hG i hi)
    rw [fderiv_fun_sum hdi]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact ((alternatingSmulRightCLM (c i)).hasFDerivAt.comp x (hG i hi).hasFDerivAt).fderiv
  simp only [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, hf, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
    alternatingSmulRightCLM_apply]
  rw [ContinuousAlternatingMap.sum_apply, Finset.smul_sum]
  simp only [ContinuousAlternatingMap.smulRight_apply, smul_assoc]
end

theorem locallyFiniteFormSums_holds : LocallyFiniteFormSums := by
  intro E V _ _ _ _ _ τ s n hs G c hG hl
  have key : ∀ x ∈ s, ∃ T : Finset τ, (fun y => ∑ᶠ i, (G i y).smulRight (c i)) =ᶠ[nhds x]
      (fun y => ∑ i ∈ T, (G i y).smulRight (c i)) ∧ ∀ i ∉ T, G i =ᶠ[nhds x] fun _ => 0 := by
    intro x hx
    obtain ⟨U, hU, hf⟩ := hl x hx
    refine ⟨hf.toFinset, ?_, fun i hi => ?_⟩
    · filter_upwards [hU] with y hy
      refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
      rw [Set.Finite.coe_toFinset]
      refine ⟨y, hy, fun h => hi ?_⟩
      simp only [h]
      ext v; simp
    · filter_upwards [hU] with y hy
      by_contra h
      exact hi (hf.mem_toFinset.2 ⟨y, hy, h⟩)
  have hd : ∀ x ∈ s, ∀ T : Finset τ, ContDiffAt ℝ ∞ (fun y => ∑ i ∈ T, (G i y).smulRight (c i)) x := by
    intro x hx T
    have e : (fun y => ∑ i ∈ T, (G i y).smulRight (c i)) = fun y => ∑ i ∈ T, alternatingSmulRightCLM (c i) (G i y) := by
      funext y; simp only [alternatingSmulRightCLM_apply]
    rw [e]
    exact ContDiffAt.sum fun i _ => by
      have h := ((alternatingSmulRightCLM (c i)).contDiff (n := ∞)).contDiffAt.comp x ((hG i).contDiffAt (hs.mem_nhds hx))
      exact h
  refine ⟨fun x hx => ?_, fun x hx v => ?_⟩
  · obtain ⟨T, hT, -⟩ := key x hx
    exact ((hd x hx T).congr_of_eventuallyEq hT).contDiffWithinAt
  · obtain ⟨T, hT, hz⟩ := key x hx
    rw [hT.extDeriv_eq, extDeriv_fin T G c fun i _ =>
      ((hG i).contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp)]
    refine (finsum_eq_sum_of_support_subset _ fun i hi => ?_).symm
    by_contra hiT
    apply hi
    show extDeriv (G i) x v • c i = 0
    rw [(hz i hiT).extDeriv_eq]
    simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

end ArtinGaloisProofs.WhitneyFormSplit
