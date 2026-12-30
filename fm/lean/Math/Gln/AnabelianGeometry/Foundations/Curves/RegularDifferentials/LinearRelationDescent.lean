import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.DiagonalVanishing

noncomputable section

open Classical

namespace PadicSections.G.Mv.RiemannRochProductSolution

open PadicSections.G.ThetaVarieties PadicSections.B

theorem sol {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] (L : Subfield Ω) {q : ℕ}
    (ev : V →ₗ[Ω] (Fin q → Ω)) (hinj : Function.Injective ev) {ι : Type} [Fintype ι]
    (x₀ : V) (x : ι → V) (h₀ : ∀ j, ev x₀ j ∈ L) (hx : ∀ k j, ev (x k) j ∈ L)
    (c : ι → Ω) (hc : x₀ = ∑ k, c k • x k) :
    ∃ c' : ι → Ω, (∀ k, c' k ∈ L) ∧ x₀ = ∑ k, c' k • x k := by
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap L Ω)
    (LinearMap.ker_eq_bot.2 (FaithfulSMul.algebraMap_injective L Ω))
  have hπa : ∀ a : L, π (a : Ω) = a := fun a => by
    have := LinearMap.congr_fun hπ a
    exact this
  have hπl : ∀ (d : Ω), d ∈ L → ∀ y : Ω, ((π (y * d) : L) : Ω) = (π y : Ω) * d := by
    intro d hd y
    have e : y * d = (⟨d, hd⟩ : L) • y := by
      rw [Subfield.smul_def]; simp [mul_comm]
    rw [e, map_smul, smul_eq_mul]; simp [mul_comm]
  refine ⟨fun k => (π (c k) : Ω), fun k => (π (c k)).2, ?_⟩
  apply hinj
  funext j
  have h1 : ev x₀ j = ∑ k, c k * ev (x k) j := by
    rw [hc, map_sum]; simp
  rw [map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h2 : ((π (ev x₀ j) : L) : Ω) = ev x₀ j := by
    have := hπa ⟨ev x₀ j, h₀ j⟩
    rw [this]
  rw [← h2, h1, map_sum]
  push_cast
  exact Finset.sum_congr rfl (fun k _ => hπl _ (hx k j) _)

theorem mul_mem_riemannRochSpace_add₅ {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} {D D' : C.Dv}
    {f f' : C.F} (hf : f ∈ LSp D) (hf' : f' ∈ LSp D') : f * f' ∈ LSp (D + D') := by
  rw [PadicSections.G.mem_riemannRochSpace_iff_inL₃] at hf hf' ⊢
  intro V t ht
  have h1 := hf V t ht
  have h2 := hf' V t ht
  rw [map_mul, Finsupp.add_apply, neg_add, zpow_add₀ (Voc_unif_ne_zero V ht)]
  exact mul_le_mul' h1 h2

end PadicSections.G.Mv.RiemannRochProductSolution
