import Mathlib
noncomputable section
open Classical TensorProduct
namespace PadicSections.G.FreeModuleAdicCompleteness

section S
variable {W T : Type} [CommRing W] [AddCommGroup T] [Module W T] {ι : Type} [Fintype ι] (B : Module.Basis ι W T) (p : W)

include B in
theorem free_eq_zero_of_smul_eq_zero (hnz : ∀ a : W, p * a = 0 → a = 0) (t : T) (h : p • t = 0) : t = 0 := by
  apply B.equivFun.injective
  funext i
  have := congrFun (congrArg B.equivFun h) i
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, map_zero, Pi.zero_apply] at this
  simp [hnz _ this]

include B in
theorem eq_zero_of_forall_exists_eq_pow_smul (hsep : ∀ y : W, (∀ n, ∃ b, y = p ^ n * b) → y = 0) (y : T)
    (h : ∀ n : ℕ, ∃ b : T, y = p ^ n • b) : y = 0 := by
  apply B.equivFun.injective
  funext i
  simp only [map_zero, Pi.zero_apply]
  apply hsep
  intro n
  obtain ⟨b, hb⟩ := h n
  refine ⟨B.equivFun b i, ?_⟩
  have := congrFun (congrArg B.equivFun hb) i
  simpa using this

include B in
theorem free_exists_adic_series_sum (hcpl : ∀ a : ℕ → W, ∃ s, ∀ N, ∃ b, s = ∑ n ∈ Finset.range N, p ^ n * a n + p ^ N * b)
    (a : ℕ → T) : ∃ s : T, ∀ N, ∃ b : T, s = ∑ n ∈ Finset.range N, p ^ n • a n + p ^ N • b := by
  have h := fun i => hcpl (fun n => B.equivFun (a n) i)
  choose s hs using h
  choose bb hbb using hs
  refine ⟨B.equivFun.symm s, fun N => ⟨B.equivFun.symm (fun i => bb i N), ?_⟩⟩
  apply B.equivFun.injective
  funext i
  simp only [LinearEquiv.apply_symm_apply, map_add, map_sum, map_smul, Finset.sum_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  exact hbb i N
end S
end PadicSections.G.FreeModuleAdicCompleteness
