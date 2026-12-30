import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Lemmas

open Matrix Function Complex Module Topology
open GaussianFoundations.Lie (IsLie Exp Ad diff dmap)
open ModelCorollaries.Statement (Rep)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Unique.McMullenTheorem₂
attribute [local instance 100] LieRing.ofAssociativeRing
variable {d d' r l : ℕ} {T : RealCoordinateSpace₂ r → Mat d} {T' : RealCoordinateSpace₂ r → Mat d'} {a : Fin l → RealWeightSpace r} {H : RealCoordinateSpace₂ r}

theorem mem_weightSpace_iff_mulVec {μ : RealWeightSpace r} {v} : v ∈ sp T μ ↔ ∀ Z, T Z *ᵥ v = (μ Z : ℂ) • v := by
  simp [sp, Submodule.mem_iInf]

theorem cone_eval (p : ∀ i, 0 < a i H) {c : RealWeightSpace r} (m : c ∈ cone a) : c = 0 ∨ 0 < c H := by
  induction m using AddSubmonoid.closure_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact .inr (p i)
  | zero => exact .inl rfl
  | add x y _ _ hx hy =>
    rcases hx with rfl | hx
    · simpa using hy
    rcases hy with rfl | hy
    · exact .inr (by simpa using hx)
    exact .inr (add_pos hx hy)

theorem coef_eq (h14 : St_wt) {c c' : RealWeightSpace r →₀ ℂ} (h : ∀ Z, (c.sum fun μ x => x * exp (μ Z * I)) = c'.sum fun μ x => x * exp (μ Z * I)) : c = c' := by
  refine (h14 r).1 (funext fun Z => ?_)
  simpa [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply] using h Z

theorem mult_eq (h14 : St_wt) (t : Toral T) (t' : Toral T') (h : ∀ Z, (NormedSpace.exp (I • T Z)).trace = (NormedSpace.exp (I • T' Z)).trace) (μ : RealWeightSpace r) :
    finrank ℂ (sp T μ) = finrank ℂ (sp T' μ) := by
  obtain ⟨c, e, k⟩ := ((h14 r).2 d T t).2.2 1 fun _ => .one_left _
  obtain ⟨c', e', k'⟩ := ((h14 r).2 d' T' t').2.2 1 fun _ => .one_left _
  obtain rfl : c = c' := coef_eq h14 fun Z => by rw [← e, ← e', one_mul, one_mul, h]
  have := (k μ 1 (by simp)).symm.trans (k' μ 1 (by simp))
  simpa using this

theorem ne_bot_of_mult {μ : RealWeightSpace r} (h : finrank ℂ (sp T μ) = finrank ℂ (sp T' μ)) (n : sp T μ ≠ ⊥) : sp T' μ ≠ ⊥ := fun e =>
  n (Submodule.finrank_eq_zero.1 (by rw [h, e, finrank_bot]))

theorem ne_bot_of_mem {μ : RealWeightSpace r} {v} (m : v ∈ sp T μ) (n : v ≠ 0) : sp T μ ≠ ⊥ := fun e => n (by simpa [e] using m)

theorem eq_of_cones {l' : ℕ} {a' : Fin l' → RealWeightSpace r} (p : ∀ i, 0 < a i H) (p' : ∀ i, 0 < a' i H) {μ ν : RealWeightSpace r} (m : μ - ν ∈ cone a) (m' : ν - μ ∈ cone a') : μ = ν := by
  rcases cone_eval p m with h | h
  · exact sub_eq_zero.1 h
  rcases cone_eval p' m' with h' | h'
  · exact (sub_eq_zero.1 h').symm
  simp only [LinearMap.sub_apply] at h h'; linarith

theorem herm_zero {M : Mat d} (h : M.IsHermitian) (t : (M * M).trace = 0) : M = 0 := by
  open scoped ComplexOrder in
  exact trace_conjTranspose_mul_self_eq_zero_iff.1 (by rw [h.eq]; exact t)

theorem irr_top {G : Cpt} [ConnectedSpace G] {ρ : Rep G d} (h : IrrOn Set.univ ρ) : IrrOn (G0 G) ρ := by
  rwa [show G0 G = ⊤ from GaussianFoundations.Lie.component_eq_top.2 inferInstance]

variable {G : Cpt} [IsLie G] {j : RealCoordinateSpace₂ r →ₗ[ℝ] CompactLieAlgebra G}
theorem e_adj (P : Pin j H) (ρ : Rep G d) (i) : (P.e ρ i)ᴴ = HermitianGenerator ρ (P.X i) + I • HermitianGenerator ρ (P.Y i) := by
  simp [Pin.e, conjTranspose_sub, conjTranspose_smul, (isHermitian_Hm ρ _).eq]
theorem X_eq (P : Pin j H) (ρ : Rep G d) (i) : HermitianGenerator ρ (P.X i) = (1/2 : ℂ) • (P.e ρ i + (P.e ρ i)ᴴ) := by
  rw [e_adj, Pin.e]; module
theorem Y_eq (P : Pin j H) (ρ : Rep G d) (i) : HermitianGenerator ρ (P.Y i) = (I/2 : ℂ) • (P.e ρ i - (P.e ρ i)ᴴ) := by
  rw [e_adj, Pin.e, show ∀ x y : Mat d, x - I • y - (x + I • y) = (-2 * I) • y from fun x y => by module, smul_smul,
    show I / 2 * (-2 * I) = 1 by linear_combination (-1 : ℂ) * I_mul_I, one_smul]

open scoped Matrix.Norms.L2Operator in
theorem semi_exp {B A A' : Mat d} (h : B * A = A' * B) : B * NormedSpace.exp A = NormedSpace.exp A' * B := by
  letI : NormedAlgebra ℚ (Mat d) := .restrictScalars ℚ ℂ _
  exact SemiconjBy.exp_right (x := B) h

end GeneralLinearForms.Unique.McMullenTheorem₂
