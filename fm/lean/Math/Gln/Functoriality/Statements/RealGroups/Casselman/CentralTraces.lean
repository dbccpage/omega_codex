import Gln.Functoriality.Statements.RealGroups.Casselman.NilpotentCoinvariants
open Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.CasselmanWordLemma
open SymplecticTransfer LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.GlobalFlathSymplectic LocalHarmonicAnalysis.NumberFieldFlath
open LocalHarmonicAnalysis.Lr.C (trL common_eig Ad_mul)
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
theorem sum_form_smul_conjTranspose_basis (A : Mx 𝕜 n) : ∑ i, BB (bb i) A • (bb i)ᴴ = A := by
  have := congrArg conjTranspose (sum_traceForm_smul_basis Aᴴ)
  rw [conjTranspose_conjTranspose, conjTranspose_sum] at this
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
  have : BB Aᴴ (bb i)ᴴ = BB (bb i) A := by
    rw [BB, BB, ← conjTranspose_mul, trace_conjTranspose]; simp
  rw [this]; simp
theorem swp {Z : Type} [AddCommGroup Z] [Module ℝ Z] (β : Mx 𝕜 n →ₗ[ℝ] Mx 𝕜 n →ₗ[ℝ] Z) (L L' : Mx 𝕜 n → Mx 𝕜 n)
    (h : ∀ Y Z, BB (L Y) Z = BB Y (L' Z)) : ∑ i, β (L (bb i)) (bb i)ᴴ = ∑ i, β (bb i) (L' (bb i)ᴴ) := by
  have : ∀ i, β (L (bb i)) (bb i)ᴴ = ∑ j, β (bb j) (BB (bb i) (L' (bb j)ᴴ) • (bb i)ᴴ) := fun i => by
    conv_lhs => rw [← sum_traceForm_smul_basis (L (bb i))]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, h]
  simp only [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_sum, sum_form_smul_conjTranspose_basis]
variable (D : Mx 𝕜 n →ₗ[ℝ] Module.End ℂ V)
theorem D_mul_PPd (br : ∀ X Y, D Y * D X = D (Y * X - X * Y) + D X * D Y) (X) (k) :
    ∀ Z, D X * PPd D k Z = PPd D k (X * Z - Z * X) + PPd D k Z * D X := by
  induction k with
  | zero =>
    intro Z
    have : trL (X * Z - Z * X) = 0 := by
      have := traceForm_comm₂ X Z
      simpa [BB, trace, trL, sub_eq_zero] using this
    simp [PPd, this]
  | succ k ih =>
    intro Z
    have e := swp ((LinearMap.mul ℝ (Module.End ℂ V)).compl₁₂ D (PPd D k ∘ₗ LinearMap.mulLeft ℝ Z))
      (fun Y => X * Y - Y * X) (fun Y => Y * X - X * Y) fun Y Z => by
        simp only [BB, mul_sub, sub_mul, mul_assoc, trace_sub]
        rw [trace_mul_comm X, mul_assoc]
    simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.comp_apply, LinearMap.mulLeft_apply] at e
    simp only [tracePowerOfAction_succ, Finset.mul_sum, Finset.sum_mul]
    have : ∀ i, D X * (D (bb i) * PPd D k (Z * (bb i)ᴴ)) = D (X * bb i - bb i * X) * PPd D k (Z * (bb i)ᴴ) +
        D (bb i) * (PPd D k (X * (Z * (bb i)ᴴ) - Z * (bb i)ᴴ * X) + PPd D k (Z * (bb i)ᴴ) * D X) := fun i => by
      rw [← mul_assoc, br, add_mul, mul_assoc, ih]
    simp only [this, Finset.sum_add_distrib, e]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_sub, sub_mul, map_sub, mul_add, mul_assoc]; abel
theorem mul_tracePower_of_adjoint_intertwine (r : Module.End ℂ V) (g : GL (Fin n) 𝕜) (h : ∀ Y v, r (D Y v) = D (Ad g Y) (r v)) (k) :
    ∀ Z, r * PPd D k Z = PPd D k (Ad g Z) * r := by
  have h' : ∀ Y, r * D Y = D (Ad g Y) * r := fun Y => LinearMap.ext (h Y)
  induction k with
  | zero =>
    intro Z
    have : trL (Ad g Z) = trL Z := by
      have := BB_Ad_left_eq_Ad_inv_right g Z 1
      simpa [BB, Ad, trace, trL] using this
    simp [PPd, this]
  | succ k ih =>
    intro Z
    have e := swp ((LinearMap.mul ℝ (Module.End ℂ V)).compl₁₂ D (PPd D k ∘ₗ LinearMap.mulLeft ℝ (Ad g Z) ∘ₗ Ad g))
      (Ad g) (Ad g⁻¹) (BB_Ad_left_eq_Ad_inv_right g)
    have a : ∀ X : Mx 𝕜 n, Ad g (Ad g⁻¹ X) = X := fun X => by simp [Ad, mul_assoc]
    simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.comp_apply, LinearMap.mulLeft_apply, a] at e
    rw [tracePowerOfAction_succ, tracePowerOfAction_succ, ← e, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, h', mul_assoc, ih, Ad_mul, mul_assoc]
theorem map_PPd_one_comm_of_Ad (r : Module.End ℂ V) (g : GL (Fin n) 𝕜) (h : ∀ Y v, r (D Y v) = D (Ad g Y) (r v)) (k v) :
    r (PPd D k 1 v) = PPd D k 1 (r v) := by
  have := mul_tracePower_of_adjoint_intertwine D r g h k 1
  rw [show Ad g (1 : Mx 𝕜 n) = 1 by simp [Ad]] at this
  exact DFunLike.congr_fun this v
theorem map_tracePower_of_intertwine {V' : Type} [AddCommGroup V'] [Module ℂ V'] [Module ℝ V'] [IsScalarTower ℝ ℂ V']
    (D' : Mx 𝕜 n →ₗ[ℝ] Module.End ℂ V') (p : V →ₗ[ℂ] V') (h : ∀ Y v, p (D Y v) = D' Y (p v)) (k) :
    ∀ Z v, p (PPd D k Z v) = PPd D' k Z (p v) := by
  induction k with
  | zero => intro Z v; simp [PPd]
  | succ k ih => intro Z v; simp [tracePowerOfAction_succ, h, ih]
theorem sc_of (σ : AbMod 𝕜 n V) (k) (Λ : Submodule ℂ V) [FiniteDimensional ℂ Λ] (h0 : Λ ≠ ⊥)
    (hT : ∀ x ∈ Λ, σ.PP k 1 x ∈ Λ) : ∃ c : ℂ, ∀ v, σ.PP k 1 v = c • v := by
  obtain ⟨x, -, x0, hx⟩ := common_eig (fun _ : Unit => σ.PP k 1) (fun _ _ => rfl) Λ h0 fun _ => hT
  obtain ⟨c, hc⟩ := hx ()
  have := σ.irr (Module.End.eigenspace (σ.PP k 1) c) (fun g hg w hw => by
      rw [Module.End.mem_eigenspace_iff] at hw ⊢
      rw [← map_PPd_one_comm_of_Ad σ.D (σ.ρ g) g (σ.DK g hg), hw, map_smul])
    (fun Y w hw => by
      rw [Module.End.mem_eigenspace_iff] at hw ⊢
      have := DFunLike.congr_fun (D_mul_PPd σ.D σ.br Y k 1) w
      simp only [mul_one, one_mul, sub_self, map_zero, zero_add, Module.End.mul_apply] at this
      rw [← this, hw, map_smul])
    ((Submodule.ne_bot_iff _).2 ⟨x, Module.End.mem_eigenspace_iff.2 hc, x0⟩)
  exact ⟨c, fun v => Module.End.mem_eigenspace_iff.1 (this.ge trivial)⟩
theorem fd_of_ker {S A B : Type} [AddCommGroup S] [Module ℂ S] [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [FiniteDimensional ℂ A] (ψ : S →ₗ[ℂ] A) (ε : S →ₗ[ℂ] B) (h : ∀ s, ψ s = 0 → ε s = 0) :
    FiniteDimensional ℂ (LinearMap.range ε) := by
  have : FiniteDimensional ℂ (S ⧸ LinearMap.ker ψ) := ψ.quotKerEquivRange.symm.finiteDimensional
  rw [← Submodule.range_liftQ (LinearMap.ker ψ) ε h]
  infer_instance
end AutomorphicRepComparison.CasselmanWordLemma
end
