import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Germs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Count.Forest
open Filter Matrix Germs

variable {G k : Type} [Field k] [IsAlgClosed k] {r : ℕ} {F F' : Filter G} {ρ ρ' : G → Mat r k}

theorem exists_eq_smul (h : IsFull F ρ) {f : Mat r k →ₗ[k] Mat r k}
    (hf : ∀ᶠ σ in F, ∀ X, f (ρ σ * X * (ρ σ)⁻¹) = ρ σ * f X * (ρ σ)⁻¹) :
    ∃ c : k, ∀ X, X.trace = 0 → f X = c • X := by
  let U := LinearMap.ker (traceLinearMap (Fin r) k k)
  rcases eq_or_ne U ⊥ with hU | hU
  · exact ⟨0, fun X hX => by simp [(Submodule.eq_bot_iff U).1 hU X hX]⟩
  have := Submodule.nontrivial_iff_ne_bot.2 hU
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue
    (f.restrict (p := U) (q := U) fun X hX => h.trace_map hf hX)
  obtain ⟨Y, hY⟩ := hc.exists_hasEigenvector
  rcases h (U ⊓ Module.End.eigenspace f c) (fun X hX => hX.1) (hf.mono fun σ h X hX =>
    ⟨trace_adjoint _ hX.1, Module.End.mem_eigenspace_iff.2 (by
      simp [h, Module.End.mem_eigenspace_iff.1 hX.2])⟩) with h | h
  · exact (hY.2 (Subtype.ext ((Submodule.eq_bot_iff _).1 h Y
      ⟨Y.2, Module.End.mem_eigenspace_iff.2 (congrArg Subtype.val hY.apply_eq_smul)⟩))).elim
  · exact ⟨c, fun X hX => Module.End.mem_eigenspace_iff.1 (h X hX).2⟩

theorem eventually_eq_smul (h : IsFull F ρ) (hF : F ≤ F') (hl : IsLinked F' ρ ρ')
    (hρ : ∀ᶠ σ in F', IsUnit (ρ σ)) (hρ' : ∀ᶠ σ in F', IsUnit (ρ' σ)) {u : Mat r k} (hu : IsUnit u)
    (he : ∀ᶠ σ in F, u * ρ σ = ρ' σ * u) : ∀ᶠ σ in F', ∃ c : k, ρ' σ * u = c • (u * ρ σ) := by
  obtain ⟨f, hf⟩ := hl
  obtain ⟨c, hc⟩ := exists_eq_smul h (f := ((Germs.adjoint hu).trans f.symm).toLinearMap) <| by
    filter_upwards [hf.filter_mono hF, he] with σ hf he X
    refine f.injective ?_
    rw [hf]
    simp [adjoint_mul, he]
  replace hc (X : Mat r k) (hX : X.trace = 0) : u * X * u⁻¹ = c • f X := by
    simpa using congrArg f (hc X hX)
  filter_upwards [hf, hρ, hρ'] with σ hf hρ hρ'
  have key (X : Mat r k) (hX : X.trace = 0) :
      u * ρ σ * X * (u * ρ σ)⁻¹ = ρ' σ * u * X * (ρ' σ * u)⁻¹ := by
    rw [← adjoint_mul, ← adjoint_mul, hc X hX, hc _ (trace_adjoint _ hX), hf, Matrix.mul_smul,
      Matrix.smul_mul]
  have ha := (hu.mul hρ).invertible
  have hb := (hρ'.mul hu).invertible
  generalize u * ρ σ = a at *
  generalize ρ' σ * u = b at *
  obtain ⟨z, hz⟩ := mem_range_scalar_of_commute_single (M := a⁻¹ * b) fun i j hij => by
    simpa [commute_iff_eq, mul_assoc] using
      congrArg (a⁻¹ * · * b) (key (single i j 1) (trace_single_eq_of_ne i j 1 hij))
  exact ⟨z, by rw [smul_eq_mul_diagonal, ← scalar_apply, hz, mul_inv_cancel_left_of_invertible]⟩

end MainClauses.AnabelianReciprocity.ProP.Count.Forest
