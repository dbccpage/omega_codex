import Gln.ArtinConjecture.GaloisFields.Analysis.ConeRadialIntegration.Derivative
set_option autoImplicit false
open NumberField Matrix MeasureTheory ArtinGalois.Z
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ConeRadialIntegral
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)
variable (hq : X.q + X.q' + 1 = Fintype.card X.ι) (σ : Fin (Fintype.card X.ι) → X.Z) (a : FiniteAdelicGeneralLinear₂ K N)

theorem elim_V : Sum.elim (fun _ => V X hq σ (.inl ())) (fun k => V X hq σ (.inr k)) = V X hq σ := by
  funext j; rcases j with j | k <;> rfl

theorem det_pt (f : X.H [⋀^J X]→ₗ[ℝ] ℝ) (t : Fin (X.q' + X.q) → ℝ) :
    f (Sum.elim (fun _ => X.pt (ArtinGalois.CupProductOnCone.reindexedSimplexVertices X hq σ) t) (fun k => wv X hq σ (finSumFinEquiv k))) = f (V X hq σ) := by
  have hp : X.pt (ArtinGalois.CupProductOnCone.reindexedSimplexVertices X hq σ) t = V X hq σ (.inl ()) + ∑ k, t (finSumFinEquiv k) • wv X hq σ (finSumFinEquiv k) := by
    rw [pt_aff, Wm_eq_sum_smul_wv, ← finSumFinEquiv.sum_comp (fun i => t i • wv X hq σ i)]; rfl
  rw [hp, alternating_add_sum_rest_to_first]
  have hw : (fun k => wv X hq σ (finSumFinEquiv k)) = fun k => V X hq σ (.inr k) + (-1 : ℝ) • V X hq σ (.inl ()) := by
    funext k; simp [wv, V, sub_eq_add_neg]
  rw [hw, alternating_add_smul_first_to_rest, elim_V]

theorem abs_eq_sign (d : ℝ) : |d| = (SignType.sign d : ℝ) * d := by
  rcases lt_trichotomy d 0 with h | h | h
  · simp [abs_of_neg h, sign_neg h]
  · simp [h]
  · simp [abs_of_pos h, sign_pos h]

variable (hσ : ∀ i, (σ i).1 ∈ X.cone)
include hσ

theorem u_form {z : E X} (hz : z.2 ∈ openStdSimplexCoords _) : ∃ c : Fin X.q' ⊕ Fin X.q → ℝ, (fun j => Ψ' X hq σ a z (bE X j)) =
    Sum.elim (fun _ => (kk X : ℝ)⁻¹ • Ψ X hq σ a z)
      (fun k => RadialParameter X hq σ a z • wv X hq σ (finSumFinEquiv k) + c k • ((kk X : ℝ)⁻¹ • Ψ X hq σ a z)) := by
  obtain ⟨c, hc⟩ := Ψ'_inr X hq σ a z
  have hR := (radial_scale_pos X hq σ a hσ hz).ne'
  have hk : (kk X : ℝ) ≠ 0 := by exact_mod_cast (radialConstant_pos X hq).ne'
  refine ⟨fun k => c k * (kk X : ℝ) / RadialParameter X hq σ a z, ?_⟩
  funext j; rcases j with j | k
  · exact Ψ'_inl X hq σ a z
  · simp only [Sum.elim_inr]; rw [hc k, Ψ, smul_smul, smul_smul]
    congr 2; field_simp

theorem det_u {z : E X} (hz : z.2 ∈ openStdSimplexCoords _) : ∃ P : ℝ, 0 < P ∧
    (bH X).det (fun j => Ψ' X hq σ a z (bE X j)) = P * (bH X).det (V X hq σ) := by
  obtain ⟨c, hc⟩ := u_form X hq σ a hσ hz
  have hR := radial_scale_pos X hq σ a hσ hz
  have hk : (0 : ℝ) < kk X := by exact_mod_cast radialConstant_pos X hq
  rw [hc, alternating_add_smul_first_to_rest]
  have : Sum.elim (fun _ : Unit => (kk X : ℝ)⁻¹ • Ψ X hq σ a z) (fun k => RadialParameter X hq σ a z • wv X hq σ (finSumFinEquiv k)) =
      fun j : J X => (Sum.elim (fun _ : Unit => (kk X : ℝ)⁻¹ * RadialParameter X hq σ a z) (fun _ => RadialParameter X hq σ a z) j) •
        Sum.elim (fun _ : Unit => X.pt (ArtinGalois.CupProductOnCone.reindexedSimplexVertices X hq σ) z.2) (fun k => wv X hq σ (finSumFinEquiv k)) j := by
    funext j; rcases j with j | k
    · simp [Ψ, smul_smul]
    · rfl
  rw [this, AlternatingMap.map_smul_univ, det_pt, smul_eq_mul]
  refine ⟨_, Finset.prod_pos fun j _ => ?_, rfl⟩
  rcases j with j | k
  · exact mul_pos (inv_pos.mpr hk) hR
  · exact hR


theorem integrand (η : X.ValuedDifferentialForm X.q) (β : X.ValuedDifferentialForm X.q') (hη : X.Closed0 false η) (hβ : X.Closed0 true β) {z : E X}
    (hz : z.2 ∈ openStdSimplexCoords _) :
    |LinearMap.det ((πLE X).toLinearMap ∘ₗ (Ψ' X hq σ a z).toLinearMap)| •
      X.top (Ψ X hq σ a z) (β (Ψ X hq σ a z) a) (η (Ψ X hq σ a z) a) =
    ((SignType.sign ((bH X).det (V X hq σ)) : ℝ) : ℂ) *
      ArtinGalois.CupProductOnCone.wedgeProductValue X β η (X.pt (ArtinGalois.CupProductOnCone.reindexedSimplexVertices X hq σ) z.2) a (fun i => ArtinGalois.CupProductOnCone.reindexedSimplexVertices X hq σ i.succ - ArtinGalois.CupProductOnCone.reindexedSimplexVertices X hq σ 0) := by
  have hp := pt_cone X hq σ hσ hz
  have hR := radial_scale_pos X hq σ a hσ hz
  have hy : Ψ X hq σ a z ∈ X.cone := cone_smul X hp hR
  have hk : (0 : ℝ) < kk X := by exact_mod_cast radialConstant_pos X hq
  obtain ⟨P, hP, hD⟩ := det_u X hq σ a hσ hz
  obtain ⟨c, hc⟩ := u_form X hq σ a hσ hz
  rw [det_comp, top_eq, show (fun j => X.e (X.b₀ j)) = ⇑(bH X) from funext (fun j => (coneBasis_apply X j).symm)]
  simp only [ContinuousLinearMap.coe_coe]
  set y := Ψ X hq σ a z with hydef
  set O := RadialProductAlternating X y (β y a) (η y a) with hO
  have hOu := radialProductAlternating_eq_det_mul X y (β y a) (η y a) (fun j => Ψ' X hq σ a z (bE X j))
  rw [← hO] at hOu
  have hval : O (fun j => Ψ' X hq σ a z (bE X j)) = ∑ τ : Equiv.Perm (Fin X.q' ⊕ Fin X.q),
      ((Equiv.Perm.sign τ : ℤ) : ℂ) * (β (X.pt (ArtinGalois.CupProductOnCone.reindexedSimplexVertices X hq σ) z.2) a (fun i => wv X hq σ (finSumFinEquiv (τ (.inl i)))) ⬝ᵥ
        η (X.pt (ArtinGalois.CupProductOnCone.reindexedSimplexVertices X hq σ) z.2) a (fun i => wv X hq σ (finSumFinEquiv (τ (.inr i))))) := by
    rw [hc, alternating_add_smul_first_to_rest]
    have : Sum.elim (fun _ : Unit => (kk X : ℝ)⁻¹ • y) (fun k => RadialParameter X hq σ a z • wv X hq σ (finSumFinEquiv k)) =
        fun j : J X => (Sum.elim (fun _ : Unit => (kk X : ℝ)⁻¹) (fun _ => (1 : ℝ)) j) •
          Sum.elim (fun _ : Unit => y) (fun k => RadialParameter X hq σ a z • wv X hq σ (finSumFinEquiv k)) j := by
      funext j; rcases j with j | k <;> simp
    rw [this, AlternatingMap.map_smul_univ, hO, radialProductAlternating_basic_self X y _ _ (fun v i h => hβ.basic y hy a v i h)
      (fun v i h => hη.basic y hy a v i h), dlog_self X hy]
    simp only [Fintype.prod_sum_type, Finset.univ_unique, Finset.prod_singleton, Sum.elim_inl, Sum.elim_inr,
      Finset.prod_const_one, mul_one]
    have hsc : ∀ τ : Equiv.Perm (Fin X.q' ⊕ Fin X.q),
        β y a (fun i => RadialParameter X hq σ a z • wv X hq σ (finSumFinEquiv (τ (.inl i)))) =
          β (X.pt (ArtinGalois.CupProductOnCone.reindexedSimplexVertices X hq σ) z.2) a (fun i => wv X hq σ (finSumFinEquiv (τ (.inl i)))) ∧
        η y a (fun i => RadialParameter X hq σ a z • wv X hq σ (finSumFinEquiv (τ (.inr i)))) =
          η (X.pt (ArtinGalois.CupProductOnCone.reindexedSimplexVertices X hq σ) z.2) a (fun i => wv X hq σ (finSumFinEquiv (τ (.inr i)))) := fun τ =>
      ⟨hβ.scale _ hR _ hp a _, hη.scale _ hR _ hp a _⟩
    simp only [hsc]
    rw [Complex.real_smul, ← mul_assoc]
    have : ((((kk X : ℝ)⁻¹ : ℝ)) : ℂ) * ((Fintype.card X.Φ * N : ℕ) : ℂ) = 1 := by
      rw [show ((Fintype.card X.Φ * N : ℕ) : ℂ) = ((kk X : ℝ) : ℂ) by simp [kk]]
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hk.ne', Complex.ofReal_one]
    rw [this, one_mul]
  rw [abs_eq_sign, hD, sign_mul, sign_pos hP, one_mul]
  rw [hD] at hOu
  simp only [wv] at hval
  rw [hOu] at hval
  unfold ArtinGalois.CupProductOnCone.wedgeProductValue
  beta_reduce
  rw [Complex.real_smul, ← hval]
  push_cast
  ring

end ArtinGaloisProofs.ConeRadialIntegral
