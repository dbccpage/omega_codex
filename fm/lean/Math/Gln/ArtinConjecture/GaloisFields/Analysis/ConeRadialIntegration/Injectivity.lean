import Gln.ArtinConjecture.GaloisFields.Analysis.ConeRadialIntegration.Parametrisation
set_option autoImplicit false
open NumberField Matrix MeasureTheory ArtinGalois.Z
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ConeRadialIntegral
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)
variable (hq : X.q + X.q' + 1 = Fintype.card X.ι) (σ : Fin (Fintype.card X.ι) → X.Z) (a : FiniteAdelicGeneralLinear₂ K N)
variable (hσ : ∀ i, (σ i).1 ∈ X.cone)
include hσ

omit hσ in
theorem Ψ_eq (z : E X) : Ψ X hq σ a z = ∑ j, (RadialParameter X hq σ a z * lam X z.2 j) • V X hq σ j := by
  rw [Ψ, pt_eq, Finset.smul_sum]; simp only [smul_smul]

theorem image_eq : Ψ X hq σ a '' S0 X = X.openSimplexCone σ ∩ ArtinGalois.CupProductOnCone.determinantSlab X a := by
  ext y
  constructor
  · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [openSimplexCone_eq X hq σ]
      exact ⟨_, fun j => mul_pos (radial_scale_pos X hq σ a hσ hz2) (lam_pos X hz2 j), Ψ_eq X hq σ a z⟩
    · show 1 ≤ _ ∧ _ ≤ _
      rw [dete_mul_adet_eq_exp X hq σ a hσ hz2]
      exact ⟨Real.one_le_exp_iff.mpr hz1.1, Real.exp_le_exp.mpr hz1.2⟩
  · rintro ⟨hy, hslab⟩
    rw [openSimplexCone_eq X hq σ] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    set ρ := ∑ j, c j with hρ
    have hρpos : 0 < ρ := Finset.sum_pos (fun j _ => hc j) ⟨.inl (), Finset.mem_univ _⟩
    set t : Fin (X.q' + X.q) → ℝ := fun i => c (.inr (finSumFinEquiv.symm i)) / ρ with ht
    have hsplit : ρ = c (.inl ()) + ∑ k, c (.inr k) := by
      rw [hρ, Fintype.sum_sum_type]; simp
    have hsumt : ∑ i, t i = (∑ k, c (.inr k)) / ρ := by
      rw [ht, ← Finset.sum_div]; congr 1
      exact finSumFinEquiv.symm.sum_comp (fun k => c (.inr k))
    have hlam : ∀ j, lam X t j = c j / ρ := by
      intro j; rcases j with j | k
      · simp only [lam, Sum.elim_inl]; rw [hsumt]; field_simp; rw [hsplit]; ring
      · simp [lam, ht]
    have htO : t ∈ openStdSimplexCoords _ := by
      refine ⟨fun i => div_pos (hc _) hρpos, ?_⟩
      rw [hsumt, div_lt_one hρpos, hsplit]; linarith [hc (.inl ())]
    have hpt : X.pt (ArtinGalois.CupProductOnCone.reindexedSimplexVertices X hq σ) t = ρ⁻¹ • ∑ j, c j • V X hq σ j := by
      rw [pt_eq, Finset.smul_sum]; congr 1; funext j; rw [hlam, smul_smul, div_eq_inv_mul]
    set s : ℝ := (kk X : ℝ) * Real.log (ρ / ρ0 X hq σ a t) with hs
    have hR : RadialParameter X hq σ a (s, t) = ρ := by
      have hk : (kk X : ℝ) ≠ 0 := by exact_mod_cast (radialConstant_pos X hq).ne'
      have h0 := ρ0_pos X hq σ a hσ htO
      simp only [RadialParameter]
      rw [hs, mul_div_cancel_left₀ _ hk, Real.exp_log (div_pos hρpos h0)]
      field_simp
    have hΨ : Ψ X hq σ a (s, t) = ∑ j, c j • V X hq σ j := by
      rw [Ψ, hR, hpt, smul_smul, mul_inv_cancel₀ hρpos.ne', one_smul]
    refine ⟨(s, t), ⟨?_, htO⟩, hΨ⟩
    have := dete_mul_adet_eq_exp X hq σ a hσ (z := (s, t)) htO
    rw [hΨ] at this
    obtain ⟨h1, h2⟩ := hslab
    simp only at this
    rw [this] at h1 h2
    exact ⟨Real.one_le_exp_iff.mp h1, Real.exp_le_exp.mp h2⟩

theorem injOn (hdet : (bH X).det (V X hq σ) ≠ 0) : Set.InjOn (Ψ X hq σ a) (S0 X) := by
  rintro ⟨s, t⟩ ⟨hs, ht⟩ ⟨s', t'⟩ ⟨hs', ht'⟩ h
  have hli : LinearIndependent ℝ (V X hq σ) := ((bH X).is_basis_iff_det.mpr (Ne.isUnit hdet)).1
  have hss : s = s' := by
    have e1 := dete_mul_adet_eq_exp X hq σ a hσ (z := (s, t)) ht
    have e2 := dete_mul_adet_eq_exp X hq σ a hσ (z := (s', t')) ht'
    simp only at e1 e2
    rw [h] at e1; rw [e1] at e2; exact Real.exp_injective e2
  rw [Ψ_eq X hq σ a, Ψ_eq X hq σ a] at h
  have hc : ∀ j, RadialParameter X hq σ a (s, t) * lam X t j = RadialParameter X hq σ a (s', t') * lam X t' j := by
    have := Fintype.linearIndependent_iff.mp hli (fun j => RadialParameter X hq σ a (s, t) * lam X t j - RadialParameter X hq σ a (s', t') * lam X t' j)
      (by simp only [sub_smul, Finset.sum_sub_distrib]; rw [h, sub_self])
    intro j; have := this j; linarith
  have hRR : RadialParameter X hq σ a (s, t) = RadialParameter X hq σ a (s', t') := by
    have := Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => hc j)
    rw [← Finset.mul_sum, ← Finset.mul_sum, lam_sum, lam_sum] at this
    simpa using this
  have hR0 := radial_scale_pos X hq σ a hσ (z := (s, t)) ht
  have htt : t = t' := by
    funext i
    have := hc (.inr (finSumFinEquiv.symm i))
    rw [hRR] at this
    have := mul_left_cancel₀ (hRR ▸ hR0).ne' this
    simpa [lam] using this
  rw [hss, htt]

end ArtinGaloisProofs.ConeRadialIntegral
