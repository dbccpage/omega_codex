import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.SegmentHomotopy
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.KernelIntegralGindikinTerm
open ArtinGalois.Z ArtinGalois.ConeSegmentHomotopy
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : ArtinGalois.Z.Setup K N)

theorem permutation_sum_pullback_fst {n : ℕ} (η : X.ValuedDifferentialForm n) (x x' : X.H) (a : FiniteAdelicGeneralLinear₂ K N) (v : Fin n → X.H) :
    (∑ τ : Equiv.Perm (X.ι ⊕ Fin n),
    let w : _ → X.H × X.H := fun j => Sum.elim (fun i => (0, X.e i)) (fun i => (v i, 0)) (τ j)
    (((Equiv.Perm.sign τ : ℤ) : ℂ) * (Matrix.of fun i j : X.ι => X.du x x' 1 (w (.inl i)) j.1 j.2.1 j.2.2).det) •
      X.Q x x' 1 *ᵥ pr1 X η x x' a fun i => w (.inr i)) =
    (((Fintype.card X.ι).factorial * n.factorial : ℕ) : ℂ) •
      ((Matrix.of fun i j : X.ι => X.du x x' 1 (0, X.e i) j.1 j.2.1 j.2.2).det • X.Q x x' 1 *ᵥ η x a v) := by
  set M : Matrix X.ι X.ι ℂ := Matrix.of fun i j : X.ι => X.du x x' 1 (0, X.e i) j.1 j.2.1 j.2.2 with hM
  have hsq : ∀ u : ℤˣ, ((u : ℤ) : ℂ) * ((u : ℤ) : ℂ) = 1 := fun u => by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
  have hcard : (((Fintype.card X.ι).factorial * n.factorial : ℕ) : ℂ) =
      ∑ _p : Equiv.Perm X.ι × Equiv.Perm (Fin n), (1 : ℂ) := by
    simp [Fintype.card_prod, Fintype.card_perm]
  rw [hcard, Finset.sum_smul]
  symm
  refine Fintype.sum_of_injective (fun p => Equiv.Perm.sumCongr p.1 p.2) ?_ _ _ ?_ ?_
  · intro p p' hpp
    apply Equiv.Perm.sumCongrHom_injective
    simpa [Equiv.Perm.sumCongrHom_apply] using hpp
  · intro τ hτ
    have hn : ¬ Set.MapsTo τ (Set.range Sum.inr) (Set.range Sum.inr) := by
      intro hmap
      apply hτ
      obtain ⟨p, hp⟩ := (MonoidHom.mem_range).mp (Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl
        ((Equiv.Perm.perm_mapsTo_inl_iff_mapsTo_inr τ).mpr hmap))
      exact ⟨p, by simpa [Equiv.Perm.sumCongrHom_apply] using hp⟩
    simp only [Set.MapsTo, not_forall] at hn
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hn
    cases h : τ (Sum.inr k) with
    | inr j => exact absurd ⟨j, h.symm⟩ hk
    | inl j =>
      have hz : (η x a fun i => (Sum.elim (fun i => ((0 : X.H), X.e i)) (fun i => (v i, (0 : X.H))) (τ (Sum.inr i))).1) = 0 :=
        (η x a).map_coord_zero k (by simp [h])
      simp only [pr1, hz, Matrix.mulVec_zero, smul_zero]
  · rintro ⟨σ₁, σ₂⟩
    have hdet : (Matrix.of fun i j : X.ι => X.du x x' 1 (0, X.e (σ₁ i)) j.1 j.2.1 j.2.2).det =
        ((Equiv.Perm.sign σ₁ : ℤ) : ℂ) * M.det := by
      rw [← Matrix.det_permute σ₁ M]; rfl
    have heta : (η x a fun i => v (σ₂ i)) = ((Equiv.Perm.sign σ₂ : ℤ) : ℂ) • η x a v := by
      have := (η x a).toAlternatingMap.map_perm v σ₂
      rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ] at this
      exact this
    simp only [pr1, Equiv.Perm.sumCongr_apply, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, hdet, heta,
      Equiv.Perm.sign_sumCongr, Units.val_mul, Int.cast_mul, Matrix.mulVec_smul, smul_smul]
    congr 1
    have h1 := hsq (Equiv.Perm.sign σ₁)
    have h2 := hsq (Equiv.Perm.sign σ₂)
    linear_combination (-M.det * ((Equiv.Perm.sign σ₂ : ℤ) : ℂ) * ((Equiv.Perm.sign σ₂ : ℤ) : ℂ)) * h1 + (-M.det) * h2

theorem kint_pr1_eq_gam_smul (s : ℂ) {n : ℕ} (η : X.ValuedDifferentialForm n) (x : X.H) (a : FiniteAdelicGeneralLinear₂ K N) (v : Fin n → X.H)
    (hG : ∀ a b, ∫ x' in X.cone, ((X.detProduct₂ x' / X.detProduct₂ x : ℝ) : ℂ) ^ s * cexp (-∑ σ, (X.u x x' 1 σ).trace) *
      (Matrix.of fun i j : X.ι => X.du x x' 1 (0, X.e i) j.1 j.2.1 j.2.2).det * X.Q x x' 1 a b = if a = b then X.gam s else 0)
    (hI : ∀ a b, IntegrableOn (fun x' => ((X.detProduct₂ x' / X.detProduct₂ x : ℝ) : ℂ) ^ s * cexp (-∑ σ, (X.u x x' 1 σ).trace) *
      (Matrix.of fun i j : X.ι => X.du x x' 1 (0, X.e i) j.1 j.2.1 j.2.2).det * X.Q x x' 1 a b) X.cone) :
    coneKernelIntegral X s (pr1 X η) x a v = X.gam s • η x a v := by
  unfold coneKernelIntegral
  have hne : (((Fintype.card X.ι).factorial * n.factorial : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne'
  set g : X.H → ℂ := fun x' => ((X.detProduct₂ x' / X.detProduct₂ x : ℝ) : ℂ) ^ s * cexp (-∑ σ, (X.u x x' 1 σ).trace) *
      (Matrix.of fun i j : X.ι => X.du x x' 1 (0, X.e i) j.1 j.2.1 j.2.2).det with hg
  have hpt : ∀ x', (((X.detProduct₂ x' / X.detProduct₂ x : ℝ) : ℂ) ^ s * (((Fintype.card X.ι).factorial * n.factorial : ℕ) : ℂ)⁻¹ *
      cexp (-∑ σ, (X.u x x' 1 σ).trace)) •
      ((((Fintype.card X.ι).factorial * n.factorial : ℕ) : ℂ) •
        ((Matrix.of fun i j : X.ι => X.du x x' 1 (0, X.e i) j.1 j.2.1 j.2.2).det • X.Q x x' 1 *ᵥ η x a v)) =
      fun b => ∑ c, g x' * X.Q x x' 1 b c * η x a v c := by
    intro x'
    funext b
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum, hg]
    refine Finset.sum_congr rfl fun c _ => ?_
    field_simp
  conv_lhs => arg 2; ext x'; rw [permutation_sum_pullback_fst X η x x' a v, hpt]
  have hint : ∀ b c, Integrable (fun x' => g x' * X.Q x x' 1 b c * η x a v c) (volume.restrict X.cone) :=
    fun b c => (hI b c).mul_const _
  funext b
  rw [eval_integral (fun b => integrable_finsetSum _ fun c _ => hint b c), integral_finsetSum _ fun c _ => hint b c]
  simp only [integral_mul_const, hg, hG, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Pi.smul_apply,
    smul_eq_mul]

end ArtinGaloisProofs.KernelIntegralGindikinTerm
