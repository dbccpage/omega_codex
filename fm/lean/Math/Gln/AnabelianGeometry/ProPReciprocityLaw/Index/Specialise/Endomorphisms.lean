import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Conjugates
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.SubvarietiesComplexStructure

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Specialise
open Filter Topology Matrix Family Varieties
open Motives.Subvarieties (complexStructure isHom_iff riemannForm_mul_self complexStructure_mul_self
  posDef_riemannForm_mul)
open scoped Kronecker

variable {g : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {φ φ' : Matrix (Fin (g + g)) (Fin (g + g)) ℤ}

theorem continuousAt_complexStructure (h : IsPeriodMatrix Ω) : ContinuousAt complexStructure Ω := by
  have hX := continuous_id.matrix_map (m := Fin g) (n := Fin g) Complex.continuous_re
  have hY := continuous_id.matrix_map (m := Fin g) (n := Fin g) Complex.continuous_im
  have hZ := (continuousAt_matrix_inv (Ω.map Complex.im) (by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ h.2.det_pos.ne')).tendsto.comp (hY.tendsto Ω)
  have c : Continuous fun x : Matrix (Fin g) (Fin g) ℝ × Matrix (Fin g) (Fin g) ℝ × Matrix (Fin g) (Fin g) ℝ =>
      reindex finSumFinEquiv finSumFinEquiv
        (fromBlocks (x.2.2 * x.1) x.2.2 (-x.2.1 - x.1 * x.2.2 * x.1) (-(x.1 * x.2.2))) :=
    .matrix_reindex (.matrix_fromBlocks (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)) _ _
  have := (c.tendsto _).comp ((hX.tendsto Ω).prodMk_nhds ((hY.tendsto Ω).prodMk_nhds hZ))
  exact this

theorem exists_eventually_mul_sq_le {n : Type} [Fintype n] {M : Matrix n n ℝ} (h : M.PosDef) :
    ∃ ε > 0, ∀ᶠ M' in 𝓝 M, ∀ v, ε * ‖v‖ ^ 2 ≤ v ⬝ᵥ M' *ᵥ v := by
  have K := isCompact_sphere (0 : n → ℝ) 1
  obtain ⟨ε, hε, H⟩ := K.exists_forall_le' (f := fun v => v ⬝ᵥ M *ᵥ v) (a := 0)
    (Continuous.continuousOn (by fun_prop)) fun v hv => h.dotProduct_mulVec_pos (by rintro rfl; simp at hv)
  have c : Continuous fun x : Matrix n n ℝ × (n → ℝ) => x.2 ⬝ᵥ x.1 *ᵥ x.2 := by fun_prop
  refine ⟨ε / 2, half_pos hε, (K.eventually_forall_of_forall_eventually
    (P := fun M' v => ε / 2 ≤ v ⬝ᵥ M' *ᵥ v) fun v hv =>
      (c.tendsto (M, v)).eventually_const_le ((half_lt_self hε).trans_le (H v hv))).mono fun M' H v => ?_⟩
  obtain rfl | hv := eq_or_ne v 0
  · simp
  rw [← le_div_iff₀ (by positivity)]
  refine (H (‖v‖⁻¹ • v) (by simp [norm_smul, hv])).trans_eq ?_
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

theorem intCast_trace_rosati (R : Type) [CommRing R] (φ : Matrix (Fin (g + g)) (Fin (g + g)) ℤ) :
    (((rosati φ * φ).trace : ℤ) : R) = (rosati (φ.map (Int.cast : ℤ → R)) * φ.map (Int.cast : ℤ → R)).trace := by
  rw [← rosati_map, ← Motives.Subvarieties.intCast_mul]
  simp [trace]

theorem exists_finite_endomorphisms (h : IsPeriodMatrix Ω) (t : ℤ) :
    ∃ s : Set (Matrix (Fin (g + g)) (Fin (g + g)) ℤ), s.Finite ∧ ∀ᶠ Ω' in 𝓝 Ω, IsPeriodMatrix Ω' →
      ∀ φ, IsHom Ω' Ω' φ → (rosati φ * φ).trace = t → φ ∈ s := by
  let M (J : Matrix (Fin (g + g)) (Fin (g + g)) ℝ) := (-J * riemannForm ℝ g)ᵀ ⊗ₖ (-riemannForm ℝ g * J)
  have c : Continuous M := continuous_matrix fun i j =>
    .mul (.matrix_elem (by fun_prop) _ _) (.matrix_elem (by fun_prop) _ _)
  have pos := posDef_riemannForm_mul h
  have inv : (-riemannForm ℝ g * complexStructure Ω)⁻¹ = -complexStructure Ω * riemannForm ℝ g :=
    inv_eq_right_inv <| by
      rw [mul_assoc, ← mul_assoc (complexStructure Ω)]
      simp [complexStructure_mul_self h, riemannForm_mul_self]
  obtain ⟨ε, hε, H⟩ := exists_eventually_mul_sq_le ((inv ▸ pos.inv).transpose.kronecker pos)
  refine ⟨_, Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc (-⌊t / ε⌋) ⌊t / ε⌋, ?_⟩
  filter_upwards [((c.tendsto _).comp (continuousAt_complexStructure h)).eventually H] with Ω' H h' φ hφ e i j
  suffices φ i j ^ 2 ≤ ⌊t / ε⌋ from abs_le.1 ((Int.le_self_sq _).trans (by rwa [sq_abs]))
  rw [Int.le_floor, le_div_iff₀' hε, ← e, intCast_trace_rosati, Int.cast_pow, ← sq_abs]
  refine le_trans ?_ ((H (vec (φ.map Int.cast))).trans_eq ?_)
  · gcongr
    exact norm_le_pi_norm (vec (φ.map (Int.cast : ℤ → ℝ))) (j, i)
  rw [isHom_iff h' h'] at hφ
  generalize φ.map (Int.cast : ℤ → ℝ) = X at hφ
  simp only [Function.comp, M]
  rw [kronecker_mulVec_vec, vec_dotProduct_vec, transpose_transpose, mul_assoc _ _ X, ← hφ]
  simp only [rosati, neg_mul, mul_neg, mul_assoc, trace_neg, ← mul_assoc (complexStructure Ω'),
    complexStructure_mul_self h', one_mul, neg_neg, trace_mul_comm (riemannForm ℝ g)]

theorem trace_rosati_conjugate (h : IsPeriodMatrix Ω) (h' : IsPeriodMatrix Ω') {σ : ℂ ≃+* ℂ}
    (k : IsConjugate σ Ω Ω') (hφ : IsConjugateHom σ Ω Ω' Ω Ω' φ φ') :
    (rosati φ' * φ').trace = (rosati φ * φ).trace := by
  have ne : 3 ≠ 2 := by norm_num
  obtain ⟨γ, hγ⟩ := exists_isTateMatrix 3 h h' k
  have H := congrArg (fun X => (rosati X * X).trace) (hφ.tate ne h h' hγ hγ)
  have e : rosati γ * γ = (cyclotomicCharacter ℂ 3 σ : ℤ_[3]) • 1 := by
    rw [rosati, neg_mul, mul_assoc _ γᵀ, mul_assoc, multiplier_of_isTateMatrix ne h h' k hγ]
    simp [riemannForm_mul_self]
  have e' : γ * rosati γ = (cyclotomicCharacter ℂ 3 σ : ℤ_[3]) • 1 :=
    (isUnit_of_isTateMatrix ne h h' hγ).mul_right_cancel (by simp [mul_assoc, e])
  simp only [rosati_mul, mul_assoc] at H
  rw [← mul_assoc _ γ, e, trace_mul_comm (rosati γ)] at H
  simpa [mul_assoc, e', ← intCast_trace_rosati] using H.symm

theorem exists_eventually_isConjugateHom {U : Ultrafilter (ℂ ≃+* ℂ)} {u : ℂ ≃+* ℂ → Matrix (Fin g) (Fin g) ℂ}
    (h : IsPeriodMatrix Ω) (h' : IsPeriodMatrix Ω') (hu : ∀ σ, IsPeriodMatrix (u σ))
    (lim : Tendsto u U (𝓝 Ω')) (k : ∀ᶠ σ in U, IsConjugate σ Ω (u σ)) (hφ : IsHom Ω Ω φ) :
    ∃ φ', IsHom Ω' Ω' φ' ∧ ∀ᶠ σ in U, IsConjugateHom σ Ω (u σ) Ω (u σ) φ φ' := by
  obtain ⟨s, fin, hs⟩ := exists_finite_endomorphisms h' (rosati φ * φ).trace
  obtain ⟨φ', -, H⟩ : ∃ φ' ∈ s, ∀ᶠ σ in U, IsConjugateHom σ Ω (u σ) Ω (u σ) φ φ' := by
    rw [← U.eventually_exists_mem_iff fin]
    filter_upwards [k, lim.eventually hs] with σ k hs
    obtain ⟨φ', H⟩ := exists_isConjugateHom h (hu σ) h (hu σ) k k hφ
    exact ⟨φ', hs (hu σ) φ' H.1 (trace_rosati_conjugate h (hu σ) k H), H⟩
  have hJ := (continuousAt_complexStructure h').tendsto.comp lim
  exact ⟨φ', (isHom_iff h' h').2 <| tendsto_nhds_unique_of_eventuallyEq (hJ.const_mul _) (hJ.mul_const _) <|
    H.mono fun σ H => (isHom_iff (hu σ) (hu σ)).1 H.1, H⟩

end MainClauses.AnabelianReciprocity.ProP.Index.Specialise
