import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIdentity.CayleyTransform
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a5_x2
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL LocalCorrespondence LocalCorrespondence.LF

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G)

theorem f_bound (C : ℝ) : ∃ C' : ℝ, ∀ a : Q.y.K, ‖Q.e.f a‖ ≤ C → ‖a‖ ≤ C' := by
  obtain ⟨ε, hε, H⟩ := Metric.continuous_iff.1 Q.e.cont 0 (1 / (|C| + 1)) (by positivity)
  refine ⟨1 / ε, fun a ha => ?_⟩
  by_contra hlt
  push Not at hlt
  have hpos : 0 < ‖a‖ := lt_trans (by positivity) hlt
  have ha0 : a ≠ 0 := norm_pos_iff.1 hpos
  have h1 : ‖a⁻¹‖ < ε := by
    rw [norm_inv]; exact (inv_lt_comm₀ hpos hε).2 (by rwa [one_div] at hlt)
  have h2 := H a⁻¹ (by simpa [dist_zero_right] using h1)
  rw [map_zero, dist_zero_right, map_inv₀, norm_inv] at h2
  have hf0 : 0 < ‖Q.e.f a‖ := norm_pos_iff.2 ((map_ne_zero _).2 ha0)
  rw [inv_lt_comm₀ hf0 (by positivity), one_div, inv_inv] at h2
  linarith [le_abs_self C]

theorem cont_act {Y : Type} [TopologicalSpace Y] {n : ℕ} (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ)
    (hΦ : ∃ V ∈ 𝓝 (1 : Matrix (Fin n) (Fin n) Q.x.K), ∀ s g, g ∈ V → Φ (Q.act s g) = Φ s)
    (A : Y → Matrix (Fin n) (Fin n) Q.x.K) (hA : Continuous A) (hu : ∀ y, IsUnit (A y).det) :
    Continuous fun y => Φ (Q.act 1 (A y)) := by
  obtain ⟨V, hV, hinv⟩ := hΦ
  refine continuous_iff_continuousAt.2 fun y0 => ?_
  have hk : Tendsto (fun y => (A y0)⁻¹ * A y) (𝓝 y0) (𝓝 1) := by
    have := ((continuous_const.matrix_mul hA).tendsto y0 : Tendsto (fun y => (A y0)⁻¹ * A y) (𝓝 y0) _)
    rwa [nonsing_inv_mul _ (hu y0)] at this
  have hev : ∀ᶠ y in 𝓝 y0, Φ (Q.act 1 (A y0)) = Φ (Q.act 1 (A y)) :=
    (show ∀ᶠ y in 𝓝 y0, (A y0)⁻¹ * A y ∈ V from hk hV).mono fun y hy => by
    have e : A y = A y0 * ((A y0)⁻¹ * A y) := (mul_nonsing_inv_cancel_left _ _ (hu y0)).symm
    rw [e, act_mul, hinv _ _ hy]
  exact continuousAt_const.congr hev

theorem continuous_pU (n : ℕ) : Continuous fun B : Tri n → Q.y.K => Q.unipotentQuotientRepresentative B := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [QL.unipotentQuotientRepresentative, of_apply]
  split_ifs
  · exact continuous_const
  · exact continuous_const.mul (Q.e.cont.comp (continuous_apply _))
  · exact continuous_const

theorem continuous_unipotentChar₂ (n : ℕ) : Continuous fun B : Tri n → Q.y.K => Q.inertBaseUnipotentCharacter B := by
  unfold QL.inertBaseUnipotentCharacter
  refine continuous_subtype_val.comp (Q.Dy.cont.comp (continuous_finsetSum _ fun p _ => ?_))
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

theorem isUnit_det_conjMatrix₂ {n : ℕ} (M : Matrix (Fin n) (Fin n) Q.x.K) (hM : IsUnit M.det) : IsUnit (Q.entrywiseConjugate M).det := by
  have : (Q.entrywiseConjugate M).det = Q.σ M.det := (RingHom.map_det (Q.σ : Q.x.K →+* Q.x.K) M).symm
  rw [this]; exact hM.map Q.σ

theorem Nf_entry {n : ℕ} (B : Tri n → Q.y.K) (p : Tri n) : StrictUpperPartMap Q B p.1.1 p.1.2 = Q.e.f (B p) := by
  simp only [StrictUpperPartMap, StrictUpperOfCoordinates, map_apply, of_apply, dif_pos p.2]

theorem Fn_int {n : ℕ} (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ)
    (hΦ : ∃ V ∈ 𝓝 (1 : Matrix (Fin n) (Fin n) Q.x.K), ∀ s g, g ∈ V → Φ (Q.act s g) = Φ s)
    (hc : HasCompactSupport Φ) (M : Matrix (Fin n) (Fin n) Q.x.K) (hM : IsUnit M.det) :
    Integrable (fun B : Tri n → Q.y.K => Φ (Q.act 1 (Q.unipotentQuotientRepresentative B * M)) * conj (Q.inertBaseUnipotentCharacter B))
      (Measure.pi fun _ => Q.Dy.dx) := by
  have hcont : Continuous (fun B : Tri n → Q.y.K => Φ (Q.act 1 (Q.unipotentQuotientRepresentative B * M)) * conj (Q.inertBaseUnipotentCharacter B)) :=
    (cont_act Q Φ hΦ _ ((continuous_pU Q n).matrix_mul continuous_const)
      (fun B => by rw [det_mul, det_pureUnipotent, one_mul]; exact hM)).mul (Complex.continuous_conj.comp (continuous_unipotentChar₂ Q n))
  refine hcont.integrable_of_hasCompactSupport ?_
  have hMb := isUnit_det_conjMatrix₂ Q M hM
  set K' := (fun P => M * P * (Q.entrywiseConjugate M)⁻¹) '' tsupport Φ
  have hK' : IsCompact K' := hc.isCompact.image ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)
  have hS : IsCompact (cay Q n '' K') := hK'.image (continuous_cayley₂ Q n)
  have hg : Continuous fun N : Matrix (Fin n) (Fin n) Q.x.K => ∑ i, ∑ j, ‖N i j‖ :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_norm.comp ((continuous_apply j).comp (continuous_apply i))
  obtain ⟨C, hC⟩ := hS.bddAbove_image hg.continuousOn
  obtain ⟨C', hC'⟩ := f_bound Q C
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Tri n → Q.y.K) (max C' 0)) fun B hB => ?_
  by_contra hne
  apply hB
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right _ _)]
  intro p
  refine le_trans ?_ (le_max_left _ _)
  apply hC'
  have hP : Q.act 1 (Q.unipotentQuotientRepresentative B * M) ∈ tsupport Φ := subset_tsupport _ (left_ne_zero_of_mul hne)
  have hR : Q.act 1 (Q.unipotentQuotientRepresentative B) ∈ K' := ⟨_, hP, by
    rw [act_mul]
    simp only [QL.act, Matrix.mul_assoc, mul_nonsing_inv _ hMb, Matrix.mul_one]
    rw [← Matrix.mul_assoc M, mul_nonsing_inv _ hM, Matrix.one_mul]⟩
  have hle := hC ⟨_, ⟨_, hR, rfl⟩, rfl⟩
  rw [cayley_act_pU_eq_Nf] at hle
  rw [← Nf_entry]
  refine le_trans ?_ hle
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j, ‖StrictUpperPartMap Q B i j‖) (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ p.1.1))
  exact Finset.single_le_sum (f := fun j => ‖StrictUpperPartMap Q B p.1.1 j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ p.1.2)

end ArtinGaloisProofs.a5_x2
