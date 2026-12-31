import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegral.NonvanishingPoint
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegral.LowerBlocks
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
set_option autoImplicit false
open ArtinGalois.EllipticWhittakerLocal MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.SplitLocalKernelBlocks
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem one_lt_q (x : LocalCorrespondence.LF) : 1 < (x.q : ℝ) := by
  unfold LocalCorrespondence.LF.q; exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm x.v

theorem det_norm_le {K : Type} [NormedField K] {r : ℕ} (A : Matrix (Fin r) (Fin r) K) (R : ℝ)
    (h : ∀ i j, ‖A i j‖ ≤ R) : ‖A.det‖ ≤ (r.factorial : ℝ) * R ^ r := by
  have := Matrix.det_le (abv := IsAbsoluteValue.toAbsoluteValue (norm : K → ℝ)) (A := A) (x := R) h
  simpa [nsmul_eq_mul] using this

theorem bound_C {K : Type} [NormedField K] {n : ℕ} (C : Set (Matrix (Fin n) (Fin n) K)) (hC : IsCompact C)
    (hu : ∀ s ∈ C, IsUnit s.det) : ∃ R : ℝ, 0 ≤ R ∧ ∀ s ∈ C, ∀ i j, ‖s i j‖ ≤ R ∧ ‖s⁻¹ i j‖ ≤ R := by
  have hinv : ContinuousOn (fun s : Matrix (Fin n) (Fin n) K => s⁻¹) C := by
    have : ∀ s ∈ C, (fun s : Matrix (Fin n) (Fin n) K => s⁻¹) s = (s.det)⁻¹ • s.adjugate := by
      intro s _; show s⁻¹ = _; rw [Matrix.inv_def, Ring.inverse_eq_inv']
    refine ContinuousOn.congr ?_ this
    have h1 : ContinuousOn (fun x : Matrix (Fin n) (Fin n) K => x.det⁻¹) C :=
      (continuous_id.matrix_det).continuousOn.inv₀ (fun s hs => (hu s hs).ne_zero)
    have h2 : ContinuousOn (fun x : Matrix (Fin n) (Fin n) K => x.adjugate) C :=
      (Continuous.matrix_adjugate continuous_id).continuousOn
    exact ContinuousOn.smul h1 h2
  let f : Matrix (Fin n) (Fin n) K → ℝ := fun s => ∑ i, ∑ j, (‖s i j‖ + ‖s⁻¹ i j‖)
  have hf : ContinuousOn f C := by
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
    refine ContinuousOn.add ?_ ?_
    · exact ((continuous_apply j).comp (continuous_apply i)).norm.continuousOn
    · exact (((continuous_apply j).comp (continuous_apply i)).comp_continuousOn hinv).norm
  obtain ⟨R, hR⟩ := (hC.image_of_continuousOn hf).isBounded.bddAbove
  refine ⟨max R 0, le_max_right _ _, fun s hs i j => ?_⟩
  have hfs : f s ≤ max R 0 := (hR ⟨s, hs, rfl⟩).trans (le_max_left _ _)
  have hi : ‖s i j‖ + ‖s⁻¹ i j‖ ≤ f s := by
    have h1 : ‖s i j‖ + ‖s⁻¹ i j‖ ≤ ∑ j', (‖s i j'‖ + ‖s⁻¹ i j'‖) :=
      Finset.single_le_sum (f := fun j' => ‖s i j'‖ + ‖s⁻¹ i j'‖) (fun _ _ => by positivity) (Finset.mem_univ j)
    have h2 : ∑ j', (‖s i j'‖ + ‖s⁻¹ i j'‖) ≤ f s :=
      Finset.single_le_sum (f := fun i' => ∑ j', (‖s i' j'‖ + ‖s⁻¹ i' j'‖)) (fun _ _ => by positivity) (Finset.mem_univ i)
    exact h1.trans h2
  constructor
  · linarith [norm_nonneg (s⁻¹ i j)]
  · linarith [norm_nonneg (s i j)]

theorem inv_smul_entry {K : Type} [Field K] {n : ℕ} (g : Matrix (Fin n) (Fin n) K) (z : Kˣ)
    (h : IsUnit g.det) (i j : Fin n) : (((z : K)) • g)⁻¹ i j = ((z⁻¹ : Kˣ) : K) * g⁻¹ i j := by
  rw [← Units.smul_def, Matrix.inv_smul' g z h, Matrix.smul_apply, Units.smul_def, smul_eq_mul]

theorem supp_bounds {G : Glob F k} (Q : QS G) (m r' : ℕ) (ω : Q.x.Kˣ →* ℂˣ)
    (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (hT : Q.Test ω Φ) (hr : 2 * (r' + 1) < m + 1) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ a₁ a₂ : Q.x.G (r' + 1), Q.SplitSliceIntegral (m + 1) (r' + 1) Φ a₁ a₂ ≠ 0 →
      ∃ z : Q.x.Kˣ, ∀ i j, ‖(z : Q.x.K)‖ * ‖a₂.val i j‖ ≤ R ∧ ‖((z⁻¹ : Q.x.Kˣ) : Q.x.K)‖ * ‖a₁.val i j‖ ≤ R := by
  obtain ⟨-, ⟨C, hC, hCu, hsupp⟩, -⟩ := hT
  obtain ⟨R, hR0, hR⟩ := bound_C C hC hCu
  refine ⟨R, hR0, fun a₁ a₂ h => ?_⟩
  obtain ⟨bM, bF, bF', hΦ⟩ := auxiliary_value_ne_zero Q _ _ Φ a₁ a₂ h
  obtain ⟨hgu, z, hz⟩ := hsupp _ hΦ
  have hb := g_blocks Q (m + 1) (r' + 1) hr a₁.val a₂.val bM bF bF' hgu
  refine ⟨z, fun i j => ⟨?_, ?_⟩⟩
  · have := (hR _ hz ⟨m + 1 - (r' + 1) + i.val, by omega⟩ ⟨j.val, by omega⟩).1
    rw [Matrix.smul_apply, (hb i j).1, smul_eq_mul, norm_mul] at this
    exact this
  · have := (hR _ hz ⟨m + 1 - (r' + 1) + i.val, by omega⟩ ⟨j.val, by omega⟩).2
    rw [inv_smul_entry _ z hgu, (hb i j).2, norm_mul] at this
    exact this

theorem t0_part {G : Glob F k} (Q : QS G) (m r' : ℕ) (ω : Q.x.Kˣ →* ℂˣ)
    (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (hT : Q.Test ω Φ) (hr : 2 * (r' + 1) < m + 1) :
    ∃ t₀ : ℤ, ∀ t : ℤ, t₀ < t → ∀ a₁ a₂ : Q.x.G (r' + 1), ‖a₁.val.det‖ * ‖a₂.val.det‖ = (Q.x.q : ℝ) ^ t →
      Q.SplitSliceIntegral (m + 1) (r' + 1) Φ a₁ a₂ = 0 := by
  obtain ⟨R, hR0, hR⟩ := supp_bounds Q m r' ω Φ hT hr
  set B : ℝ := ((r' + 1).factorial : ℝ) * R ^ (r' + 1)
  have hq := one_lt_q Q.x
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (B * B) hq
  refine ⟨N, fun t ht a₁ a₂ hdet => ?_⟩
  by_contra h
  obtain ⟨z, hz⟩ := hR a₁ a₂ h
  have h2 : ‖(((z : Q.x.K)) • a₂.val).det‖ ≤ B :=
    det_norm_le _ R fun i j => by rw [Matrix.smul_apply, smul_eq_mul, norm_mul]; exact (hz i j).1
  have h1 : ‖((((z⁻¹ : Q.x.Kˣ) : Q.x.K)) • a₁.val).det‖ ≤ B :=
    det_norm_le _ R fun i j => by rw [Matrix.smul_apply, smul_eq_mul, norm_mul]; exact (hz i j).2
  rw [Matrix.det_smul, norm_mul, norm_pow, Fintype.card_fin] at h1 h2
  have hzz : ‖((z⁻¹ : Q.x.Kˣ) : Q.x.K)‖ * ‖(z : Q.x.K)‖ = 1 := by
    rw [← norm_mul, Units.inv_mul, norm_one]
  have hprod : ‖a₁.val.det‖ * ‖a₂.val.det‖ ≤ B * B := by
    have := mul_le_mul h1 h2 (by positivity) (by positivity)
    calc ‖a₁.val.det‖ * ‖a₂.val.det‖
        = (‖((z⁻¹ : Q.x.Kˣ) : Q.x.K)‖ * ‖(z : Q.x.K)‖) ^ (r' + 1) * (‖a₁.val.det‖ * ‖a₂.val.det‖) := by
          rw [hzz, one_pow, one_mul]
      _ = _ := by ring
      _ ≤ B * B := this
  have hlt : B * B < (Q.x.q : ℝ) ^ t := by
    calc B * B < (Q.x.q : ℝ) ^ N := hN
      _ = (Q.x.q : ℝ) ^ (N : ℤ) := (zpow_natCast _ _).symm
      _ ≤ (Q.x.q : ℝ) ^ t := zpow_le_zpow_right₀ hq.le ht.le
  linarith
end ArtinGaloisProofs.SplitLocalKernelBlocks
