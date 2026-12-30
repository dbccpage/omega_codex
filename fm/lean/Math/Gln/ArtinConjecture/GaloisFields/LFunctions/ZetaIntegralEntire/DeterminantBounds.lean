import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralEntire.IntegrandSupport
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ComplexOrder ENNReal
noncomputable section
namespace ArtinGaloisProofs.ThetaIntegralHolomorphy
open ArtinGalois.Z ArtinGaloisProofs.StabilizerFiniteness
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

lemma exists_dete_bounds_of_isCompact {C : Set X.H} (hC : IsCompact C) (hCc : C ⊆ X.cone) :
    ∃ d1 d2 : ℝ, 0 < d1 ∧ ∀ y ∈ C, d1 ≤ X.detProduct₂ y ∧ X.detProduct₂ y ≤ d2 := by
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn (dete_continuous X).continuousOn
  have hinv : ContinuousOn (fun y => (X.detProduct₂ y)⁻¹) C :=
    (dete_continuous X).continuousOn.inv₀ fun y hy => (coneDeterminant_pos_of_mem_cone X (hCc hy)).ne'
  obtain ⟨B', hB'⟩ := hC.exists_bound_of_continuousOn hinv
  refine ⟨(max B' 1)⁻¹, B, by positivity, fun y hy => ⟨?_, ?_⟩⟩
  · have hp := coneDeterminant_pos_of_mem_cone X (hCc hy)
    have h1 := (hB' y hy)
    rw [Real.norm_of_nonneg (inv_nonneg.2 hp.le)] at h1
    rw [inv_le_comm₀ (by positivity) hp]
    exact h1.trans (le_max_left _ _)
  · exact (le_abs_self _).trans (hB y hy)

lemma exists_adet_bounds₂ (A : Finset (FiniteAdelicGeneralLinear₂ K N)) : ∃ a1 a2 : ℝ, 0 < a1 ∧ ∀ q ∈ ClassesOfFinset X A, a1 ≤ Setup.adet q.out ∧ Setup.adet q.out ≤ a2 := by
  obtain ⟨a2, ha2⟩ := ((finite_Qs X A).image fun q => Setup.adet q.out).bddAbove
  obtain ⟨b, hb⟩ := ((finite_Qs X A).image fun q => (Setup.adet q.out)⁻¹).bddAbove
  refine ⟨(max b 1)⁻¹, a2, by positivity, fun q hq => ⟨?_, ha2 ⟨q, hq, rfl⟩⟩⟩
  have hp := zero_lt_adelicDet q.out
  rw [inv_le_comm₀ (by positivity) hp]
  exact (hb ⟨q, hq, rfl⟩).trans (le_max_left _ _)

lemma s_range {k : ℕ} (hk : 1 ≤ k) {s D d1 d2 : ℝ} (hs : 0 < s) (hd1 : 0 < d1) (hD1 : d1 ≤ D) (hD2 : D ≤ d2)
    (h1 : 1 ≤ s ^ k * D) (h2 : s ^ k * D ≤ Real.exp 1) : min 1 d2⁻¹ ≤ s ∧ s ≤ max 1 (Real.exp 1 / d1) := by
  have hD : 0 < D := lt_of_lt_of_le hd1 hD1
  rcases le_total 1 s with h | h
  · refine ⟨(min_le_left _ _).trans h, ?_⟩
    have e1 : s ≤ s ^ k := le_self_pow₀ h (by omega)
    have e2 : s ^ k ≤ Real.exp 1 / D := by rw [le_div_iff₀ hD]; exact h2
    have e3 : Real.exp 1 / D ≤ Real.exp 1 / d1 := div_le_div_of_nonneg_left (Real.exp_pos 1).le hd1 hD1
    exact (e1.trans (e2.trans e3)).trans (le_max_right _ _)
  · refine ⟨?_, h.trans (le_max_left _ _)⟩
    have e1 : s ^ k ≤ s := pow_le_of_le_one hs.le h (by omega)
    have e2 : D⁻¹ ≤ s ^ k := by rw [inv_le_iff_one_le_mul₀ hD]; linarith [mul_comm D (s ^ k)]
    have e3 : d2⁻¹ ≤ D⁻¹ := inv_anti₀ hD hD2
    exact (min_le_right _ _).trans (e3.trans (e2.trans e1))

lemma k_pos : 1 ≤ N * X.Φ.card := by
  obtain ⟨⟨σ, _, _⟩⟩ := ι_ne X
  have h1 : 1 ≤ X.Φ.card := Finset.card_pos.2 ⟨σ.1, σ.2⟩
  have h2 : 1 ≤ N := X.pos
  nlinarith

lemma rpow_bd {D d1 d2 t : ℝ} (hd1 : 0 < d1) (hD1 : d1 ≤ D) (hD2 : D ≤ d2) : D ^ t ≤ d1 ^ t + d2 ^ t := by
  have hD : 0 < D := lt_of_lt_of_le hd1 hD1
  rcases le_total 0 t with h | h
  · exact (Real.rpow_le_rpow hD.le hD2 h).trans (le_add_of_nonneg_left (Real.rpow_nonneg hd1.le _))
  · exact (Real.rpow_le_rpow_of_nonpos hd1 hD1 h).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg (hd1.le.trans (hD1.trans hD2)) _))

lemma m1_bd {m t : ℝ} (h1 : 1 ≤ m) (h2 : m ≤ Real.exp 1) : m ^ (-t) ≤ Real.exp |t| := by
  have hm : 0 < m := lt_of_lt_of_le one_pos h1
  rw [Real.rpow_def_of_pos hm, Real.exp_le_exp]
  have l0 : 0 ≤ Real.log m := Real.log_nonneg h1
  have l1 : Real.log m ≤ 1 := by rw [← Real.log_exp 1]; exact Real.log_le_log hm h2
  have : |Real.log m * -t| ≤ |t| := by
    rw [abs_mul, abs_neg, abs_of_nonneg l0]
    exact mul_le_of_le_one_left (abs_nonneg _) l1
  exact (le_abs_self _).trans this

end ArtinGaloisProofs.ThetaIntegralHolomorphy
