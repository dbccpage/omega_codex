import Gln.ArtinConjecture.GaloisFields.LFunctions.LineShift.PairDenominators
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ContourShiftStep
open ArtinGalois.AW ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ContourShiftClaims ArtinGalois.ContourResidueClaims

variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)

structure Num : Prop where
  L2 : 2 ≤ W.𝓛 i
  io : 0 < W.ι i
  dpos : 0 < dl W i
  d5 : W.𝓛 i ^ (-5 : ℝ) < dl W i
  d2 : dl W i ≤ W.𝓛 i ^ (-2 : ℝ)
  d2i : 2 * dl W i < W.ι i
  iotaAuxiliary : 40 * W.ι i ≤ c.ϑ
  dhalf : dl W i < 1 / 2
  H1 : 1 ≤ W.H c i
  l2i : W.𝓛 i ^ (-2 : ℝ) ≤ W.ι i

lemma rpow_neg_nat (x : ℝ) (hx : 0 < x) (n : ℕ) : x ^ (-(n : ℝ)) = (x ^ n)⁻¹ := by
  rw [Real.rpow_neg hx.le, Real.rpow_natCast]

lemma num_exists (hAx : W.Ax c) : ∃ T₀ : ℝ, ∀ i, T₀ ≤ W.T i → Num W c i := by
  have hth : 0 < c.ϑ := by unfold Consts.ϑ; positivity
  refine ⟨Real.exp (2 + 40 / c.ϑ), fun i hi => ?_⟩
  have hT : 0 < W.T i := lt_of_lt_of_le (Real.exp_pos _) hi
  have hL : 2 + 40 / c.ϑ ≤ W.𝓛 i := by
    unfold TowerWithFamilies.𝓛; rw [Real.le_log_iff_exp_le hT]; exact hi
  have h40 : 0 ≤ 40 / c.ϑ := by positivity
  have L2 : 2 ≤ W.𝓛 i := by linarith
  have Lp : 0 < W.𝓛 i := by linarith
  have e4 : dl W i = (W.𝓛 i ^ 4)⁻¹ := by
    unfold dl; have := rpow_neg_nat (W.𝓛 i) Lp 4; simpa using this
  have e5 : W.𝓛 i ^ (-5 : ℝ) = (W.𝓛 i ^ 5)⁻¹ := by
    have := rpow_neg_nat (W.𝓛 i) Lp 5; simpa using this
  have e2 : W.𝓛 i ^ (-2 : ℝ) = (W.𝓛 i ^ 2)⁻¹ := by
    have := rpow_neg_nat (W.𝓛 i) Lp 2; simpa using this
  have ei : W.ι i = (W.𝓛 i)⁻¹ := by unfold TowerWithFamilies.ι; rw [one_div]
  have p2 : 0 < W.𝓛 i ^ 2 := by positivity
  have p4 : 0 < W.𝓛 i ^ 4 := by positivity
  have a24 : W.𝓛 i ^ 2 ≤ W.𝓛 i ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have a45 : W.𝓛 i ^ 4 < W.𝓛 i ^ 5 := pow_lt_pow_right₀ (by linarith) (by norm_num)
  have a14 : 2 * W.𝓛 i < W.𝓛 i ^ 4 := by nlinarith [sq_nonneg (W.𝓛 i), sq_nonneg (W.𝓛 i - 2)]
  refine ⟨L2, by rw [ei]; positivity, by rw [e4]; positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e5, e4]; exact inv_strictAnti₀ p4 a45
  · rw [e2, e4]; exact inv_anti₀ p2 a24
  · rw [e4, ei, ← div_eq_mul_inv, div_lt_iff₀ p4]
    calc 2 = (W.𝓛 i)⁻¹ * (2 * W.𝓛 i) := by field_simp
      _ < (W.𝓛 i)⁻¹ * W.𝓛 i ^ 4 := by gcongr
  · rw [ei]
    have : 40 / c.ϑ ≤ W.𝓛 i := by linarith
    rw [div_le_iff₀ hth] at this
    rw [← div_eq_mul_inv, div_le_iff₀ Lp]; linarith
  · rw [e4]
    have : (2 : ℝ) < W.𝓛 i ^ 4 := by nlinarith
    rw [inv_lt_comm₀ p4 (by norm_num)]; norm_num; linarith
  · unfold TowerWithFamilies.H
    exact Real.one_le_rpow (by linarith [hAx.T1 i]) (by linarith [hAx.A1.2.1])
  · rw [e2, ei]; exact inv_anti₀ Lp (by nlinarith)


structure PartnerZeroData (M : Set B.Form) (β π0 : B.Form) (z0 : ℂ) : Prop where
  cp : Couple W c i π0 β z0
  notM : π0 ∉ M
  reneg : z0.re < 0
  z1 : ∀ ρ w, W.Pool c i ρ → -W.𝓛 i ^ (-2 : ℝ) ≤ w.re → |w.im| ≤ 7 * W.H c i → W.DD β ρ w = 0 →
    ρ = π0 ∧ w = conj z0
  z2 : ∀ ρ w, W.Pool c i ρ → -W.𝓛 i ^ (-2 : ℝ) ≤ w.re → |w.im| ≤ 7 * W.H c i → W.DD ρ β w = 0 →
    ρ = π0 ∧ w = z0
  dz : deriv (W.DD π0 β) z0 ≠ 0
  coupleUnique : ∀ ρ z, Couple W c i ρ β z → ρ = π0 ∧ z = z0
  cpr : ∀ ρ z, Couple W c i π0 ρ z → ρ = β ∧ z = z0

lemma exists_partnerZeroData_of_large (hAx : W.Ax c) (hS : ArtinGalois.A6.Symm) (hCE : ArtinGalois.MeanValueIntermediateSteps.ChoiceEx) :
    ∃ T₀ : ℝ, ∀ i, T₀ ≤ W.T i → ∀ M, Choice W c i M → ∀ β ∈ M, ∃ π0 z0, PartnerZeroData W c i M β π0 z0 := by
  obtain ⟨T1, hl⟩ := hAx.a4.zero_repulsion (c.C₁ + 3)
  obtain ⟨K, T2, hK, hce⟩ := hCE B c W hAx
  obtain ⟨T3, hnum⟩ := num_exists W c hAx
  refine ⟨max (max T1 T2) T3, fun i hi M hM β hβ => ?_⟩
  have hT1 : T1 ≤ W.T i := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hi
  have hT2 : T2 ≤ W.T i := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hi
  have hT3 : T3 ≤ W.T i := le_trans (le_max_right _ _) hi
  have N := hnum i hT3
  have hT : 2 ≤ W.T i := hAx.T1 i
  have hu := (hce i hT2).2
  obtain ⟨π0, z0, hc⟩ := hM.2 β hβ
  have hcc := (hu π0 β β z0 z0 hc hc).2.2
  have hHE : W.H c i ≤ W.T i ^ (c.C₁ + 3) := by
    unfold TowerWithFamilies.H; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h7 : 7 * W.H c i ≤ W.T i ^ (c.C₁ + 3) := by
    unfold TowerWithFamilies.H
    rw [Real.rpow_add (by linarith)]
    have : (7 : ℝ) ≤ W.T i ^ (3 : ℝ) := by
      have : (2 : ℝ) ^ (3 : ℝ) ≤ W.T i ^ (3 : ℝ) := Real.rpow_le_rpow (by norm_num) hT (by norm_num)
      have e : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
      linarith
    have hp : 0 ≤ W.T i ^ c.C₁ := by positivity
    nlinarith
  have hP : ∀ ρ, W.Pool c i ρ → B.rank ρ ≤ c.R ∧ B.cond ρ ≤ W.T i ^ (c.C₁ + 3) :=
    fun ρ h => ⟨h.1, le_trans h.2 hHE⟩
  have l5 : W.𝓛 i ^ (-5 : ℝ) ≤ W.𝓛 i ^ (-2 : ℝ) := le_trans N.d5.le N.d2
  have z1 : ∀ ρ w, W.Pool c i ρ → -W.𝓛 i ^ (-2 : ℝ) ≤ w.re → |w.im| ≤ 7 * W.H c i → W.DD β ρ w = 0 →
      ρ = π0 ∧ w = conj z0 := by
    intro ρ w hρ hre him h0
    have r := hl (W.T i) hT1 β ρ π0 w (conj z0)
      (by
        intro ρ' h'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
        rcases h' with rfl | rfl | rfl
        · exact hP _ hc.2.2.1
        · exact hP _ hρ
        · exact hP _ hc.2.1)
      (by
        intro z h'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
        rcases h' with rfl | rfl
        · exact ⟨le_trans him h7, hre⟩
        · refine ⟨?_, ?_⟩
          · rw [Complex.conj_im, abs_neg]; exact le_trans hc.2.2.2.2.2 h7
          · rw [Complex.conj_re]; exact le_trans (neg_le_neg l5) hc.2.2.2.2.1)
      h0 hcc.2.2.2.1
    exact ⟨r.1, r.2.1⟩
  refine ⟨π0, z0, hc, ?_, ?_, z1, ?_, ?_, ?_, ?_⟩
  · intro h; exact ((hM.1 π0 β z0 hc).1 h) hβ
  · by_contra hre
    push Not at hre
    have hne : π0 ≠ β := hc.1
    have hz := hc.2.2.2.1
    rcases hre.lt_or_eq with hp | he
    · have e := hAx.a4.eq π0 β hc.2.1.1 hc.2.2.1.1 z0 hp
      have : W.DL π0 β z0 = W.DD π0 β z0 := by simp [TowerWithFamilies.DL, hne]
      rw [this, hz] at e
      unfold Places.D at e; exact Complex.exp_ne_zero _ e.symm
    · obtain ⟨K', hK', hb⟩ := hAx.a4.brumleyBound₂
      have hz' : z0 = ((z0.im : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp [← he]
      have b := hb π0 β hc.2.1.1 hc.2.2.1.1 z0.im
      rw [← hz', hz, norm_zero] at b
      have c1 := (hAx.a4.rank π0).2
      have c2 := (hAx.a4.rank β).2
      have : 0 < K' * (B.cond π0 * B.cond β * (1 + |z0.im|)) ^ (-c.C) := by
        apply mul_pos hK'; apply Real.rpow_pos_of_pos; positivity
      linarith
  · intro ρ w hρ hre him h0
    have hth : -c.ϑ ≤ w.re := by
      have : W.ι i ≤ c.ϑ := by linarith [N.iotaAuxiliary, N.io]
      linarith [N.l2i]
    have e := (hS B c W hAx.a4 ρ β hρ.1 hc.2.2.1.1 w hth).1
    rw [h0, map_zero] at e
    have r := z1 ρ (conj w) hρ (by rw [Complex.conj_re]; exact hre) (by rw [Complex.conj_im, abs_neg]; exact him) e
    refine ⟨r.1, ?_⟩
    have := congrArg conj r.2
    simpa using this
  · have r := hl (W.T i) hT1 π0 β β z0 z0
      (by
        intro ρ' h'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
        rcases h' with rfl | rfl | rfl
        · exact hP _ hc.2.1
        · exact hP _ hc.2.2.1
        · exact hP _ hc.2.2.1)
      (by
        intro z h'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
        rcases h' with rfl | rfl <;> exact ⟨le_trans hc.2.2.2.2.2 h7, le_trans (neg_le_neg l5) hc.2.2.2.2.1⟩)
      hc.2.2.2.1 hc.2.2.2.1
    exact r.2.2
  · intro ρ z h
    have h1 := (hu ρ β β z z h h).2.2
    have r := hu β ρ π0 (conj z) (conj z0) h1 hcc
    refine ⟨r.1, ?_⟩
    have := congrArg conj r.2.1
    simpa using this
  · intro ρ z h
    have r := hu π0 ρ β z z0 h hc
    exact ⟨r.1, r.2.1⟩

end ArtinGaloisProofs.ContourShiftStep
