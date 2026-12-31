import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergPoles.SeparationOfVariables
import Gln.Functoriality.SmallRank.AutomorphicForms.WhittakerFunctions.ArchimedeanSubgroup
section
open NumberField Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.PoleAnalysis
open scoped Classical ComplexConjugate ComplexOrder ENNReal NNReal Matrix.Norms.Operator
open AutomorphicRepresentationsGL LocalIntegrandEulerProduct ArchimedeanUnfolding₂
open AutomorphicRepresentationsGL.Loc (cp eventually_localComponent_mem_integral₂)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open SymplecticTransfer (UniT supA)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR emb)
open Function (update)
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {n m j : ℕ}
theorem unipotentCharacter_eq_prod (b) (u : ArchimedeanGL₃ K n) : cb b u = ∏ v, c1 b (u.2 v) := by
  simp only [c1, ← Complex.exp_sum]
  rcases b
  · simp only [cb, genericUnipotentCharacter, Bool.false_eq_true, if_false, Circle.coe_exp, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    simp [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp only [cb, genericUnipotentCharacter, if_true, Circle.coe_exp]
    congr 1
    simp [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
theorem c1_mul (u : GL (Fin n) ℂ) : c1 true u * c1 false u = 1 := by simp [c1, ← Complex.exp_add]
theorem c1_emb (h : m ≤ n) (b) (u : GL (Fin m) ℂ) : c1 b (emb h u) = c1 b u := by simp only [c1, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_sup]
theorem lvN {π : Cusp K (Fin n)} {w W0 v F} (B : Base π w W0) (h : IsAdmissibleOperatorImage π w v F) {u} (hu : UniT u) (g) :
    F (u * g) = c1 true u * F g := by
  obtain ⟨φ, a, e⟩ := B.phi h
  have := whittakerCoeff_archimedean_unipotent_mul true a (WhittakerEstimates.inN_complexPlaceInclusion v hu) (jC v g)
  rw [WhittakerEstimates.character_complexPlaceInclusion, ← WhittakerEstimates.c1_eq, show ((WhittakerEstimates.ιv K n v u, 1) : G K n) = jC v u from rfl, ← map_mul, e] at this
  have p := fun y => ev_pt w F W0 (g := 1) (v := v) rfl y
  simp only [one_mul, B.cst, mul_one] at p
  rwa [p, p] at this
theorem exists_kirillov_local_vector {π : Cusp K (Fin (m + 1 + j))} {w W0} (B : Base π w W0) (v) {Ω} (hΩ : Ω ∈ 𝓝 1) :
    ∃ (F : LF _) (f : LF m), IsAdmissibleOperatorImage π w v F ∧ Continuous f ∧ f 1 = 1 ∧ (∀ u, UniT u → ∀ h, f (u * h) = c1 true u * f h) ∧
      (∀ h, f h ≠ 0 → ∃ u, UniT u ∧ ∃ ρ ∈ Ω, h = u * ρ ∧ 0 ≤ f ρ) ∧ ∀ h, F (emb (by omega) h) = f h := by
  obtain ⟨f, Θ, T, f0, f1, fN, f2, -, -, -, Θ1, g, e⟩ := WhittakerEstimates.kirillovOneComplexPlace_holds K m j true v Ω hΩ
  obtain ⟨φ, p, q⟩ := B.phi (isAdmissibleOperatorImage_self (v := v))
  refine ⟨_, f, isAdmissibleOperatorImage_self.op (adm_good g), f0, f1, fN, f2, fun h => ?_⟩
  have := e φ p 1 rfl h 0
  rw [whittakerCoeff_archimedeanOperator g p q, ev_pt _ _ _ rfl, ← mul_one (1 : G K _), ← map_one (jC v), q, map_one (jC v), ← map_one (jC v),
    RootExchange₂.blockElement_eq_mul_lower (by omega)] at this
  have e2 := ev_pt w (w v) W0 (g := 1) (v := v) rfl 1
  simp only [map_one, mul_one, B.cst, B.one, Function.update_eq_self] at this e2
  simpa [e2, Θ1, show of (0 : Fin j → Fin m → ℂ) = 0 from rfl, LocalHarmonicAnalysis.MirabolicRankinSelberg.lowerUnipotent_zero₃] using this
abbrev DetLocalFactor (h : GL (Fin m) ℂ) : ℝ := LC (GeneralLinearGroup.det h)
theorem aT_cont (h : 1 ≤ m) : Continuous (aT h) := gl_emb.continuous_iff.2 (continuous_matrix fun a b => by
  simp only [aT, Function.comp, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply]
  split_ifs <;> first | exact continuous_const | exact (Units.continuous_val.comp sc_cont).matrix_elem _ _)
theorem aT_mul (h : 1 ≤ m) (a b) : aT h (a * b) = aT h a * aT h b := by simp only [aT, sc, map_mul]
theorem emb_cont' (h : m ≤ n) : Continuous (emb h : GL (Fin m) ℂ → GL (Fin n) ℂ) :=
  gl_emb.continuous_iff.2 (continuous_matrix fun a b => by
    simp only [Function.comp, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply]
    split_ifs <;> first | exact continuous_const | exact Units.continuous_val.matrix_elem _ _)
theorem loc_int (hm : 1 ≤ m) (h : m ≤ n) {ν} (S : IsUnipotentQuotientMeasure hm ν) {Ω Φ pp} (cΩ : IsCompact Ω) (Z : CutoffCoordinates hm Ω Φ pp) :
    ∃ (μ : Measure (GL (Fin m) ℂ)) (c : ℝ), IsProbabilityMeasure μ ∧ μ Ωᶜ = 0 ∧ 0 < c ∧ ∀ (F F' : LF n) (W : LF m),
      Continuous F → Continuous W → (∀ u, UniT u → ∀ g, F (u * g) = c1 true u * F g) →
      (∀ u, UniT u → ∀ g, W (u * g) = c1 false u * W g) → (∀ g, F' (emb h g) = (Φ g : ℂ) * F (emb h (g * (pp g)⁻¹))) →
      HasRapidDecay (om (hm.trans h) F) → (∀ N : ℕ, ∃ B, ∀ t, ∀ p ∈ Ω, ‖W (aT hm t * p)‖ ≤ B * (1 + ‖t.val‖) ^ (-(N : ℝ))) →
      ∀ s : ℂ, 0 < s.re → MellinIntegral ν DetLocalFactor (fun g => F' (emb h g) * W g) (s + m - 1) =
        c * MellinIntegral ηC LC (fun t => om (hm.trans h) F t * ∫ p, W (aT hm t * p) ∂μ) s := by
  obtain ⟨μ, c, p1, p2, c0, P⟩ := S.push Ω Φ pp cΩ Z
  refine ⟨μ, c, p1, p2, c0, fun F F' W fc wc fN wN e d1 d2 s hs => ?_⟩
  have oc := continuous_om₂ (hm.trans h) fc
  have pc := fun z => (continuous_ofReal_cpow_of_pos continuous_LC zero_lt_LC z).comp (continuous_fst (Y := GL (Fin m) ℂ))
  have wc' : Continuous fun z : ℂˣ × GL (Fin m) ℂ => W (aT hm z.1 * z.2) :=
    wc.comp (((aT_cont hm).comp continuous_fst).mul continuous_snd)
  have := P (fun z => om (hm.trans h) F z.1 * W (aT hm z.1 * z.2) * (LC z.1 : ℂ) ^ (s + m - 1))
    (((oc.comp continuous_fst).mul wc').mul (pc _)).measurable
  rw [MellinIntegral, show (fun g => F' (emb h g) * W g * (DetLocalFactor g : ℂ) ^ (s + m - 1)) = _ from funext fun g => ?_, this]
  · have e2 : ∀ z : ℂˣ × GL (Fin m) ℂ, (LC z.1 : ℂ) ^ (1 - m : ℂ) * (om (hm.trans h) F z.1 * W (aT hm z.1 * z.2) *
        (LC z.1 : ℂ) ^ (s + m - 1)) = om (hm.trans h) F z.1 * (LC z.1 : ℂ) ^ s * W (aT hm z.1 * z.2) := fun z => by
      have n0 : (LC z.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (zero_lt_LC _).ne'
      rw [show (LC z.1 : ℂ) ^ s = (LC z.1 : ℂ) ^ (1 - m : ℂ) * (LC z.1 : ℂ) ^ (s + m - 1) by
        rw [← Complex.cpow_add _ _ n0]; congr 1; ring]
      ring
    simp only [e2]
    obtain ⟨B, b⟩ := d2 0
    rw [integral_prod (fun z : ℂˣ × GL (Fin m) ℂ => om (hm.trans h) F z.1 * (LC z.1 : ℂ) ^ s * W (aT hm z.1 * z.2)) (((d1.mi oc.measurable hs).norm.mul_const B |>.comp_fst μ).mono'
      (((oc.comp continuous_fst).mul (pc s)).mul wc').aestronglyMeasurable ?_), MellinIntegral]
    · simp only [integral_const_mul, mul_right_comm]
    · filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := ηC) (ν := μ)).ae (show ∀ᵐ p ∂μ, p ∈ Ω from p2)] with z hz
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (by simpa using b z.1 z.2 hz) (norm_nonneg _)
  · rw [e]
    by_cases z : Φ g = 0
    · simp [z]
    obtain ⟨-, u, hu, q⟩ := Z.dec g z
    generalize pp g = p, hd : GeneralLinearGroup.det g = t at q
    simp only [DetLocalFactor, hd]
    rw [q, mul_inv_cancel_right, map_mul, fN _ (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_uni h hu), c1_emb, mul_assoc u, wN u hu, aT, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_emb, om]
    linear_combination (Φ (u * (emb hm (sc t) * p)) * F (emb _ (sc t)) * W (emb hm (sc t) * p) * (LC t : ℂ) ^ (s + m - 1)) * c1_mul u
end RankinSelbergTheory.PoleAnalysis
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.PoleAnalysis.MirabolicBlockInduction
open scoped Classical ComplexOrder Matrix.Norms.Operator ComplexConjugate
open AutomorphicRepresentationsGL ArchimedeanUnfolding₂
open SymplecticTransfer (UniT eA)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb xk)
variable {k : ℕ}
theorem toGL_contOn {X : Type} [TopologicalSpace X] {f : X → Matrix (Fin k) (Fin k) ℂ} {O : Set X} (hf : ContinuousOn f O)
    (hO : IsOpen O) (hu : ∀ x ∈ O, IsUnit (f x)) : ContinuousOn (fun x => toGL (f x)) O := by
  refine ContinuousOn.congr (f := fun x => SymplecticTransfer.E5.toGL (f x)) (fun x hx => ?_) fun x hx => RootExchange₂.toGL_eq' (SymplecticTransfer.E5.toGL_val (hu x hx))
  exact (ContinuousAt.comp (f := f) (SymplecticTransfer.E5.toGL_contAt (hu x hx)) (hf.continuousAt (hO.mem_nhds hx))).continuousWithinAt
def UpperLeftBlock₄ (y : GL (Fin (k + 1)) ℂ) : GL (Fin k) ℂ := toGL (y.val.submatrix Fin.castSucc Fin.castSucc)
theorem submatrix_xk_mul_emb (a : Fin k → ℂ) (g : GL (Fin k) ℂ) :
    (xk (Nat.lt_succ_self k) a * emb (Nat.le_succ k) g).val.submatrix Fin.castSucc Fin.castSucc = g.val := Matrix.ext fun i l => by
  rw [submatrix_apply, Units.val_mul, LocalHarmonicAnalysis.MirabolicRankinSelberg.xk_val_eq_xM, LocalHarmonicAnalysis.MirabolicRankinSelberg.columnUnipotentMatrix_mul_apply, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply]
  simp [Fin.ext_iff, Matrix.one_apply]
  exact fun e => absurd e l.2.ne'
theorem Bk_xk_mul_emb (a : Fin k → ℂ) (g : GL (Fin k) ℂ) : UpperLeftBlock₄ (xk (Nat.lt_succ_self k) a * emb (Nat.le_succ k) g) = g := by
  rw [UpperLeftBlock₄, submatrix_xk_mul_emb]; exact RootExchange₂.toGL_eq' rfl
theorem mirabolic_decomposition {y : GL (Fin (k + 1)) ℂ} (hy : eA (k + 1) ℂ ᵥ* y.val = eA (k + 1) ℂ) :
    ∃ a, y = xk (Nat.lt_succ_self k) a * emb (Nat.le_succ k) (UpperLeftBlock₄ y) := by
  obtain ⟨g, a, rfl⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.mirabolic_decomposition₂ hy
  exact ⟨a, by rw [Bk_xk_mul_emb]⟩
theorem isUnit_submatrix_of_vecMul_eA_eq {y : GL (Fin (k + 1)) ℂ} (hy : eA (k + 1) ℂ ᵥ* y.val = eA (k + 1) ℂ) :
    IsUnit (y.val.submatrix (Fin.castSucc : Fin k → _) Fin.castSucc) := by
  obtain ⟨g, a, rfl⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.mirabolic_decomposition₂ hy
  rw [submatrix_xk_mul_emb]; exact g.isUnit
theorem aT_succ (h : 1 ≤ k) (h' : 1 ≤ k + 1) (t : ℂˣ) : aT h' t = emb (Nat.le_succ k) (aT h t) := by
  simp only [aT, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_emb]
theorem uni_dec {u : GL (Fin (k + 1)) ℂ} (hu : UniT u) :
    ∃ a u', UniT u' ∧ u = xk (Nat.lt_succ_self k) a * emb (Nat.le_succ k) u' := by
  obtain ⟨g, a, e⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.mirabolic_decomposition₂ (SymplecticTransfer.lastBasisVector_vecMul hu)
  refine ⟨a, g, fun i l hl => ?_, e⟩
  have s := submatrix_xk_mul_emb a g
  rw [← e] at s
  have : g.val i l = u.val (Fin.castSucc i) (Fin.castSucc l) := by rw [← s]; rfl
  rw [this, hu _ _ (by simpa using hl)]
  simp [Matrix.one_apply, Fin.ext_iff]
theorem mul_aT_mul_xk_mul_emb (h1 : 1 ≤ k) (h' : 1 ≤ k + 1) {u : GL (Fin (k + 1)) ℂ} (hu : UniT u) (t : ℂˣ) (a : Fin k → ℂ) (g : GL (Fin k) ℂ) :
    ∃ a' u', UniT u' ∧ u * aT h' t * (xk (Nat.lt_succ_self k) a * emb (Nat.le_succ k) g) =
      xk (Nat.lt_succ_self k) a' * emb (Nat.le_succ k) (u' * aT h1 t * g) := by
  obtain ⟨b, u', hu', rfl⟩ := uni_dec hu
  refine ⟨b + (u' * aT h1 t).val *ᵥ a, u', hu', ?_⟩
  have e := LocalHarmonicAnalysis.MirabolicRankinSelberg.embed_mul_columnUnipotent (Nat.lt_succ_self k) (u' * aT h1 t) a
  rw [aT_succ h1 h', LocalHarmonicAnalysis.MirabolicRankinSelberg.columnUnipotent_add, map_mul (emb (Nat.le_succ k)) (u' * aT h1 t) g]
  have e2 : emb (Nat.le_succ k) u' * emb (Nat.le_succ k) (aT h1 t) = emb (Nat.le_succ k) (u' * aT h1 t) := (map_mul _ _ _).symm
  calc _ = xk (Nat.lt_succ_self k) b * ((emb (Nat.le_succ k) u' * emb (Nat.le_succ k) (aT h1 t)) * xk (Nat.lt_succ_self k) a) * emb (Nat.le_succ k) g := by
        simp only [mul_assoc]
    _ = _ := by
        rw [e2]
        erw [e]
        simp only [mul_assoc]
theorem eA_vecMul_mul_aT_mul_of_uniT (h1 : 1 ≤ k) (h' : 1 ≤ k + 1) {u : GL (Fin (k + 1)) ℂ} (hu : UniT u) (t : ℂˣ) (h : GL (Fin (k + 1)) ℂ) :
    eA (k + 1) ℂ ᵥ* (u * aT h' t * h).val = eA (k + 1) ℂ ᵥ* h.val := by
  rw [Units.val_mul, Units.val_mul, ← vecMul_vecMul, ← vecMul_vecMul, SymplecticTransfer.lastBasisVector_vecMul hu, aT_succ h1 h', LocalHarmonicAnalysis.MirabolicRankinSelberg.eA_vecMul_emb]
theorem det_mirabolic (a : Fin k → ℂ) (g : GL (Fin k) ℂ) :
    GeneralLinearGroup.det (xk (Nat.lt_succ_self k) a * emb (Nat.le_succ k) g) = GeneralLinearGroup.det g := by
  rw [map_mul]
  have a1 : GeneralLinearGroup.det (xk (Nat.lt_succ_self k) a) = 1 := Units.ext (SymplecticTransfer.UniT.det (LocalHarmonicAnalysis.MirabolicRankinSelberg.uniT_xk _ _))
  have a2 : GeneralLinearGroup.det (emb (Nat.le_succ k) g) = GeneralLinearGroup.det g := Units.ext (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_det _ _)
  rw [a1, a2, one_mul]
def bumpAtOne₂ : ContDiffBump (1 : ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
def den (z : ℂ) : ℝ := ‖z‖ ^ 2 + (1 - bumpAtOne₂ z)
theorem den_pos (z : ℂ) : 0 < den z := by
  rcases eq_or_ne z 0 with rfl | h
  · have : bumpAtOne₂ (0 : ℂ) = 0 := bumpAtOne₂.zero_of_le_dist (by simp [bumpAtOne₂]; norm_num)
    simp [den, this]
  · have a := bumpAtOne₂.le_one (x := z)
    have b : 0 < ‖z‖ ^ 2 := by positivity
    simp only [den]; linarith
def gam (z : ℂ) : ℂ := conj z * ((den z)⁻¹ : ℝ)
theorem contDiff_den : ContDiff ℝ ∞ den := (contDiff_norm_sq ℝ).add (contDiff_const.sub bumpAtOne₂.contDiff)
theorem contDiff_gam : ContDiff ℝ ∞ gam := by
  show ContDiff ℝ ∞ fun z => (Complex.conjCLE : ℂ →L[ℝ] ℂ) z * Complex.ofRealCLM ((den z)⁻¹)
  exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.mul (Complex.ofRealCLM.contDiff.comp (contDiff_den.inv fun z => (den_pos z).ne'))
theorem gam_mul {z : ℂ} (h : z ∈ Metric.ball (1 : ℂ) (1 / 4)) : gam z * z = 1 := by
  have b : bumpAtOne₂ z = 1 := bumpAtOne₂.one_of_mem_closedBall (Metric.ball_subset_closedBall h)
  have z0 : z ≠ 0 := by
    rintro rfl
    simp [Metric.mem_ball] at h
    norm_num at h
  have d : den z = ‖z‖ ^ 2 := by simp [den, b]
  have n0 : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by simpa using z0
  rw [gam, d, mul_right_comm, Complex.conj_mul']
  push_cast
  field_simp
theorem gam_one : gam 1 = 1 := by
  simpa using gam_mul (z := 1) (Metric.mem_ball_self (by norm_num))
def FirstDiagonalMatrixUnit (k : ℕ) : Matrix (Fin (k + 1 + 1)) (Fin (k + 1 + 1)) ℂ := vecMulVec (Pi.single 0 1) (Pi.single 0 1)
def sS (k : ℕ) (x : Fin (k + 1 + 1) → ℂ) : Matrix (Fin (k + 1 + 1)) (Fin (k + 1 + 1)) ℂ :=
  (1 + (gam (x (Fin.last _)) - 1) • FirstDiagonalMatrixUnit k) * WhittakerEstimates.sV (k + 1) x
theorem contDiff_sS₂ : ContDiff ℝ ∞ (sS k) :=
  (contDiff_const.add (((contDiff_gam.comp (contDiff_apply ℝ ℂ _)).sub contDiff_const).smul contDiff_const)).mul (WhittakerEstimates.contDiff_sV _)
theorem lastBasisVector_vecMul_lastRowSection (x : Fin (k + 1 + 1) → ℂ) : eA (k + 1 + 1) ℂ ᵥ* sS k x = x := by
  have : eA (k + 1 + 1) ℂ ᵥ* (1 + (gam (x (Fin.last _)) - 1) • FirstDiagonalMatrixUnit k) = eA (k + 1 + 1) ℂ := by
    rw [vecMul_add, vecMul_one, vecMul_smul, FirstDiagonalMatrixUnit, vecMul_vecMulVec]
    simp [dotProduct_single, eA]
  rw [sS, ← vecMul_vecMul, this, WhittakerEstimates.eA_vecMul_sV]
theorem det_lastRowSection (x : Fin (k + 1 + 1) → ℂ) (h : x (Fin.last _) ∈ Metric.ball (1 : ℂ) (1 / 4)) : (sS k x).det = 1 := by
  rw [sS, det_mul, WhittakerEstimates.det_lastRowMatrix_complex, FirstDiagonalMatrixUnit, ← smul_vecMulVec, vecMulVec_eq (ι := Fin 1), det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct, Pi.single_apply]
  exact gam_mul h
theorem lastRowSection_lastBasisVector : sS k (eA _ ℂ) = 1 := by
  have : eA (k + 1 + 1) ℂ (Fin.last _) = 1 := by simp [eA]
  simp [sS, this, gam_one, WhittakerEstimates.sV_eA_eq_one]
end RankinSelbergTheory.PoleAnalysis.MirabolicBlockInduction
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.PoleAnalysis.MirabolicBlockInduction
open scoped Classical ComplexOrder Matrix.Norms.Operator ComplexConjugate
open AutomorphicRepresentationsGL ArchimedeanUnfolding₂
open SymplecticTransfer (UniT eA)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb xk)
variable {j : ℕ}
theorem emb_c {a b : ℕ} (h : a ≤ b) : Continuous (emb h : GL (Fin a) ℂ → GL (Fin b) ℂ) := by
  have c : Continuous (LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix b : Matrix (Fin a) (Fin a) ℂ → _) := by unfold LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix; fun_prop
  rw [Units.continuous_iff]
  refine ⟨c.comp Units.continuous_val, ?_⟩
  have : (fun x : GL (Fin a) ℂ => ((emb h x)⁻¹ : GL (Fin b) ℂ).val) = fun x => LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix b (x⁻¹).val := funext fun x => by
    rw [← map_inv]; rfl
  exact this ▸ c.comp (Units.continuous_val.comp continuous_inv)
def xr (h : GL (Fin (j + 1 + 1)) ℂ) : Fin (j + 1 + 1) → ℂ := eA (j + 1 + 1) ℂ ᵥ* h.val
theorem continuous_xr : Continuous (xr (j := j)) := by
  have : xr (j := j) = fun h b => h.val (Fin.last _) b := funext fun h => funext fun b => LocalHarmonicAnalysis.MirabolicRankinSelberg.lastBasisVector_vecMul₂ _ b
  rw [this]
  exact continuous_pi fun b => SymplecticTransfer.gl_entry_cont (A := ℂ) _ _
def OO (j : ℕ) : Set (Fin (j + 1 + 1) → ℂ) := {x | x (Fin.last _) ∈ Metric.ball (1 : ℂ) (1 / 4)}
theorem isOpen_lastRowNhd : IsOpen (OO j) := Metric.isOpen_ball.preimage (continuous_apply (Fin.last (j + 1)))
theorem isUnit_sS {x : Fin (j + 1 + 1) → ℂ} (h : x ∈ OO j) : IsUnit (sS j x) := by
  rw [isUnit_iff_isUnit_det, det_lastRowSection x h]; exact isUnit_one
def Sg (x : Fin (j + 1 + 1) → ℂ) : GL (Fin (j + 1 + 1)) ℂ := if x ∈ OO j then toGL (sS j x) else 1
theorem lastRowSectionGL_eq {x : Fin (j + 1 + 1) → ℂ} (h : x ∈ OO j) : Sg x = toGL (sS j x) := if_pos h
theorem Sg_val_eq_sS {x : Fin (j + 1 + 1) → ℂ} (h : x ∈ OO j) : (Sg x).val = sS j x := by
  rw [lastRowSectionGL_eq h]; exact A1.toGL_val (isUnit_sS h)
theorem continuousOn_Sg : ContinuousOn (Sg (j := j)) (OO j) :=
  (toGL_contOn contDiff_sS₂.continuous.continuousOn isOpen_lastRowNhd fun x h => isUnit_sS h).congr fun x h => if_pos h
theorem measurable_lastRowSectionGL : Measurable (Sg (j := j)) := by
  have := ContinuousOn.measurable_piecewise (s := OO j) (f := Sg (j := j)) (g := fun _ => 1) continuousOn_Sg continuousOn_const
    isOpen_lastRowNhd.measurableSet
  convert this using 1
  funext x
  by_cases h : x ∈ OO j <;> simp [Set.piecewise, h, Sg]
theorem lastBasisVector_mem_lastRowNhd : eA (j + 1 + 1) ℂ ∈ OO j := by
  have : eA (j + 1 + 1) ℂ (Fin.last _) = 1 := by simp [eA]
  simp [OO, this]
theorem Sg_eA_eq_one : Sg (eA (j + 1 + 1) ℂ) = 1 := Units.ext ((Sg_val_eq_sS lastBasisVector_mem_lastRowNhd).trans lastRowSection_lastBasisVector)
theorem det_lastRowSectionGL {x : Fin (j + 1 + 1) → ℂ} (h : x ∈ OO j) : GeneralLinearGroup.det (Sg x) = 1 :=
  Units.ext (by
    show (Sg x).val.det = 1
    rw [Sg_val_eq_sS h, det_lastRowSection x h])
def yy (h : GL (Fin (j + 1 + 1)) ℂ) : GL (Fin (j + 1 + 1)) ℂ := h * (Sg (xr h))⁻¹
theorem eA_vecMul_yy {h : GL (Fin (j + 1 + 1)) ℂ} (c : xr h ∈ OO j) : eA (j + 1 + 1) ℂ ᵥ* (yy h).val = eA (j + 1 + 1) ℂ := by
  have a : eA (j + 1 + 1) ℂ ᵥ* (Sg (xr h)).val = eA (j + 1 + 1) ℂ ᵥ* h.val := by rw [Sg_val_eq_sS c, lastBasisVector_vecMul_lastRowSection]; rfl
  rw [yy, Units.val_mul, ← vecMul_vecMul, ← a, vecMul_vecMul, ← Units.val_mul, mul_inv_cancel]
  simp
theorem continuousOn_yy : ContinuousOn (yy (j := j)) (xr ⁻¹' OO j) :=
  continuousOn_id.mul (continuousOn_Sg.comp continuous_xr.continuousOn fun _ h => h).inv
def SectionQuotientBlock (h : GL (Fin (j + 1 + 1)) ℂ) : GL (Fin (j + 1)) ℂ := if xr h ∈ OO j then UpperLeftBlock₄ (yy h) else 1
theorem Tt_eq {h : GL (Fin (j + 1 + 1)) ℂ} (c : xr h ∈ OO j) : SectionQuotientBlock h = UpperLeftBlock₄ (yy h) := if_pos c
theorem exists_yy_eq_xk_mul_emb {h : GL (Fin (j + 1 + 1)) ℂ} (c : xr h ∈ OO j) :
    ∃ a, yy h = xk (Nat.lt_succ_self (j + 1)) a * emb (Nat.le_succ (j + 1)) (SectionQuotientBlock h) := by
  rw [Tt_eq c]; exact mirabolic_decomposition (eA_vecMul_yy c)
theorem Tt_contOn : ContinuousOn (SectionQuotientBlock (j := j)) (xr ⁻¹' OO j) := by
  have o : IsOpen (xr ⁻¹' OO j) := isOpen_lastRowNhd.preimage continuous_xr
  have s : Continuous fun m : Matrix (Fin (j + 1 + 1)) (Fin (j + 1 + 1)) ℂ =>
      m.submatrix (Fin.castSucc : Fin (j + 1) → _) Fin.castSucc := continuous_id.matrix_submatrix _ _
  refine (toGL_contOn (f := fun h => (yy h).val.submatrix Fin.castSucc Fin.castSucc) ?_ o fun h c => isUnit_submatrix_of_vecMul_eA_eq (eA_vecMul_yy c)).congr
    fun h c => if_pos c
  exact s.comp_continuousOn (Units.continuous_val.comp_continuousOn continuousOn_yy)
theorem Tt_meas : Measurable (SectionQuotientBlock (j := j)) := by
  have := ContinuousOn.measurable_piecewise (s := xr ⁻¹' OO j) (f := SectionQuotientBlock (j := j)) (g := fun _ => 1) Tt_contOn continuousOn_const
    (isOpen_lastRowNhd.preimage continuous_xr).measurableSet
  convert this using 1
  funext x
  by_cases h : xr x ∈ OO j <;> simp [Set.piecewise, h, SectionQuotientBlock]
theorem lastRow_one₂ : xr (1 : GL (Fin (j + 1 + 1)) ℂ) = eA (j + 1 + 1) ℂ := by simp [xr]
theorem Tt_one : SectionQuotientBlock (1 : GL (Fin (j + 1 + 1)) ℂ) = 1 := by
  have c : xr (1 : GL (Fin (j + 1 + 1)) ℂ) ∈ OO j := lastRow_one₂ ▸ lastBasisVector_mem_lastRowNhd
  have := Bk_xk_mul_emb (k := j + 1) 0 1
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.xk_map_zero, map_one, mul_one] at this
  rw [Tt_eq c, yy, lastRow_one₂, Sg_eA_eq_one]
  simpa using this
theorem Tt_left (h1 : 1 ≤ j + 1) (h' : 1 ≤ j + 1 + 1) {u : GL (Fin (j + 1 + 1)) ℂ} (hu : UniT u) (t : ℂˣ)
    {h : GL (Fin (j + 1 + 1)) ℂ} (c : xr h ∈ OO j) : ∃ u', UniT u' ∧ SectionQuotientBlock (u * aT h' t * h) = u' * aT h1 t * SectionQuotientBlock h := by
  have e : xr (u * aT h' t * h) = xr h := eA_vecMul_mul_aT_mul_of_uniT h1 h' hu t h
  obtain ⟨a, ea⟩ := exists_yy_eq_xk_mul_emb c
  obtain ⟨a', u', hu', e'⟩ := mul_aT_mul_xk_mul_emb h1 h' hu t a (SectionQuotientBlock h)
  refine ⟨u', hu', ?_⟩
  have y : yy (u * aT h' t * h) = u * aT h' t * yy h := by rw [yy, e]; simp only [yy, mul_assoc]
  rw [Tt_eq (e ▸ c), y, ea, e', Bk_xk_mul_emb]
def LastRowProductFunction (f : (Fin (j + 1 + 1) → ℂ) → ℝ) (Φ : GL (Fin (j + 1)) ℂ → ℝ) (h : GL (Fin (j + 1 + 1)) ℂ) : ℝ := f (xr h) * Φ (SectionQuotientBlock h)
def inductiveStepElement (f : (Fin (j + 1 + 1) → ℂ) → ℝ) (Φ : GL (Fin (j + 1)) ℂ → ℝ) (pp : GL (Fin (j + 1)) ℂ → GL (Fin (j + 1)) ℂ)
    (h : GL (Fin (j + 1 + 1)) ℂ) : GL (Fin (j + 1 + 1)) ℂ :=
  if LastRowProductFunction f Φ h ≠ 0 then emb (Nat.le_succ (j + 1)) (pp (SectionQuotientBlock h)) * Sg (xr h) else 1
theorem localization_step (h1 : 1 ≤ j + 1) (h2 : 1 ≤ j + 1 + 1) {f : (Fin (j + 1 + 1) → ℂ) → ℝ} {Φ pp} {Ω' Ω} (hf : Continuous f)
    (ts : tsupport f ⊆ OO j) (fn : ∀ x, 0 ≤ f x) (f1 : f (eA _ ℂ) ≠ 0) (L : CutoffCoordinates h1 Ω' Φ pp)
    (hV : ∀ x ∈ tsupport f, ∀ p ∈ Ω', emb (Nat.le_succ (j + 1)) p * Sg x ∈ Ω) : CutoffCoordinates h2 Ω (LastRowProductFunction f Φ) (inductiveStepElement f Φ pp) := by
  have o : IsOpen (xr ⁻¹' OO j) := isOpen_lastRowNhd.preimage continuous_xr
  have z : ∀ x, x ∉ OO j → f x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (ts h)
  have pc : Continuous (LastRowProductFunction f Φ) := by
    show Continuous fun h => f (xr h) * Φ (SectionQuotientBlock h)
    refine continuous_of_tsupport fun h hh => (hf.comp continuous_xr).continuousAt.mul ?_
    have c : xr h ∈ OO j := ts (tsupport_comp_subset_preimage f continuous_xr (tsupport_mul_subset_left hh))
    exact L.cont.continuousAt.comp (Tt_contOn.continuousAt (o.mem_nhds c))
  have sup : ∀ {h}, LastRowProductFunction f Φ h ≠ 0 → f (xr h) ≠ 0 ∧ Φ (SectionQuotientBlock h) ≠ 0 := fun {h} e =>
    ⟨left_ne_zero_of_mul e, right_ne_zero_of_mul e⟩
  refine ⟨pc, fun h => mul_nonneg (fn _) (L.nn _), ?_, ?_, fun u hu t h => ?_, fun h e => ?_⟩
  · show f (xr 1) * Φ (SectionQuotientBlock 1) ≠ 0
    rw [lastRow_one₂, Tt_one]
    exact mul_ne_zero f1 L.one
  · refine Measurable.ite (pc.isOpen_preimage _ isOpen_compl_singleton).measurableSet ?_ measurable_const
    exact ((emb_c _).measurable.comp (L.meas.comp Tt_meas)).mul (measurable_lastRowSectionGL.comp continuous_xr.measurable)
  · have e : xr (u * aT h2 t * h) = xr h := eA_vecMul_mul_aT_mul_of_uniT h1 h2 hu t h
    by_cases c : xr h ∈ OO j
    · obtain ⟨u', hu', e'⟩ := Tt_left h1 h2 hu t c
      obtain ⟨i1, i2⟩ := L.inv u' hu' t (SectionQuotientBlock h)
      have p : LastRowProductFunction f Φ (u * aT h2 t * h) = LastRowProductFunction f Φ h := by simp only [LastRowProductFunction, e, e', i1]
      refine ⟨p, fun y => ?_⟩
      simp only [inductiveStepElement, p, if_pos y, e, e', i2 (sup y).2]
    · have p : ∀ h', xr h' = xr h → LastRowProductFunction f Φ h' = 0 := fun h' e' => by simp only [LastRowProductFunction, e', z _ c, zero_mul]
      exact ⟨by rw [p _ e, p _ rfl], fun y => absurd (p _ rfl) y⟩
  · obtain ⟨a1, a2⟩ := sup e
    have c : xr h ∈ OO j := ts (subset_tsupport _ (Function.mem_support.2 a1))
    obtain ⟨b1, u', hu', e'⟩ := L.dec _ a2
    rw [inductiveStepElement, if_pos e]
    refine ⟨hV _ (subset_tsupport _ (Function.mem_support.2 a1)) _ b1, ?_⟩
    obtain ⟨a, ea⟩ := exists_yy_eq_xk_mul_emb c
    have d : GeneralLinearGroup.det (SectionQuotientBlock h) = GeneralLinearGroup.det h := by
      rw [← det_mirabolic a, ← ea, yy, map_mul, map_inv, det_lastRowSectionGL c, inv_one, mul_one]
    refine ⟨xk (Nat.lt_succ_self (j + 1)) a * emb (Nat.le_succ (j + 1)) u', (LocalHarmonicAnalysis.MirabolicRankinSelberg.uniT_xk _ _).mul (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_uni _ hu'), ?_⟩
    have h0 : h = yy h * Sg (xr h) := by simp [yy]
    rw [d] at e'
    conv_lhs => rw [h0, ea, e', map_mul, map_mul]
    rw [aT_succ h1 h2]
    simp only [mul_assoc]
end RankinSelbergTheory.PoleAnalysis.MirabolicBlockInduction
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.PoleAnalysis.MirabolicBlockInduction
open scoped Classical ComplexOrder Matrix.Norms.Operator ComplexConjugate
open AutomorphicRepresentationsGL ArchimedeanUnfolding₂ LocalIntegrandEulerProduct
open AutomorphicComparison (GLv)
open SymplecticTransfer (UniT eA)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb xk)
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {n : ℕ}
  {ρ : Cusp K (Fin n)} {w : CP K → LF n} {W0 : ∀ p : Pl K, GLv (Fin n) p → ℂ} {v : CP K} {F : LF n}
theorem localVector_unipotent_mul (B : Base ρ w W0) (h : IsAdmissibleOperatorImage ρ w v F) {u : GL (Fin n) ℂ} (hu : UniT u) (g : GL (Fin n) ℂ) :
    F (u * g) = c1 true u * F g := by
  obtain ⟨φ, p, q⟩ := B.phi h
  have ev : ∀ y, PartialWhittakerCoefficient (χb K true) 1 φ (jC v y) = F y := fun y => by
    simpa [B.cst, q] using ev_pt w F W0 (g := 1) rfl y
  have m : jC v (u * g) = ((WhittakerEstimates.eV K n v).ι u, (1 : GF K n)) * jC v g := by
    rw [WhittakerEstimates.complexPlaceInclusion_eq, WhittakerEstimates.complexPlaceInclusion_eq]
    simp
  have := WhittakerEstimates.bs_complexPlace true (v := v) (1 : G K n) rfl φ p u hu (jC v g)
  rw [one_mul, one_mul, ev, ← m, ev, ← WhittakerEstimates.c1_eq] at this
  exact this
def PP (ρ : Cusp K (Fin n)) (w : CP K → LF n) (v : CP K) (k : ℕ) (hk : 1 ≤ k) (hn : k < n) : Prop :=
  ∀ Ω ∈ 𝓝 (1 : GL (Fin k) ℂ), ∃ Φ pp, CutoffCoordinates hk Ω Φ pp ∧
    ∀ F, IsAdmissibleOperatorImage ρ w v F → ∃ F', IsAdmissibleOperatorImage ρ w v F' ∧ ∀ g, F' (emb hn.le g) = (Φ g : ℂ) * F (emb hn.le (g * (pp g)⁻¹))
theorem localProperty_one (hk : 1 ≤ 1) (hn : 1 < n) : PP ρ w v 1 hk hn := fun Ω hΩ => by
  refine ⟨fun _ => 1, fun _ => 1, ⟨continuous_const, fun _ => zero_le_one, one_ne_zero, measurable_const, fun u hu t h => ⟨rfl, fun _ => rfl⟩,
    fun h _ => ⟨mem_of_mem_nhds hΩ, 1, UniT.one, ?_⟩⟩, fun F hF => ⟨F, hF, fun g => by simp⟩⟩
  rw [one_mul, mul_one, aT, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_self, sc_det]
theorem PP_succ_of_PP (B : Base ρ w W0) (j : ℕ) (h1 : 1 ≤ j + 1) (h2 : 1 ≤ j + 1 + 1) (hn1 : j + 1 < n) (hn : j + 1 + 1 < n)
    (IH : PP ρ w v (j + 1) h1 hn1) : PP ρ w v (j + 1 + 1) h2 hn := fun Ω hΩ => by
  obtain ⟨V, Vo, V1, VV⟩ := exists_open_nhds_one_mul_subset hΩ
  obtain ⟨Φ', pp', L, HF⟩ := IH (emb (Nat.le_succ (j + 1)) ⁻¹' V) ((Vo.preimage (emb_c _)).mem_nhds (by simpa using V1))
  have Uo : IsOpen (OO j ∩ Sg ⁻¹' V) := continuousOn_Sg.isOpen_inter_preimage isOpen_lastRowNhd Vo
  have eU : eA (j + 1 + 1) ℂ ∈ OO j ∩ Sg ⁻¹' V := ⟨lastBasisVector_mem_lastRowNhd, by simpa [Sg_eA_eq_one] using V1⟩
  obtain ⟨f, fs, fc, fsm, fr, f1⟩ := exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (Uo.mem_nhds eU)
  have ts : tsupport f ⊆ OO j := fs.trans inter_subset_left
  have fn : ∀ x, 0 ≤ f x := fun x => (fr ⟨x, rfl⟩).1
  have f0 : f (eA _ ℂ) ≠ 0 := by rw [f1]; exact one_ne_zero
  have z : ∀ x, x ∉ OO j → f x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (ts h)
  refine ⟨LastRowProductFunction f Φ', inductiveStepElement f Φ' pp', localization_step h1 h2 fsm.continuous ts fn f0 L fun x hx p hp => VV (Set.mul_mem_mul hp (fs hx).2), fun F hF => ?_⟩
  obtain ⟨F₁, l₁, e₁⟩ := HF F hF
  have cs : ContDiff ℝ (⊤ : ℕ∞) fun x => (f x : ℂ) := Complex.ofRealCLM.contDiff.comp fsm
  have ck : HasCompactSupport fun x => (f x : ℂ) := fc.comp_left Complex.ofReal_zero
  have ct : tsupport (fun x => (f x : ℂ)) ⊆ tsupport f := tsupport_comp_subset Complex.ofReal_zero f
  obtain ⟨F₂, l₂, e₂⟩ := B.step WhittakerEstimates.stepW_holds l₁ hn cs ck contDiff_sS₂ fun x hx => by
    rw [det_lastRowSection x (ts (ct hx))]; exact one_ne_zero
  refine ⟨F₂, l₂, fun g => ?_⟩
  rw [e₂ g]
  show (f (xr g) : ℂ) * F₁ (emb hn.le (g * (toGL (sS j (xr g)))⁻¹)) = _
  by_cases c : xr g ∈ OO j
  · obtain ⟨a, ea⟩ := exists_yy_eq_xk_mul_emb c
    rw [← lastRowSectionGL_eq c]
    have y : g * (Sg (xr g))⁻¹ = xk (Nat.lt_succ_self (j + 1)) a * emb (Nat.le_succ (j + 1)) (SectionQuotientBlock g) := ea
    have u : UniT (emb hn.le (xk (Nat.lt_succ_self (j + 1)) a)) := LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_uni _ (LocalHarmonicAnalysis.MirabolicRankinSelberg.uniT_xk _ _)
    have k : ∀ {G : LF n}, IsAdmissibleOperatorImage ρ w v G → ∀ q : GL (Fin (j + 1)) ℂ, G (emb hn.le (xk (Nat.lt_succ_self (j + 1)) a * emb (Nat.le_succ (j + 1)) q)) =
        c1 true (emb hn.le (xk (Nat.lt_succ_self (j + 1)) a)) * G (emb hn1.le q) := fun {G} hG q => by
      rw [map_mul, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_emb, localVector_unipotent_mul B hG u]
    rw [y, k l₁, e₁]
    by_cases d : LastRowProductFunction f Φ' g ≠ 0
    · have q : g * (emb (Nat.le_succ (j + 1)) (pp' (SectionQuotientBlock g)) * Sg (xr g))⁻¹ = xk (Nat.lt_succ_self (j + 1)) a *
          emb (Nat.le_succ (j + 1)) (SectionQuotientBlock g * (pp' (SectionQuotientBlock g))⁻¹) := by
        rw [_root_.mul_inv_rev, ← mul_assoc, y, mul_assoc, map_mul (emb (Nat.le_succ (j + 1))), map_inv]
      rw [inductiveStepElement, if_pos d, q, k hF]
      simp only [LastRowProductFunction]
      push_cast
      ring
    · have d' : (f (xr g) : ℂ) * (Φ' (SectionQuotientBlock g) : ℂ) = 0 := by
        rw [← Complex.ofReal_mul]; exact Complex.ofReal_eq_zero.2 (not_not.1 d)
      rw [not_not.1 d]
      simp only [Complex.ofReal_zero, zero_mul]
      linear_combination (c1 true (emb hn.le (xk (Nat.lt_succ_self (j + 1)) a)) * F (emb hn1.le (SectionQuotientBlock g * (pp' (SectionQuotientBlock g))⁻¹))) * d'
  · have d : LastRowProductFunction f Φ' g = 0 := by simp only [LastRowProductFunction, z _ c, zero_mul]
    rw [z _ c, d]
    simp
theorem t5 : T5 := fun K _ _ _ n m hm h ρ w W0 v B Ω hΩ => by
  have all : ∀ k (hk : 1 ≤ k) (hn : k < n), PP ρ w v k hk hn := by
    intro k
    induction k with
    | zero => exact fun hk => absurd hk (by norm_num)
    | succ k ih =>
      intro hk hn
      rcases k with _ | j
      · exact localProperty_one hk hn
      · exact PP_succ_of_PP B j (by omega) hk (by omega) hn (ih (by omega) (by omega))
  exact all m hm h Ω hΩ
end RankinSelbergTheory.PoleAnalysis.MirabolicBlockInduction
end
end
