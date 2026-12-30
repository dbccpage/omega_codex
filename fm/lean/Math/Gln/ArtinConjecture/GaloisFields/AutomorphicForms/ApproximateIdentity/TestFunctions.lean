import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ApproximateIdentity.CongruenceSubgroups
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PoincareSeries.GeneralisedEigenfunctions
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Filter Topology Set IsDedekindDomain MeasureTheory
open scoped ContDiff Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.SmoothL2Approximation
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGaloisProofs.BoundedMeasurableKey ArtinGaloisProofs.EigenfunctionModule₂

variable {k : Type} [Field k] [NumberField k] {r : ℕ} [IsTotallyComplex k]

theorem sum_mul_archTupleOne (P : ArchimedeanMatrixTuple k r) (w : InfinitePlace k) (i j : Fin r) : ∑ l, P w i l * archTupleOne k r w l j = P w i j := by
  simp [archTupleOne, mul_ite, Finset.sum_ite_eq']

theorem sum_archTupleOne_mul (P : ArchimedeanMatrixTuple k r) (w : InfinitePlace k) (i j : Fin r) : ∑ l, archTupleOne k r w i l * P w l j = P w i j := by
  simp [archTupleOne, ite_mul, Finset.sum_ite_eq]

theorem Ac_one : ArchimedeanCoordinates (1 : RamanujanSelberg.G k r) = archTupleOne k r := Ac_of_fst 1 fun i j => by rw [Units.val_one, one_fst]

theorem Ac_inv_of {c : RamanujanSelberg.G k r} (hc : ArchimedeanCoordinates c = archTupleOne k r) : ArchimedeanCoordinates c⁻¹ = archTupleOne k r := by
  funext w i j
  have := congrFun (congrFun (congrFun (Ac_one (k := k) (r := r)) w) i) j
  rw [← inv_mul_cancel c, Ac_mul, hc, sum_mul_archTupleOne] at this
  exact this

def IsCongruenceTestFunction (Sg : Finset (RamanujanSelberg.Pl k)) (N : ℕ) (f : RamanujanSelberg.G k r → ℂ) : Prop :=
  ∃ Φ : ArchimedeanMatrixTuple k r × ArchimedeanMatrixTuple k r → ℂ, ContDiff ℝ ∞ Φ ∧ ∀ g, f g = Φ (ArchimedeanCoordinates g, ArchimedeanCoordinates g⁻¹) * congruenceIndicator Sg N g

theorem isCongruenceTestFunction_mul_right {Sg : Finset (RamanujanSelberg.Pl k)} {N : ℕ} {f : RamanujanSelberg.G k r → ℂ} (hf : IsCongruenceTestFunction Sg N f) {c : RamanujanSelberg.G k r}
    (hc : ArchimedeanCoordinates c = archTupleOne k r) (hcU : c ∈ CongruenceSubgroupAtPlaces Sg N) (g : RamanujanSelberg.G k r) : f (g * c) = f g := by
  obtain ⟨Φ, -, e⟩ := hf
  have h1 : ArchimedeanCoordinates (g * c) = ArchimedeanCoordinates g := by funext w i j; rw [Ac_mul, hc, sum_mul_archTupleOne]
  have h2 : ArchimedeanCoordinates (g * c)⁻¹ = ArchimedeanCoordinates g⁻¹ := by funext w i j; rw [mul_inv_rev, Ac_mul, Ac_inv_of hc, sum_archTupleOne_mul]
  rw [e, e, h1, h2, congruenceIndicator_mul_right hcU]

theorem isCongruenceTestFunction_mul_left {Sg : Finset (RamanujanSelberg.Pl k)} {N : ℕ} {f : RamanujanSelberg.G k r → ℂ} (hf : IsCongruenceTestFunction Sg N f) {c : RamanujanSelberg.G k r}
    (hc : ArchimedeanCoordinates c = archTupleOne k r) (hcU : c ∈ CongruenceSubgroupAtPlaces Sg N) (g : RamanujanSelberg.G k r) : f (c * g) = f g := by
  obtain ⟨Φ, -, e⟩ := hf
  have h1 : ArchimedeanCoordinates (c * g) = ArchimedeanCoordinates g := by funext w i j; rw [Ac_mul, hc, sum_archTupleOne_mul]
  have h2 : ArchimedeanCoordinates (c * g)⁻¹ = ArchimedeanCoordinates g⁻¹ := by funext w i j; rw [mul_inv_rev, Ac_mul, Ac_inv_of hc, sum_mul_archTupleOne]
  rw [e, e, h1, h2, congruenceIndicator_mul_left hcU]

theorem finiteEmbedding_mem_congruenceSubgroupAtPlaces {Sg : Finset (RamanujanSelberg.Pl k)} {N : ℕ} {v : RamanujanSelberg.Pl k} (hv : v ∉ Sg) {x : GL (Fin r) (v.adicCompletion k)}
    (hx : x ∈ RamanujanSelberg.KO v r) : (RamanujanSelberg.finitePlaceEmbedding v x : RamanujanSelberg.G k r) ∈ CongruenceSubgroupAtPlaces Sg N := by
  intro v'
  by_cases h : v' = v
  · subst h
    rw [cpt_jFin_same]
    exact ⟨hx, fun h' => absurd h' hv⟩
  · rw [cpt_jFin_ne v v' h]
    exact ⟨(RamanujanSelberg.KO v' r).one_mem, fun _ i j => by simp⟩

theorem testFunction_of_isCongruenceTestFunction {Sg : Finset (RamanujanSelberg.Pl k)} {N : ℕ} (hN : 0 < N) {f : RamanujanSelberg.G k r → ℂ} (hf : IsCongruenceTestFunction Sg N f)
    (hc : HasCompactSupport f) : IsAdelicTestFunction₂ Sg f := by
  obtain ⟨Φ, hΦ, e⟩ := hf
  have hF : IsCongruenceTestFunction Sg N f := ⟨Φ, hΦ, e⟩
  have hχ := isArchInvariantContinuous_congruenceIndicator (r := r) Sg N hN
  have hinv : IsCongruenceTestFunction Sg N fun g => f g⁻¹ := ⟨fun z => Φ (z.2, z.1), hΦ.comp (contDiff_snd.prodMk contDiff_fst),
    fun g => by show f g⁻¹ = Φ (ArchimedeanCoordinates g⁻¹, ArchimedeanCoordinates g) * congruenceIndicator Sg N g; rw [e, inv_inv, congruenceIndicator_inv]⟩
  have lev : ∀ u : RamanujanSelberg.G k r, (∀ i j, (u.val i j).1 = if i = j then 1 else 0) →
      (∀ v, cpt v u ∈ RamanujanSelberg.KO v r ∧ ∀ i j, Valued.v (((cpt v u).val - 1) i j) ≤ Valued.v (N : v.adicCompletion k)) →
      ArchimedeanCoordinates u = archTupleOne k r ∧ u ∈ CongruenceSubgroupAtPlaces Sg N := by
    intro u h1 h2
    refine ⟨Ac_of_fst u h1, fun v => ⟨(h2 v).1, fun _ i j => ?_⟩⟩
    rw [← Matrix.sub_apply]; exact (h2 v).2 i j
  refine ⟨Smo_of_InS_of_isArchInvariantContinuous hχ ⟨Φ, hΦ, e⟩, Smo_of_InS_of_isArchInvariantContinuous hχ hinv, hc, ⟨N, hN, fun u h1 h2 g => ?_, fun u h1 h2 g => ?_⟩,
    fun v hv => ⟨fun g hg => ?_, fun x hx g => ?_⟩⟩
  · obtain ⟨a, b⟩ := lev u h1 h2
    exact isCongruenceTestFunction_mul_right hF a b g
  · obtain ⟨a, b⟩ := lev u h1 h2
    show f (g * u)⁻¹ = f g⁻¹
    rw [mul_inv_rev]
    exact isCongruenceTestFunction_mul_left hF (Ac_inv_of a) ((CongruenceSubgroupAtPlaces Sg N).inv_mem b) g⁻¹
  · have : congruenceIndicator Sg N g ≠ 0 := by
      intro h0; apply hg; rw [e, h0, mul_zero]
    have hm : g ∈ CongruenceSubgroupAtPlaces Sg N := by
      by_contra hn
      exact this (Set.indicator_of_notMem hn _)
    exact (hm v).1
  · exact isCongruenceTestFunction_mul_right hF (Ac_of_fst _ (jFin_fst v x)) (finiteEmbedding_mem_congruenceSubgroupAtPlaces hv hx) g

def Bd (Sg : Finset (RamanujanSelberg.Pl k)) (N : ℕ) (ρ : ℝ) : Set (RamanujanSelberg.G k r) :=
  {g | (∀ w i j, ‖ArchimedeanCoordinates g w i j - archTupleOne k r w i j‖ ≤ ρ ∧ ‖ArchimedeanCoordinates g⁻¹ w i j - archTupleOne k r w i j‖ ≤ ρ) ∧ g ∈ CongruenceSubgroupAtPlaces Sg N}

theorem Bd_closed (Sg : Finset (RamanujanSelberg.Pl k)) (N : ℕ) (hN : 0 < N) (ρ : ℝ) : IsClosed (Bd (r := r) Sg N ρ) := by
  have e : Bd (r := r) Sg N ρ = (⋂ w, ⋂ i, ⋂ j, ({g : RamanujanSelberg.G k r | ‖ArchimedeanCoordinates g w i j - archTupleOne k r w i j‖ ≤ ρ} ∩
      {g : RamanujanSelberg.G k r | ‖ArchimedeanCoordinates g⁻¹ w i j - archTupleOne k r w i j‖ ≤ ρ})) ∩ ((CongruenceSubgroupAtPlaces Sg N : Subgroup (RamanujanSelberg.G k r)) : Set (RamanujanSelberg.G k r)) := by
    ext g; simp [Bd]
  rw [e]
  refine IsClosed.inter ?_ (isClopen_congruenceSubgroup Sg N hN).1
  refine isClosed_iInter fun w => isClosed_iInter fun i => isClosed_iInter fun j => IsClosed.inter ?_ ?_
  · have hc : Continuous fun g : RamanujanSelberg.G k r => ArchimedeanCoordinates g w i j :=
      (continuous_apply j).comp ((continuous_apply i).comp ((continuous_apply w).comp Ac_cont))
    exact isClosed_le (hc.sub continuous_const).norm continuous_const
  · have hc : Continuous fun g : RamanujanSelberg.G k r => ArchimedeanCoordinates g⁻¹ w i j :=
      (continuous_apply j).comp ((continuous_apply i).comp ((continuous_apply w).comp (Ac_cont.comp continuous_inv)))
    exact isClosed_le (hc.sub continuous_const).norm continuous_const

theorem Bd_cpt (Sg : Finset (RamanujanSelberg.Pl k)) (N : ℕ) (hN : 0 < N) (ρ : ℝ) : IsCompact (Bd (r := r) Sg N ρ) :=
  (isCompact_boundedIntegralElements (ρ + 1)).of_isClosed_subset (Bd_closed Sg N hN ρ) (bd_sub ρ Sg N)

def archimedeanBumpAtZero (ρ : ℝ) (hρ : 0 < ρ) : ContDiffBump (0 : ArchimedeanMatrixTuple k r) := ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩

def Phi (ρ : ℝ) (hρ : 0 < ρ) (z : ArchimedeanMatrixTuple k r × ArchimedeanMatrixTuple k r) : ℝ :=
  archimedeanBumpAtZero (k := k) (r := r) ρ hρ (z.1 - archTupleOne k r) * archimedeanBumpAtZero (k := k) (r := r) ρ hρ (z.2 - archTupleOne k r)

theorem contDiff_archimedeanBump (ρ : ℝ) (hρ : 0 < ρ) : ContDiff ℝ ∞ (Phi (k := k) (r := r) ρ hρ) :=
  ((archimedeanBumpAtZero (k := k) (r := r) ρ hρ).contDiff.comp (contDiff_fst.sub contDiff_const)).mul
    ((archimedeanBumpAtZero (k := k) (r := r) ρ hρ).contDiff.comp (contDiff_snd.sub contDiff_const))

theorem Phi_ne (ρ : ℝ) (hρ : 0 < ρ) {z : ArchimedeanMatrixTuple k r × ArchimedeanMatrixTuple k r} (h : Phi ρ hρ z ≠ 0) :
    ‖z.1 - archTupleOne k r‖ < ρ ∧ ‖z.2 - archTupleOne k r‖ < ρ := by
  have h1 : archimedeanBumpAtZero (k := k) (r := r) ρ hρ (z.1 - archTupleOne k r) ≠ 0 := left_ne_zero_of_mul h
  have h2 : archimedeanBumpAtZero (k := k) (r := r) ρ hρ (z.2 - archTupleOne k r) ≠ 0 := right_ne_zero_of_mul h
  have s1 : z.1 - archTupleOne k r ∈ Function.support (archimedeanBumpAtZero (k := k) (r := r) ρ hρ) := h1
  have s2 : z.2 - archTupleOne k r ∈ Function.support (archimedeanBumpAtZero (k := k) (r := r) ρ hρ) := h2
  rw [ContDiffBump.support_eq] at s1 s2
  exact ⟨by simpa [archimedeanBumpAtZero] using s1, by simpa [archimedeanBumpAtZero] using s2⟩

theorem Phi_nonneg (ρ : ℝ) (hρ : 0 < ρ) (z : ArchimedeanMatrixTuple k r × ArchimedeanMatrixTuple k r) : 0 ≤ Phi ρ hρ z :=
  mul_nonneg (ContDiffBump.nonneg _) (ContDiffBump.nonneg _)

theorem Phi_one (ρ : ℝ) (hρ : 0 < ρ) : Phi (k := k) (r := r) ρ hρ (archTupleOne k r, archTupleOne k r) = 1 := by
  simp only [Phi, sub_self]
  rw [ContDiffBump.one_of_mem_closedBall _ (Metric.mem_closedBall_self (archimedeanBumpAtZero (k := k) (r := r) ρ hρ).rIn_pos.le), one_mul]

theorem entry_le (P : ArchimedeanMatrixTuple k r) (w : InfinitePlace k) (i j : Fin r) : ‖P w i j‖ ≤ ‖P‖ :=
  (norm_le_pi_norm (P w i) j).trans ((norm_le_pi_norm (P w) i).trans (norm_le_pi_norm P w))

def bumpTimesIndicator (Sg : Finset (RamanujanSelberg.Pl k)) (N : ℕ) (ρ : ℝ) (hρ : 0 < ρ) (g : RamanujanSelberg.G k r) : ℝ :=
  Phi ρ hρ (ArchimedeanCoordinates g, ArchimedeanCoordinates g⁻¹) * Set.indicator ((CongruenceSubgroupAtPlaces Sg N : Subgroup (RamanujanSelberg.G k r)) : Set (RamanujanSelberg.G k r)) (fun _ => 1) g

theorem mem_bounded_of_congruenceBump_ne_zero {Sg : Finset (RamanujanSelberg.Pl k)} {N : ℕ} {ρ : ℝ} {hρ : 0 < ρ} {g : RamanujanSelberg.G k r} (h : bumpTimesIndicator Sg N ρ hρ g ≠ 0) :
    g ∈ Bd Sg N ρ := by
  have h1 := Phi_ne ρ hρ (left_ne_zero_of_mul h)
  have h2 : g ∈ CongruenceSubgroupAtPlaces Sg N := by
    by_contra hn
    exact (right_ne_zero_of_mul h) (Set.indicator_of_notMem hn _)
  refine ⟨fun w i j => ⟨?_, ?_⟩, h2⟩
  · exact ((entry_le _ w i j).trans h1.1.le)
  · exact ((entry_le _ w i j).trans h1.2.le)

theorem continuous_congruenceBump (Sg : Finset (RamanujanSelberg.Pl k)) (N : ℕ) (hN : 0 < N) (ρ : ℝ) (hρ : 0 < ρ) :
    Continuous (bumpTimesIndicator (r := r) Sg N ρ hρ) :=
  ((contDiff_archimedeanBump ρ hρ).continuous.comp (Ac_cont.prodMk (Ac_cont.comp continuous_inv))).mul
    ((isClopen_congruenceSubgroup Sg N hN).continuous_indicator continuous_const)

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem hasCompactSupport_aF (Sg : Finset (RamanujanSelberg.Pl k)) (N : ℕ) (hN : 0 < N) (ρ : ℝ) (hρ : 0 < ρ) :
    HasCompactSupport (bumpTimesIndicator (r := r) Sg N ρ hρ) :=
  HasCompactSupport.intro (Bd_cpt Sg N hN ρ) fun g hg => by by_contra h; exact hg (mem_bounded_of_congruenceBump_ne_zero h)

theorem congruenceBump_nonneg (Sg : Finset (RamanujanSelberg.Pl k)) (N : ℕ) (ρ : ℝ) (hρ : 0 < ρ) (g : RamanujanSelberg.G k r) : 0 ≤ bumpTimesIndicator Sg N ρ hρ g :=
  mul_nonneg (Phi_nonneg ρ hρ _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

theorem aF_apply_one (Sg : Finset (RamanujanSelberg.Pl k)) (N : ℕ) (ρ : ℝ) (hρ : 0 < ρ) : bumpTimesIndicator (r := r) Sg N ρ hρ 1 = 1 := by
  rw [bumpTimesIndicator, inv_one, Ac_one, Phi_one, Set.indicator_of_mem ((CongruenceSubgroupAtPlaces Sg N).one_mem), one_mul]

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_alpha (μ : Measure (RamanujanSelberg.G k r)) [μ.IsHaarMeasure] (Sg : Finset (RamanujanSelberg.Pl k)) (N : ℕ) (hN : 0 < N)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ α : RamanujanSelberg.G k r → ℂ, IsAdelicTestFunction₂ Sg α ∧ Continuous α ∧ HasCompactSupport α ∧ ∫ h, α h ∂μ = 1 ∧
      ∫⁻ h, ‖α h‖ₑ ∂μ ≤ 1 ∧ ∀ g, α g ≠ 0 → g ∈ Bd Sg N ρ := by
  have ha := continuous_congruenceBump (r := r) Sg N hN ρ hρ
  have hac := hasCompactSupport_aF (r := r) Sg N hN ρ hρ
  have hI : 0 < ∫ h, bumpTimesIndicator Sg N ρ hρ h ∂μ :=
    ha.integral_pos_of_hasCompactSupport_nonneg_nonzero hac (congruenceBump_nonneg Sg N ρ hρ) (x := 1)
      (by rw [aF_apply_one]; exact one_ne_zero)
  obtain ⟨I, hIe⟩ : ∃ I, I = ∫ h, bumpTimesIndicator Sg N ρ hρ h ∂μ := ⟨_, rfl⟩
  rw [← hIe] at hI
  have hac' : HasCompactSupport fun g : RamanujanSelberg.G k r => bumpTimesIndicator Sg N ρ hρ g / I :=
    HasCompactSupport.intro (Bd_cpt (r := r) Sg N hN ρ) fun g hg => by
      by_contra h
      exact hg (mem_bounded_of_congruenceBump_ne_zero (hρ := hρ) fun (h0 : bumpTimesIndicator Sg N ρ hρ g = 0) => h (by rw [h0, zero_div]))
  refine ⟨fun g => ((bumpTimesIndicator Sg N ρ hρ g / I : ℝ) : ℂ), ?_, ?_, ?_, ?_, ?_, fun g hg => mem_bounded_of_congruenceBump_ne_zero (hρ := hρ)
    fun (h0 : bumpTimesIndicator Sg N ρ hρ g = 0) => hg (by simp [h0])⟩
  · refine testFunction_of_isCongruenceTestFunction hN ⟨fun z => ((Phi (k := k) (r := r) ρ hρ z / I : ℝ) : ℂ),
      Complex.ofRealCLM.contDiff.comp ((contDiff_archimedeanBump ρ hρ).div_const I), fun g => ?_⟩ ?_
    · simp only [bumpTimesIndicator, congruenceIndicator, Set.indicator]
      split_ifs <;> simp
    · exact hac'.comp_left Complex.ofReal_zero
  · exact Complex.continuous_ofReal.comp (ha.div_const I)
  · exact hac'.comp_left Complex.ofReal_zero
  · rw [integral_complex_ofReal, integral_div, ← hIe, div_self hI.ne', Complex.ofReal_one]
  · have hi : Integrable (fun g => bumpTimesIndicator Sg N ρ hρ g / I) μ :=
      (ha.div_const I).integrable_of_hasCompactSupport hac'
    have e : ∀ g : RamanujanSelberg.G k r, ‖((bumpTimesIndicator Sg N ρ hρ g / I : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (bumpTimesIndicator Sg N ρ hρ g / I) := fun g => by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (congruenceBump_nonneg Sg N ρ hρ g) hI.le)]
    simp_rw [e]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun (g : RamanujanSelberg.G k r) => div_nonneg (congruenceBump_nonneg Sg N ρ hρ g) hI.le),
      integral_div, ← hIe, div_self hI.ne', ENNReal.ofReal_one]

end ArtinGaloisProofs.SmoothL2Approximation
