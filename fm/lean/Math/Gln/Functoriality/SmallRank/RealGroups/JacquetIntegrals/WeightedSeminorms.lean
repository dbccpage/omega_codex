import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.WhittakerFunctions.ArchimedeanSubgroup
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal ContDiff FourierTransform
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory.Ker
open AutomorphicRepresentationsGL RankinSelbergTheory RankinSelbergTheory.A1
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
theorem ht_one (g : ArchimedeanGL₃ K m) : 1 ≤ ht g := by unfold ht; linarith [norm_nonneg (rI g), norm_nonneg (rI g⁻¹)]
theorem ht_pos (g : ArchimedeanGL₃ K m) : 0 < ht g := one_pos.trans_le (ht_one g)
theorem ht_inv (g : ArchimedeanGL₃ K m) : ht g⁻¹ = ht g := by unfold ht; rw [inv_inv]; ring
theorem le_ht (g : ArchimedeanGL₃ K m) : ‖rI g‖ ≤ ht g := by unfold ht; linarith [norm_nonneg (rI g⁻¹)]
theorem le_ht' (g : ArchimedeanGL₃ K m) : ‖rI g⁻¹‖ ≤ ht g := ht_inv g ▸ le_ht g⁻¹
theorem ht_mul (a b : ArchimedeanGL₃ K m) : ht (a * b) ≤ ht a * ht b := by
  have h1 := norm_mul_le (rI a) (rI b)
  have h2 := norm_mul_le (rI b⁻¹) (rI a⁻¹)
  unfold ht
  rw [_root_.mul_inv_rev, map_mul, map_mul]
  have := norm_nonneg (rI a); have := norm_nonneg (rI b); have := norm_nonneg (rI a⁻¹); have := norm_nonneg (rI b⁻¹)
  nlinarith [mul_nonneg (norm_nonneg (rI a)) (norm_nonneg (rI b⁻¹)), mul_nonneg (norm_nonneg (rI b)) (norm_nonneg (rI a⁻¹))]
theorem ht_cont : Continuous (ht : ArchimedeanGL₃ K m → ℝ) :=
  (continuous_const.add isEmbedding_rI.continuous.norm).add (isEmbedding_rI.continuous.comp continuous_inv).norm
theorem div_ht {B D : ℝ} (B0 : 0 ≤ B) (g x : ArchimedeanGL₃ K m) (h : ht x ≤ D) (r : ℕ) : B / ht (g * x) ^ r ≤ B * D ^ r / ht g ^ r := by
  have a := ht_pos g; have b := ht_pos (g * x); have c := ht_pos x
  have : ht g ≤ D * ht (g * x) := by
    have := ht_mul (g * x) x⁻¹
    rw [mul_inv_cancel_right, ht_inv, mul_comm] at this
    exact this.trans (by gcongr)
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, ← mul_pow]
  gcongr
variable {φ : G K n → ℂ} {k r : ℕ} {B : ℝ}
def HasLocalDerivativeBound (k : ℕ) (B : ℝ) (φ : G K n → ℂ) (g : G K n) : Prop := ∀ i ≤ k, ‖iteratedFDeriv ℝ i (lc φ g) 1‖ ≤ B
def WeightedSeminormBound (r k : ℕ) (B : ℝ) (φ : G K n → ℂ) : Prop := ∀ g, HasLocalDerivativeBound k (B / ht g.1 ^ r) φ g
theorem HasLocalDerivativeBound.norm {g} (h : HasLocalDerivativeBound k B φ g) : ‖φ g‖ ≤ B := by simpa [lc_one] using h 0 k.zero_le
theorem HasLocalDerivativeBound.nn {g} (h : HasLocalDerivativeBound k B φ g) : 0 ≤ B := (norm_nonneg _).trans h.norm
theorem WeightedSeminormBound.nn (h : WeightedSeminormBound r k B φ) : 0 ≤ B := by
  have := (h 1).nn
  have p := pow_pos (ht_pos (1 : G K n).1) r
  by_contra! c
  exact absurd this (not_le.2 (div_neg_of_neg_of_pos c p))
theorem WeightedSeminormBound.sem (h : WeightedSeminormBound 0 k B φ) : RightDerivativesBounded₂ k B φ := fun i hi g => by simpa using h g i hi
theorem WeightedSeminormBound.mono (h : WeightedSeminormBound r k B φ) {B'} (b : B ≤ B') : WeightedSeminormBound r k B' φ := fun g i hi => (h g i hi).trans (by
  have := ht_pos g.1; gcongr)
theorem norm_iteratedFDeriv_localChart_le (hs : Sm φ) {g x} (h : HasLocalDerivativeBound k B φ (g * (x, 1))) {i} (hi : i ≤ k) :
    ‖iteratedFDeriv ℝ i (lc φ g) (rI x)‖ ≤ B * ‖rI x⁻¹‖ ^ i := by
  rw [((lc_ev φ g x).iteratedFDeriv ℝ i).eq_of_nhds]
  have e : ContinuousLinearMap.mul ℝ _ (rI x⁻¹) (rI x) + 0 = 1 := by simp [matrixRealisation_inv_mul]
  refine (norm_aff isOpen_range_rI (hs _) _ _ (e ▸ one_mem_range_matrixRealisation) i).trans ?_
  rw [e]
  have := h.nn
  gcongr
  exacts [h i hi, ContinuousLinearMap.opNorm_mul_apply_le ..]
theorem LS_rt_of_LS (hs : Sm φ) (x : G K n) {g} (h : HasLocalDerivativeBound k B φ (g * x)) {D : ℝ} (h1 : 1 ≤ D) (hD : ‖rI x.1⁻¹‖ * ‖rI x.1‖ ≤ D) :
    HasLocalDerivativeBound k (B * D ^ k) (SymplecticTransfer.rt x φ) g := fun i hi => by
  rw [(((localChart_rightTranslate φ x g).eventuallyEq_of_mem (isOpen_range_rI.mem_nhds one_mem_range_matrixRealisation)).iteratedFDeriv ℝ i).eq_of_nhds]
  have e : ContinuousLinearMap.mulLeftRight ℝ _ (rI x.1⁻¹) (rI x.1) 1 + 0 = 1 := by simp [matrixRealisation_inv_mul]
  refine (norm_aff isOpen_range_rI (hs _) _ _ (by rw [e]; exact one_mem_range_matrixRealisation) i).trans ?_
  rw [e]
  refine mul_le_mul (h i hi) ?_ (by positivity) h.nn
  exact (pow_le_pow_left₀ (norm_nonneg _) ((ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_le ..).trans hD) i).trans
    (pow_le_pow_right₀ h1 hi)
theorem WS_mul_right_of_WS (hs : Sm φ) (h : WeightedSeminormBound r k B φ) (x : ArchimedeanGL₃ K n) {D : ℝ} (hD : ht x ≤ D) :
    WeightedSeminormBound r k (B * D ^ (2 * k + r)) fun g => φ (g * (x, 1)) := fun g i hi => by
  have h1 := (ht_one x).trans hD
  have a : HasLocalDerivativeBound k (B * D ^ r / ht g.1 ^ r) φ (g * (x, 1)) := fun i hi => (h _ i hi).trans (div_ht h.nn g.1 x hD r)
  have b : ‖rI x⁻¹‖ * ‖rI x‖ ≤ D * D :=
    mul_le_mul ((le_ht' x).trans hD) ((le_ht x).trans hD) (norm_nonneg _) (zero_le_one.trans h1)
  exact (LS_rt_of_LS hs (x, 1) a (one_le_mul_of_one_le_of_one_le h1 h1) b i hi).trans_eq (by ring)
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
  {O K0 : Set W} {q u : W → ArchimedeanGL₃ K n} {Φ : W → ℂ}
theorem LS_fo_decay (Q : SmoothParametrisationData O K0 q) (P : IsBumpSupportedIn K0 Φ) (k N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : G K n → ℂ) (B : ℝ) g, SmoothBoundedFamily φ → 0 ≤ B →
    (∀ x ∈ K0, HasLocalDerivativeBound (N + k) B φ (g * (q x, 1))) → ∀ y, HasLocalDerivativeBound k (C * B * (1 + ‖y‖) ^ (-(N : ℝ))) (fo Φ q φ y) g := by
  obtain ⟨C, C0, hC⟩ := four_dec Q.cp N
  obtain ⟨a, a1, ha⟩ := unif Q.cp continuous_id (fun x _ => P.sm.contDiffAt) N
  have oS := (isOpen_range_rI (K := K) (n := n)).prod Q.op
  have sP : ContDiffOn ℝ ∞ (fun z : ArchimedeanMatrixAlgebra₂ K n × W => z.1 * rI (q z.2)) (range rI ×ˢ O) :=
    contDiffOn_fst.mul (Q.sm.comp contDiffOn_snd fun _ h => h.2)
  have mP : MapsTo (fun z : ArchimedeanMatrixAlgebra₂ K n × W => z.1 * rI (q z.2)) (range rI ×ˢ O) (range rI) := by
    rintro ⟨_, x⟩ ⟨⟨z, rfl⟩, -⟩; exact ⟨z * q x, map_mul ..⟩
  obtain ⟨D, D1, hD⟩ := unif Q.cp (c := fun x => ((1 : ArchimedeanMatrixAlgebra₂ K n), x)) (by fun_prop)
    (fun x hx => at_of oS sP ⟨one_mem_range_matrixRealisation, Q.sub hx⟩) (N + k)
  obtain ⟨D', hD'⟩ := Q.cp.exists_bound_of_continuousOn (f := fun x => rI (q x)⁻¹)
    ((isEmbedding_rI.continuous.comp_continuousOn Q.cont.inv).mono Q.sub)
  let c : ℝ := (N + k).factorial * max 1 D' ^ (N + k) * D ^ (N + k)
  refine ⟨C * (2 ^ N * c) * a, by positivity, fun φ B g h B0 hB y i hi => ?_⟩
  obtain ⟨m1, m2⟩ := mixed isOpen_range_rI Q.op ((h.sm g).comp sP mP) one_mem_range_matrixRealisation i
  set H0 := fun x => iteratedFDeriv ℝ i (fun z => lc φ g (z * rI (q x))) 1
  have e : iteratedFDeriv ℝ i (lc (fo Φ q φ y) g) 1 = 𝓕 (fun x => Φ x • H0 x) y := by
    rw [funext (fo_eq_integral y), ((iteratedFDeriv_integral_family (fun g => ((Q.cy P h.cont y).uncurry_right g).aestronglyMeasurable)
      (fun x => SmoothParametrisationData.sx h _ _) (Q.bd P h y)).2 i g).2, Real.fourier_eq]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have : lc (fun g => (ee x y * Φ x) * φ (g * (q x, 1))) g =ᶠ[𝓝 1] (ee x y * Φ x) • fun z => lc φ g (z * rI (q x)) :=
      mem_of_superset (isOpen_range_rI.mem_nhds one_mem_range_matrixRealisation) (by
        rintro _ ⟨z, rfl⟩
        simp [← map_mul, localChart_matrixRealisation, mul_assoc])
    simp only
    rw [(this.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_const_smul_apply, mul_smul]
    · rfl
    · refine (ContDiffAt.comp _ (g := lc φ g) ?_ (by fun_prop)).of_le (le_inf i)
      simpa using Sm.at h.sm g (q x)
  have b0 : ∀ j ≤ N, ∀ x ∈ K0, ‖iteratedFDeriv ℝ j H0 x‖ ≤ c * B := fun j hj x hx => by
    refine (m2 j x (Q.sub hx)).trans ((norm_comp isOpen_range_rI (h.sm g) oS sP mP ⟨one_mem_range_matrixRealisation, Q.sub hx⟩ (C := B * max 1 D' ^ (N + k))
      (D := D) (fun l hl => ?_) fun l l1 hl => (hD l (by omega) x hx).trans (le_self_pow₀ D1 (by omega))).trans ?_)
    · simp only [one_mul]
      refine (norm_iteratedFDeriv_localChart_le h.sm (hB x hx) (by omega)).trans (mul_le_mul_of_nonneg_left ?_ B0)
      exact (pow_le_pow_left₀ (norm_nonneg _) ((hD' x hx).trans (le_max_right 1 _)) l).trans
        (pow_le_pow_right₀ (le_max_left _ _) (by omega))
    · have : j + i ≤ N + k := by omega
      calc _ = (j + i).factorial * max 1 D' ^ (N + k) * D ^ (j + i) * B := by ring
        _ ≤ _ := by simp only [c]; gcongr
  rw [e]
  refine (hC _ (2 ^ N * a * (c * B)) (smooth_smul Q.op P.sm m1 (P.su.trans Q.sub))
    ((tsupport_smul_subset_left _ _).trans P.su) (fun j hj x hx => ?_) (by positivity) y).trans_eq (by ring)
  refine (norm_iteratedFDeriv_smul_le_two_pow Q.op P.sm.contDiffOn m1 (Q.sub hx) (fun l hl => ha l (hl.trans hj) x hx)
    fun l hl => b0 l (hl.trans hj) x hx).trans ?_
  gcongr; exact one_le_two
theorem q_ht (Q : SmoothParametrisationData O K0 q) : ∃ D : ℝ, 0 ≤ D ∧ ∀ x ∈ K0, ht (q x) ≤ D := by
  obtain ⟨D, hD⟩ := Q.cp.exists_bound_of_continuousOn (f := fun x => ht (q x))
    ((ht_cont.comp_continuousOn Q.cont).mono Q.sub)
  exact ⟨|D|, abs_nonneg _, fun x hx => (le_abs_self _).trans ((hD x hx).trans (le_abs_self _))⟩
theorem WS_fo_decay (Q : SmoothParametrisationData O K0 q) (P : IsBumpSupportedIn K0 Φ) (r k N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : G K n → ℂ) (B : ℝ), SmoothBoundedFamily φ →
    WeightedSeminormBound r (N + k) B φ → ∀ y, WeightedSeminormBound r k (C * B * (1 + ‖y‖) ^ (-(N : ℝ))) (fo Φ q φ y) := by
  obtain ⟨C, C0, hC⟩ := LS_fo_decay Q P k N
  obtain ⟨D, D0, hD⟩ := q_ht Q
  refine ⟨C * D ^ r, by positivity, fun φ B h hB y g i hi => ?_⟩
  have := hB.nn
  have := ht_pos g.1
  exact (hC φ (B * D ^ r / ht g.1 ^ r) g h (by positivity) (fun x hx j hj => (hB _ j hj).trans
    (div_ht hB.nn g.1 (q x) (hD x hx) r)) y i hi).trans_eq (by ring)
def HasLinearHeightGrowth (u : W → ArchimedeanGL₃ K n) : Prop := Continuous u ∧ ∃ c : ℝ, ∀ y, ht (u y) ≤ c * (1 + ‖y‖)
theorem WS_fo_mul_right_decay (Q : SmoothParametrisationData O K0 q) (P : IsBumpSupportedIn K0 Φ) (U : HasLinearHeightGrowth u) (r k : ℕ) : ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (φ : G K n → ℂ) (B : ℝ), SmoothBoundedFamily φ →
    WeightedSeminormBound r N B φ → ∀ y, WeightedSeminormBound r k (C * B * (1 + ‖y‖) ^ (-((Module.finrank ℝ W + 1 : ℕ) : ℝ)))
      fun g => 1 * fo Φ q φ y (g * (u y, 1)) := by
  obtain ⟨-, c, hc⟩ := U
  obtain ⟨C, C0, hC⟩ := WS_fo_decay Q P r k (Module.finrank ℝ W + 1 + (2 * k + r))
  refine ⟨Module.finrank ℝ W + 1 + (2 * k + r) + k, C * |c| ^ (2 * k + r), by positivity, fun φ B h hB y => ?_⟩
  have p : 0 < 1 + ‖y‖ := by positivity
  simp only [one_mul]
  refine (WS_mul_right_of_WS (Q.sm_fo P h y) (hC φ B h hB y) (u y) ((hc y).trans (mul_le_mul_of_nonneg_right (le_abs_self c) p.le))).mono
    (le_of_eq ?_)
  simp only [Real.rpow_neg p.le, Real.rpow_natCast, pow_add _ (Module.finrank ℝ W + 1), mul_pow]
  field_simp
end ArchimedeanWhittakerTheory.Ker
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal ContDiff FourierTransform
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory.Ker
open AutomorphicRepresentationsGL RankinSelbergTheory RankinSelbergTheory.A1
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
theorem firstCountableTopology_generalLinear₂ : FirstCountableTopology (G K n) := by
  have : SecondCountableTopology (G K n) := inferInstance
  exact TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _
theorem firstCountableTopology_archimedeanGeneralLinear : FirstCountableTopology (ArchimedeanGL₃ K n) := inferInstance
instance fcP : FirstCountableTopology (ArchimedeanGL₃ K n × G K n) := by
  have := firstCountableTopology_generalLinear₂ (K := K) (n := n); have := firstCountableTopology_archimedeanGeneralLinear (K := K) (n := n); infer_instance
structure IsSmoothKernelFamily (f : ArchimedeanGL₃ K n → G K n → ℂ) : Prop where
  cont : Continuous (Function.uncurry f)
  sm : ∀ z, Sm (f z)
  bd : ∀ r k, ∃ (C : ℝ) (N : ℕ), ∀ z, WeightedSeminormBound r k (C * ht z ^ N) (f z)
variable {f : ArchimedeanGL₃ K n → G K n → ℂ}
theorem IsSmoothKernelFamily.sb (h : IsSmoothKernelFamily f) (z) : SmoothBoundedFamily (f z) := ⟨h.cont.uncurry_left z, h.sm z, fun k => let ⟨_, _, e⟩ := h.bd 0 k; ⟨_, (e z).sem⟩⟩
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
  {O K0 : Set W} {q u : W → ArchimedeanGL₃ K n} {Φ : W → ℂ}
theorem continuous_integral_of_le_mul {Z : Type} [TopologicalSpace Z] [FirstCountableTopology Z] {F : W → Z → ℂ} {b : W → ℝ} {c : Z → ℝ}
    (hc : Continuous (Function.uncurry F)) (b1 : Integrable b) (cc : Continuous c) (b2 : ∀ y g, ‖F y g‖ ≤ b y * c g) :
    Continuous fun g => ∫ y, F y g := continuous_iff_continuousAt.2 fun g0 =>
  continuousAt_of_dominated (bound := fun y => ‖b y‖ * (‖c g0‖ + 1))
    (.of_forall fun g => (hc.uncurry_right g).aestronglyMeasurable)
    ((cc.norm.continuousAt.eventually_lt_const (lt_add_one ‖c g0‖)).mono fun g e => .of_forall fun y =>
      (b2 y g).trans ((le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left e.le (abs_nonneg _))))
    (b1.norm.mul_const _) (.of_forall fun y => (hc.uncurry_left y).continuousAt)
theorem IsSmoothKernelFamily.cj (h : IsSmoothKernelFamily f) (Q : SmoothParametrisationData O K0 q) (P : IsBumpSupportedIn K0 Φ) :
    Continuous fun p : W × ArchimedeanGL₃ K n × G K n => Φ p.1 * f p.2.1 (p.2.2 * (q p.1, 1)) :=
  continuous_mul_of_tsupport_subset Q.op P.sm.continuous (P.su.trans Q.sub) continuous_fst (h.cont.comp_continuousOn
    (continuousOn_snd.fst.prodMk (continuousOn_snd.snd.mul
      ((Q.cont.comp continuousOn_fst fun _ h => h).prodMk continuousOn_const))))
theorem IsSmoothKernelFamily.continuous_fourier_family₂ (h : IsSmoothKernelFamily f) (Q : SmoothParametrisationData O K0 q) (P : IsBumpSupportedIn K0 Φ) :
    Continuous fun p : W × ArchimedeanGL₃ K n × G K n => fo Φ q (f p.2.1) p.1 p.2.2 := by
  simp only [fo_eq_integral]
  obtain ⟨C, N, e⟩ := h.bd 0 0
  refine continuous_integral_of_le_mul (F := fun x (p : W × ArchimedeanGL₃ K n × G K n) => (ee x p.1 * Φ x) * f p.2.1 (p.2.2 * (q x, 1))) ?_ (P.int Q.cp).norm
    (c := fun p => C * ht p.2.1 ^ N) (continuous_const.mul ((ht_cont.comp continuous_snd.fst).pow N)) fun x p => ?_
  · simp only [mul_assoc]
    exact (c2 (f := ee) continuous_fourierKernel continuous_fst continuous_snd.fst).mul
      ((h.cj Q P).comp (continuous_fst.prodMk continuous_snd.snd))
  · rw [norm_mul, norm_mul, norm_fourierKernel, one_mul]; gcongr; exact RightDerivativesBounded.norm (e _).sem _
theorem IsSmoothKernelFamily.in_cont (h : IsSmoothKernelFamily f) (Q : SmoothParametrisationData O K0 q) (P : IsBumpSupportedIn K0 Φ) (U : HasLinearHeightGrowth u) :
    Continuous fun p : W × ArchimedeanGL₃ K n × G K n => 1 * fo Φ q (f p.2.1) p.1 (p.2.2 * (u p.1, 1)) :=
  continuous_const.mul ((h.continuous_fourier_family₂ Q P).comp (continuous_fst.prodMk (continuous_snd.fst.prodMk (continuous_snd.snd.mul
    ((U.1.comp continuous_fst).prodMk continuous_const)))))
theorem IsSmoothKernelFamily.st (h : IsSmoothKernelFamily f) (Q : SmoothParametrisationData O K0 q) (P : IsBumpSupportedIn K0 Φ) (U : HasLinearHeightGrowth u) : IsSmoothKernelFamily fun z => st Φ q u (f z) := by
  have B : ∀ r k, ∃ (C : ℝ) (N : ℕ), ∀ z y, WeightedSeminormBound r k (C * ht z ^ N * (1 + ‖y‖) ^ (-((Module.finrank ℝ W + 1 : ℕ) : ℝ)))
      fun g => 1 * fo Φ q (f z) y (g * (u y, 1)) := fun r k => by
    obtain ⟨N, C, -, hC⟩ := WS_fo_mul_right_decay Q P U r k
    obtain ⟨C', N', e⟩ := h.bd r N
    exact ⟨C * C', N', fun z y => by rw [mul_assoc C]; exact hC _ _ (h.sb z) (e z) y⟩
  have S := fun z => iteratedFDeriv_integral_family (ν := volume) (Φ := fun y g => 1 * fo Φ q (f z) y (g * (u y, 1)))
    (fun g => ((h.in_cont Q P U).comp (continuous_id.prodMk (continuous_const (y := (z, g))))).aestronglyMeasurable)
    (fun y => SmoothParametrisationData.sx ⟨(h.continuous_fourier_family₂ Q P).comp ((continuous_const (y := y)).prodMk ((continuous_const (y := z)).prodMk continuous_id)),
      Q.sm_fo P (h.sb z) y, fun k => let ⟨_, _, e⟩ := Q.exists_sem_fo_decay P (h.sb z) k 0; ⟨_, e y⟩⟩ _ _)
    fun k => let ⟨_, _, e⟩ := B 0 k; ⟨_, int_dec.const_mul _, fun y => (e z y).sem⟩
  refine ⟨?_, fun z => (S z).1, fun r k => ?_⟩
  · obtain ⟨C, N, e⟩ := B 0 0
    exact continuous_integral_of_le_mul (F := fun y (p : ArchimedeanGL₃ K n × G K n) => 1 * fo Φ q (f p.1) y (p.2 * (u y, 1))) (h.in_cont Q P U) int_dec
      (c := fun p => C * ht p.1 ^ N) (continuous_const.mul ((ht_cont.comp continuous_fst).pow N))
      fun y p => (RightDerivativesBounded.norm (e p.1 y).sem p.2).trans_eq (mul_comm _ _)
  · obtain ⟨C, N, e⟩ := B r k
    refine ⟨C * ∫ y : W, (1 + ‖y‖) ^ (-((Module.finrank ℝ W + 1 : ℕ) : ℝ)), N, fun z g i hi => ?_⟩
    refine (congrArg _ ((S z).2 i g).2).trans_le ((norm_integral_le_of_norm_le ((int_dec.const_mul _).div_const _)
      (.of_forall fun y => e z y g i hi)).trans_eq ?_)
    rw [integral_div, integral_const_mul]; ring
variable {ν : Measure (ArchimedeanGL₃ K n)} [ν.IsHaarMeasure] {w : ArchimedeanGL₃ K n → ℂ} {r : ℕ}
def RR (ν : Measure (ArchimedeanGL₃ K n)) (φ : G K n → ℂ) (w : ArchimedeanGL₃ K n → ℂ) (z : ArchimedeanGL₃ K n) : ℂ := ∫ x, φ (x⁻¹, 1) * w (z * x) ∂ν
theorem RR_const_mul_comp_mul_right (φ : G K n → ℂ) (c : ℂ) (a z) : RR ν (fun g => c * φ (g * (a, 1))) w z = c * RR ν φ w (z * a) := by
  rw [RR, RR, ← integral_const_mul, ← integral_mul_left_eq_self _ a]
  simp [mul_assoc]
theorem w_int (H : HtInt) (hp : IsPolynomiallyBounded w) : ∃ r : ℕ, ∀ z, Continuous w → Integrable (fun x => (ht x ^ r)⁻¹ * ‖w (z * x)‖) ν := by
  obtain ⟨r, hr⟩ := H K n ν inferInstance
  obtain ⟨C, s, e⟩ := hp
  refine ⟨r + s, fun z hc => (hr.const_mul (|C| * ht z ^ s)).mono' (((ht_cont.pow _).inv₀ fun x => (pow_pos (ht_pos x) _).ne').mul
    (hc.comp (continuous_const.mul continuous_id)).norm).aestronglyMeasurable (.of_forall fun x => ?_)⟩
  have := ht_pos x; have := ht_pos z; have := ht_pos (z * x)
  rw [Real.norm_of_nonneg (by positivity)]
  calc _ ≤ (ht x ^ (r + s))⁻¹ * (|C| * (ht z * ht x) ^ s) := by
        gcongr
        exact (e _).trans (by gcongr; exacts [le_abs_self _, ht_mul _ _])
    _ = _ := by field_simp; ring
theorem norm_mul_le_of_WS_zero {φ : G K n → ℂ} {B z} (h : WeightedSeminormBound r 0 B φ) (x) : ‖φ (x⁻¹, 1) * w (z * x)‖ ≤ B * ((ht x ^ r)⁻¹ * ‖w (z * x)‖) := by
  rw [norm_mul, ← mul_assoc]
  gcongr
  simpa [ht_inv, div_eq_mul_inv] using (h (x⁻¹, 1)).norm
theorem fubini_RR_integral_comm {Ψ : W → G K n → ℂ} {b : W → ℝ} {z} (hc : Continuous w) (I : Integrable (fun x => (ht x ^ r)⁻¹ * ‖w (z * x)‖) ν)
    (c : Continuous (Function.uncurry Ψ)) (b1 : Integrable b) (b2 : ∀ y, WeightedSeminormBound r 0 (b y) (Ψ y)) :
    Integrable (fun y => RR ν (Ψ y) w z) ∧ RR ν (fun g => ∫ y, Ψ y g) w z = ∫ y, RR ν (Ψ y) w z := by
  have J : Integrable (Function.uncurry fun y x => Ψ y (x⁻¹, 1) * w (z * x)) (volume.prod ν) :=
    (b1.mul_prod I).mono' ((c2 c continuous_fst (continuous_snd.inv.prodMk continuous_const)).mul
      (hc.comp (continuous_const.mul continuous_snd))).aestronglyMeasurable (.of_forall fun p => norm_mul_le_of_WS_zero (b2 p.1) p.2)
  refine ⟨J.integral_prod_left, ?_⟩
  simp only [RR, ← integral_mul_const]
  exact (integral_integral_swap J).symm
theorem exists_WS_zero_mul_comp_mul_right (Q : SmoothParametrisationData O K0 q) (P : IsBumpSupportedIn K0 Φ) {φ : G K n → ℂ} {B} (h : WeightedSeminormBound r 0 B φ) : ∃ D, 0 ≤ D ∧ ∀ (c : ℂ) x, ‖c‖ = 1 →
    WeightedSeminormBound r 0 (‖Φ x‖ * D) fun g => (c * Φ x) * φ (g * (q x, 1)) := by
  obtain ⟨D, D0, hD⟩ := q_ht Q
  have B0 := h.nn
  refine ⟨B * D ^ r, by positivity, fun c x c1 g i hi => ?_⟩
  obtain rfl : i = 0 := by omega
  simp only [norm_iteratedFDeriv_zero, lc_one, norm_mul, c1, one_mul, mul_div_assoc]
  by_cases hx : x ∈ K0
  · gcongr
    exact (h _).norm.trans ((div_ht B0 g.1 (q x) (hD x hx) r).trans_eq (mul_div_assoc ..))
  · simp [image_eq_zero_of_notMem_tsupport fun e => hx (P.su e)]
theorem continuous_mul_RR (Q : SmoothParametrisationData O K0 q) (P : IsBumpSupportedIn K0 Φ) {φ : G K n → ℂ} {B z} (s : Continuous φ) (h : WeightedSeminormBound r 0 B φ) (hc : Continuous w)
    (I : Integrable (fun x => (ht x ^ r)⁻¹ * ‖w (z * x)‖) ν) : Continuous fun x => Φ x * RR ν φ w (z * q x) := by
  obtain ⟨D, D0, bq⟩ := exists_WS_zero_mul_comp_mul_right Q P h
  simp only [← RR_const_mul_comp_mul_right]
  have cs : HasCompactSupport Φ := Q.cp.of_isClosed_subset (isClosed_tsupport _) P.su
  obtain ⟨A, hA⟩ := cs.exists_bound_of_continuous P.sm.continuous
  have cj : Continuous (Function.uncurry fun x (g : G K n) => Φ x * φ (g * (q x, 1))) := Q.cj P s
  refine continuous_of_dominated (bound := fun x => A * D * ((ht x ^ r)⁻¹ * ‖w (z * x)‖))
    (fun x => ?_) (fun x => .of_forall fun y => ?_) (I.const_mul _) (.of_forall fun y => ?_)
  · exact ((c2 cj continuous_const (continuous_inv.prodMk continuous_const)).mul
      (hc.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  · have := norm_mul_le_of_WS_zero (w := w) (z := z) (bq 1 x norm_one) y
    simp only [one_mul] at this
    have p := ht_pos y
    exact this.trans (by gcongr; exact hA x)
  · exact (c2 cj continuous_id continuous_const).mul continuous_const
theorem RR_fo_eq_fourierIntegral (Q : SmoothParametrisationData O K0 q) (P : IsBumpSupportedIn K0 Φ) {φ : G K n → ℂ} {B z} (s : Continuous φ) (h : WeightedSeminormBound r 0 B φ) (hc : Continuous w)
    (I : Integrable (fun x => (ht x ^ r)⁻¹ * ‖w (z * x)‖) ν) (y) :
    RR ν (fo Φ q φ y) w z = 𝓕 (fun x => Φ x * RR ν φ w (z * q x)) y := by
  obtain ⟨D, D0, bq⟩ := exists_WS_zero_mul_comp_mul_right Q P h
  rw [funext (fo_eq_integral y), (fubini_RR_integral_comm hc I (Q.cy P s y) ((P.int Q.cp).norm.mul_const _) fun x => bq _ x (norm_fourierKernel _ _)).2]
  simp only [RR_const_mul_comp_mul_right]
  simp only [Real.fourier_eq, Circle.smul_def, smul_eq_mul, ee, mul_assoc]
theorem inv_of {c : W → ℂ} (hc : Continuous c) (cs : HasCompactSupport c) {ξ} (a1 : Integrable fun y => ee (-ξ) y * 𝓕 c y) :
    ∫ y, ee (-ξ) y * 𝓕 c y = c ξ := by
  have := congrFun (Continuous.fourierInv_fourier_eq hc (hc.integrable_of_hasCompactSupport cs) (by
      have ne : ∀ y, ee (-ξ) y ≠ 0 := fun y => norm_ne_zero_iff.1 (by rw [norm_fourierKernel]; exact one_ne_zero)
      refine (a1.bdd_mul (f := fun y => (ee (-ξ) y)⁻¹) (c := 1) ((c2 (f := ee) continuous_fourierKernel continuous_const continuous_id).inv₀
        ne).aestronglyMeasurable (.of_forall fun y => by rw [norm_inv, norm_fourierKernel, inv_one])).congr (.of_forall fun y => ?_)
      exact inv_mul_cancel_left₀ (ne y) _)) ξ
  rw [← this, Real.fourierInv_eq]
  simp [ee, Circle.smul_def, real_inner_comm]
theorem RR_st_eq_mul_RR (H : HtInt) (h : IsSmoothKernelFamily f) (Q : SmoothParametrisationData O K0 q) (P : IsBumpSupportedIn K0 Φ) (U : HasLinearHeightGrowth u) (hc : Continuous w) (hp : IsPolynomiallyBounded w) (z0) {z ξ}
    (e : ∀ y x, w (z * u y * x) = ee (-ξ) y * w (z * x)) : RR ν (st Φ q u (f z0)) w z = Φ ξ * RR ν (f z0) w (z * q ξ) := by
  obtain ⟨r, I⟩ := w_int (ν := ν) H hp
  have I := I z hc
  have s := h.sb z0
  obtain ⟨C0, N0, e0⟩ := h.bd r 0
  obtain ⟨N, C, -, hC⟩ := WS_fo_mul_right_decay Q P U r 0
  obtain ⟨C1, N1, e1⟩ := h.bd r N
  have cc : Continuous (Function.uncurry fun y (g : G K n) => 1 * fo Φ q (f z0) y (g * (u y, 1))) := by
    have := (h.in_cont Q P U).comp (continuous_fst.prodMk ((continuous_const (y := z0)).prodMk continuous_snd))
    exact this
  obtain ⟨a1, a2⟩ := fubini_RR_integral_comm hc I cc (int_dec.const_mul _) (hC _ _ s (e1 z0))
  have G : ∀ y, RR ν (fun g => 1 * fo Φ q (f z0) y (g * (u y, 1))) w z =
      ee (-ξ) y * 𝓕 (fun x => Φ x * RR ν (f z0) w (z * q x)) y := fun y => by
    rw [RR_const_mul_comp_mul_right, one_mul, ← RR_fo_eq_fourierIntegral Q P s.cont (e0 z0) hc I, RR, RR, ← integral_const_mul]
    simp only [e, mul_left_comm]
  simp only [G] at a1 a2
  exact a2.trans (inv_of (continuous_mul_RR Q P s.cont (e0 z0) hc I)
    (HasCompactSupport.mul_right (Q.cp.of_isClosed_subset (isClosed_tsupport _) P.su)) a1)
end ArchimedeanWhittakerTheory.Ker
end
end
