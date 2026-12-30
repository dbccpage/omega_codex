import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.Statement
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.PureTensors
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.PartialFourierSchwartz
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi finiteAdeleAddChar)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT Lev wt em fin den_cpt den_one)
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι] {v : Pl K}
theorem sch_iff_isSchwartzBruhatWithBounds (Φ : AdelicRowVector K ι → ℂ) : IsAdelicSchwartzBruhat Φ ↔ ∃ L, 0 < L ∧ ∀ m N, ∃ M, IsSchwartzBruhatWithBounds L m N M Φ := by
  constructor
  · rintro ⟨L, L0, a, b, c, d⟩
    refine ⟨L, L0, fun m N => ?_⟩
    choose C hC using fun i => d i N
    refine ⟨∑ i ∈ Finset.range (m + 1), |C i|, a, b, c, fun i hi p q => (hC i p q).trans ?_⟩
    have : C i ≤ ∑ i ∈ Finset.range (m + 1), |C i| :=
      (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega)))
    gcongr
  · rintro ⟨L, L0, h⟩
    obtain ⟨M, a, b, c, -⟩ := h 0 0
    refine ⟨L, L0, a, b, c, fun m N => ?_⟩
    obtain ⟨M, -, -, -, d⟩ := h m N
    exact ⟨M, fun p q => d m le_rfl p q⟩
theorem jn_inf_fin (p : AdelicRowVector K ι) : jn (inf p) (fin p) = p := rfl
theorem exists_nhds_zero_subset_natCast_mul_integral {L : ℕ} (L0 : 0 < L) : ∃ U ∈ 𝓝 (0 : FiniteAdeles₄ K), ∀ y ∈ U, ∃ c ∈ IntegralFiniteAdeles₃ K, y = L * c := by
  have hL : ((L : K)) ≠ 0 := by exact_mod_cast L0.ne'
  refine ⟨{y | algebraMap K (FiniteAdeles₄ K) (L : K)⁻¹ * y ∈ IntegralFiniteAdeles₃ K}, (isOpen_integralFiniteAdeles₄.preimage (continuous_const_mul _)).mem_nhds (by simp [zero_mem]), fun y hy => ⟨_, hy, ?_⟩⟩
  have : (L : FiniteAdeles₄ K) * algebraMap K (FiniteAdeles₄ K) (L : K)⁻¹ = 1 := by
    rw [← map_natCast (algebraMap K (FiniteAdeles₄ K)), ← map_mul, mul_inv_cancel₀ hL, map_one]
  rw [← mul_assoc, this, one_mul]
theorem isSchwartzBruhatWithBounds_cont {L m N M} {Φ : AdelicRowVector K ι → ℂ} (L0 : 0 < L) (h : IsSchwartzBruhatWithBounds L m N M Φ) : Continuous Φ := by
  obtain ⟨-, hi, hs, -⟩ := h
  obtain ⟨U, hU, hc⟩ := exists_nhds_zero_subset_natCast_mul_integral (K := K) L0
  refine continuous_iff_continuousAt.2 fun p => ?_
  have c1 : ContinuousAt (fun q : AdelicRowVector K ι => Φ (jn (inf q) (fin p))) p := by
    have : Continuous fun q : AdelicRowVector K ι => Φ (jn (inf q) (fin p)) := (hs (fin p)).continuous.comp RankinSelbergTheory.inf_cont
    exact this.continuousAt
  refine c1.congr ?_
  have : ∀ᶠ q : AdelicRowVector K ι in 𝓝 p, ∀ i, (q i).2 - (p i).2 ∈ U := eventually_all.2 fun i => by
    have cc : Continuous fun q : AdelicRowVector K ι => (q i).2 - (p i).2 := by fun_prop
    exact cc.continuousAt.eventually_mem (by simpa using hU)
  filter_upwards [this] with q hq
  choose c hc1 hc2 using fun i => hc _ (hq i)
  have := hi (inf q) (fin p) c hc1
  rw [← this]
  congr 1
  funext i
  refine Prod.ext rfl ?_
  show (p i).2 + L * c i = (q i).2
  rw [← hc2]; ring
theorem isSchwartzBruhatWithBounds_bd {L m N M} {Φ : AdelicRowVector K ι → ℂ} (h : IsSchwartzBruhatWithBounds L m N M Φ) (p) : ‖Φ p‖ ≤ M * wt L N p := by
  obtain ⟨hl, -, -, hb⟩ := h
  unfold wt
  split_ifs with e
  · have := hb 0 (Nat.zero_le _) (inf p) (fin p)
    rw [norm_iteratedFDeriv_zero] at this
    exact this
  · rw [not_not.1 (_root_.mt (hl p) e)]; simp
theorem isAdelicSchwartzBruhat_add₂ {Φ Φ' : AdelicRowVector K ι → ℂ} (h : IsAdelicSchwartzBruhat Φ) (h' : IsAdelicSchwartzBruhat Φ') : IsAdelicSchwartzBruhat (Φ + Φ') := by
  obtain ⟨L, L0, a, b, c, d⟩ := h
  obtain ⟨L', L0', a', b', c', d'⟩ := h'
  refine ⟨L * L', by positivity, fun p e => ?_, fun x y u hu => ?_, fun y => (c y).add (c' y), fun m N => ?_⟩
  · by_cases q : Φ p = 0
    · have : Φ' p ≠ 0 := fun z => e (by simp [q, z])
      rw [mul_comm]; exact (a' p this).mul L
    · exact (a p q).mul L'
  · show Φ _ + Φ' _ = Φ _ + Φ' _
    have e1 := b x y (fun i => L' * u i) fun i => mul_mem (natCast_mem _ _) (hu i)
    have e2 := b' x y (fun i => L * u i) fun i => mul_mem (natCast_mem _ _) (hu i)
    have f1 : (fun i => y i + ((L * L' : ℕ) : FiniteAdeles₄ K) * u i) = fun i => y i + L * (L' * u i) := funext fun i => by push_cast; ring
    have f2 : (fun i => y i + ((L * L' : ℕ) : FiniteAdeles₄ K) * u i) = fun i => y i + L' * (L * u i) := funext fun i => by push_cast; ring
    rw [(congrArg (fun t => Φ (jn x t)) f1).trans e1, (congrArg (fun t => Φ' (jn x t)) f2).trans e2]
  · obtain ⟨C, hC⟩ := d m N
    obtain ⟨C', hC'⟩ := d' m N
    refine ⟨C + C', fun x y => ?_⟩
    have : (fun x => (Φ + Φ') (jn x y)) = (fun x => Φ (jn x y)) + fun x => Φ' (jn x y) := rfl
    rw [this, iteratedFDeriv_add_apply ((c y).contDiffAt.of_le (by exact_mod_cast le_top)) ((c' y).contDiffAt.of_le (by exact_mod_cast le_top)), add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hC x y) (hC' x y))
theorem itc {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℂ) {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (m : ℕ) (a : E) :
    ‖iteratedFDeriv ℝ m (fun a => c * f a) a‖ = ‖c‖ * ‖iteratedFDeriv ℝ m f a‖ := by
  have : (fun a => c * f a) = c • f := rfl
  rw [this, iteratedFDeriv_const_smul_apply (hf.contDiffAt.of_le (by exact_mod_cast le_top)), norm_smul]
theorem isAdelicSchwartzBruhat_smul₂ (c : ℂ) {Φ : AdelicRowVector K ι → ℂ} (h : IsAdelicSchwartzBruhat Φ) : IsAdelicSchwartzBruhat (c • Φ) := by
  obtain ⟨L, L0, a, b, d, e⟩ := h
  refine ⟨L, L0, fun p q => a p fun z => q (by simp [z]), fun x y u hu => ?_, fun y => contDiff_const.mul (d y), fun m N => ?_⟩
  · show c * Φ _ = c * Φ _
    rw [b x y u hu]
  · obtain ⟨C, hC⟩ := e m N
    refine ⟨‖c‖ * C, fun x y => ?_⟩
    have := itc c (d y) m x
    refine (this.le).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC x y) (norm_nonneg _)
def eS (S : Finset (Pl K)) : FiniteAdeles₄ K := FiniteAdeles₄.mk' (fun w => if w ∈ S then 0 else 1) (.of_forall fun w => by split_ifs <;> simp)
theorem eval_complementIdempotent (S : Finset (Pl K)) (w) : ev w (eS S) = if w ∈ S then 0 else 1 := rfl
theorem complementIdempotent_mem_integral (S : Finset (Pl K)) : eS S ∈ IntegralFiniteAdeles₃ K := mem_integralFiniteAdeles.2 fun w => by rw [eval_complementIdempotent]; split_ifs <;> simp
def killComponentsAtPlaces (S : Finset (Pl K)) (p : AdelicRowVector K ι) : AdelicRowVector K ι := fun i => ((p i).1, eS S * (p i).2)
theorem cv_zS_of_not_mem {S : Finset (Pl K)} (h : v ∉ S) (p : AdelicRowVector K ι) : cv v (killComponentsAtPlaces S p) = cv v p := funext fun i => by
  show ev v (eS S * _) = _
  rw [map_mul, eval_complementIdempotent, if_neg h, one_mul]; rfl
theorem cv_zS_of_mem {S : Finset (Pl K)} (h : v ∈ S) (p : AdelicRowVector K ι) : cv v (killComponentsAtPlaces S p) = 0 := funext fun i => by
  show ev v (eS S * _) = _
  rw [map_mul, eval_complementIdempotent, if_pos h, zero_mul]; rfl
theorem complementIdempotent_mul_singleton (S : Finset (Pl K)) (h : v ∉ S) : eS S * eS {v} = eS (insert v S) := ext_ev fun w => by
  rw [map_mul, eval_complementIdempotent, eval_complementIdempotent, eval_complementIdempotent]
  by_cases a : w = v
  · subst a; simp [h]
  · by_cases b : w ∈ S <;> simp [a, b]
theorem eS_empty_eq_one : eS (∅ : Finset (Pl K)) = 1 := ext_ev fun w => by rw [eval_complementIdempotent]; simp
theorem integralIndicator_zero (v : Pl K) : unitBallIndicator v (0 : ι → Fv K v) = 1 := by simp [unitBallIndicator]
theorem away_eq {S : Finset (Pl K)} {Φ : AdelicRowVector K ι → ℂ} (h : Away S Φ) (p) : Φ p = tn S unitBallIndicator Φ (killComponentsAtPlaces S p) := by
  unfold tn
  rw [Finset.prod_eq_one (fun w hw => by rw [cv_zS_of_mem hw, integralIndicator_zero]), one_mul]
  exact h.1 _ _ rfl fun w hw => (cv_zS_of_not_mem hw p).symm
theorem nat_small (v : Pl K) {ε : ℝ} (h : 0 < ε) : ∃ M : ℕ, 0 < M ∧ ‖(M : Fv K v)‖ < ε := by
  have : {a : FiniteAdeles₄ K | ‖ev v a‖ < ε} ∈ 𝓝 (0 : FiniteAdeles₄ K) :=
    (isOpen_lt (ev_cont v).norm continuous_const).mem_nhds (by simpa using h)
  obtain ⟨M, M0, hM⟩ := RankinSelbergTheory.D.small this
  refine ⟨M, M0, ?_⟩
  simpa using hM 1 (one_mem _)
theorem norm_nat (v : Pl K) (n : ℕ) : ‖(n : Fv K v)‖ ≤ 1 := by
  have := mem_integralFiniteAdeles.1 (natCast_mem (IntegralFiniteAdeles₃ K) n) v
  simpa using this
theorem exists_period_and_support_bound_of_locallyConstant {g : (ι → Fv K v) → ℂ} (hg : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g) : ∃ M : ℕ, 0 < M ∧ (∀ x u : ι → Fv K v, ‖u‖ ≤ 1 → g (x + (M : Fv K v) • u) = g x) ∧
    ∀ x, g x ≠ 0 → ‖(M : Fv K v) • x‖ ≤ 1 := by
  obtain ⟨R, R0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ x, g x ≠ 0 → ‖x‖ ≤ R := by
    obtain ⟨R, hR⟩ := hg.2.isCompact.isBounded.exists_norm_le
    exact ⟨max R 0, le_max_right _ _, fun x h => (hR x (subset_tsupport _ h)).trans (le_max_left _ _)⟩
  have c : IsCompact (Metric.closedBall (0 : ι → Fv K v) (R + 1)) := isCompact_closedBall _ _
  have e : ∀ᶠ u in 𝓝 (0 : ι → Fv K v), ∀ x ∈ Metric.closedBall (0 : ι → Fv K v) (R + 1), g (x + u) = g x :=
    c.eventually_forall_of_forall_eventually fun x _ => by
      have a := (hg.1.comp_continuous (f := fun p : (ι → Fv K v) × (ι → Fv K v) => p.2 + p.1) (by fun_prop)).eventually_eq (0, x)
      have a' := (hg.1.comp_continuous (f := fun p : (ι → Fv K v) × (ι → Fv K v) => p.2) (by fun_prop)).eventually_eq (0, x)
      filter_upwards [a, a'] with p h1 h2
      exact h1.trans ((congrArg g (add_zero x)).trans h2.symm)
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 e
  obtain ⟨M₁, a1, b1⟩ := nat_small v (lt_min δ0 one_pos)
  obtain ⟨M₂, a2, b2⟩ := nat_small v (ε := (R + 1)⁻¹) (by positivity)
  refine ⟨M₁ * M₂, by positivity, fun x u hu => ?_, fun x hx => ?_⟩
  · have n : ‖((M₁ * M₂ : ℕ) : Fv K v) • u‖ < min δ 1 := by
      rw [norm_smul, Nat.cast_mul, norm_mul]
      calc _ ≤ ‖(M₁ : Fv K v)‖ * 1 * 1 := by gcongr; exact norm_nat v _
        _ < _ := by simpa using b1
    have n1 := n.trans_le (min_le_left _ _)
    have n2 := n.trans_le (min_le_right _ _)
    set w := ((M₁ * M₂ : ℕ) : Fv K v) • u
    by_cases h : ‖x‖ ≤ R + 1
    · exact hδ (by simpa using n1) x (by simpa using h)
    · have l : R < ‖x + w‖ := by
        have := norm_sub_le (x + w) w
        rw [add_sub_cancel_right] at this
        push Not at h
        linarith
      by_contra z
      have : g x = 0 := by_contra fun q => h ((hR x q).trans (by linarith))
      have t : g (x + w) = 0 := by_contra fun q => absurd (hR _ q) (not_le.2 l)
      exact z (t.trans this.symm)
  · have := hR x hx
    rw [norm_smul, Nat.cast_mul, norm_mul]
    calc _ ≤ 1 * ‖(M₂ : Fv K v)‖ * (R + 1) := by gcongr; exact norm_nat v _; linarith
      _ ≤ 1 * (R + 1)⁻¹ * (R + 1) := by gcongr
      _ = 1 := by field_simp
theorem isAdelicSchwartzBruhat_local_mul (g : (ι → Fv K v) → ℂ) (hg : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g) {F : AdelicRowVector K ι → ℂ} (hF : IsAdelicSchwartzBruhat F) :
    IsAdelicSchwartzBruhat fun p => g (cv v p) * F (killComponentsAtPlaces {v} p) := by
  obtain ⟨L, L0, a, b, c, d⟩ := hF
  obtain ⟨M, M0, h1, h2⟩ := exists_period_and_support_bound_of_locallyConstant hg
  obtain ⟨β, hβ⟩ : ∃ β, ∀ x, ‖g x‖ ≤ β := hg.2.exists_bound_of_continuous hg.1.continuous
  refine ⟨L * M, by positivity, fun p e => ?_, fun x y u hu => ?_, fun y => ?_, fun m N => ?_⟩
  · have e1 : g (cv v p) ≠ 0 := left_ne_zero_of_mul e
    have e2 := a _ (right_ne_zero_of_mul e)
    refine fun i => mem_integralFiniteAdeles.2 fun w => ?_
    by_cases hw : w = v
    · subst hw
      have := (norm_le_pi_norm _ i).trans (h2 _ e1)
      have n := norm_nat w L
      simp only [Nat.cast_mul, map_mul, map_natCast, norm_mul]
      calc _ = ‖(L : Fv K w)‖ * ‖((M : Fv K w) • cv w p) i‖ := by simp [cv, mul_assoc]
        _ ≤ 1 * 1 := by gcongr
        _ = 1 := one_mul 1
    · have := mem_integralFiniteAdeles.1 (e2 i) w
      have n := norm_nat w M
      have e3 : ev w ((L : FiniteAdeles₄ K) * (killComponentsAtPlaces {v} p i).2) = ev w ((L : FiniteAdeles₄ K) * (p i).2) := by
        show ev w (_ * (eS {v} * _)) = _
        rw [map_mul, map_mul, map_mul, eval_complementIdempotent, if_neg (by simpa using hw), one_mul]
      rw [e3] at this
      rw [Nat.cast_mul, mul_right_comm, map_mul, norm_mul]
      have n' : ‖ev w (M : FiniteAdeles₄ K)‖ ≤ 1 := by simpa using n
      exact mul_le_one₀ this (norm_nonneg _) n'
  · show g (cv v _) * F _ = g (cv v _) * F _
    have e1 : cv v (jn x fun i => y i + ((L * M : ℕ) : FiniteAdeles₄ K) * u i) = cv v (jn x y) + (M : Fv K v) • fun i => ev v ((L : FiniteAdeles₄ K) * u i) := funext fun i => by
      show ev v (y i + _) = ev v (y i) + (M : Fv K v) * ev v _
      simp only [map_add, map_mul, map_natCast, Nat.cast_mul]
      ring
    have e2 : killComponentsAtPlaces {v} (jn x fun i => y i + ((L * M : ℕ) : FiniteAdeles₄ K) * u i) = jn x fun i => eS {v} * y i + L * (M * (eS {v} * u i)) := funext fun i => by
      refine Prod.ext rfl ?_
      show eS {v} * (y i + ((L * M : ℕ) : FiniteAdeles₄ K) * u i) = eS {v} * y i + L * (M * (eS {v} * u i))
      push_cast; ring
    rw [e1, e2, h1 _ _ ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => mem_integralFiniteAdeles.1 (mul_mem (natCast_mem _ _) (hu i)) v),
      b x _ _ fun i => mul_mem (natCast_mem _ _) (mul_mem (complementIdempotent_mem_integral _) (hu i))]
    rfl
  · show ContDiff ℝ ∞ fun a => g (cv v (jn 0 y)) * F (jn a fun i => eS {v} * y i)
    exact contDiff_const.mul (c _)
  · obtain ⟨C, hC⟩ := d m N
    refine ⟨|β| * C, fun x y => ?_⟩
    have := itc (g (cv v (jn x y))) (c fun i => eS {v} * y i) m x
    refine this.le.trans ?_
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_right ((hβ _).trans (le_abs_self _)) (norm_nonneg _)).trans ?_
    exact mul_le_mul_of_nonneg_left (hC x _) (abs_nonneg _)
theorem isAdelicSchwartzBruhat_prod_local_mul (S : Finset (Pl K)) (g : ∀ v : Pl K, (ι → Fv K v) → ℂ) (hg : ∀ v ∈ S, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (g v)) {F : AdelicRowVector K ι → ℂ} (hF : IsAdelicSchwartzBruhat F) :
    IsAdelicSchwartzBruhat fun p => (∏ v ∈ S, g v (cv v p)) * F (killComponentsAtPlaces S p) := by
  induction S using Finset.induction_on with
  | empty =>
    convert hF using 2 with p
    simp only [Finset.prod_empty, one_mul]
    congr 1
    funext i
    simp [killComponentsAtPlaces, eS_empty_eq_one]
  | insert v S hv ih =>
    have := isAdelicSchwartzBruhat_local_mul (g v) (hg v (Finset.mem_insert_self _ _)) (ih fun w hw => hg w (Finset.mem_insert_of_mem hw))
    convert this using 2 with p
    rw [Finset.prod_insert hv, mul_assoc]
    congr 2
    · exact Finset.prod_congr rfl fun w hw => by rw [cv_zS_of_not_mem (by simpa using fun e : w = v => hv (e ▸ hw))]
    · congr 1
      funext i
      refine Prod.ext rfl ?_
      show eS (insert v S) * _ = eS S * (eS {v} * _)
      rw [← mul_assoc, complementIdempotent_mul_singleton S hv]
theorem isAdelicSchwartzBruhat_tensor_of_away {S : Finset (Pl K)} {g : ∀ v : Pl K, (ι → Fv K v) → ℂ} {Φ : AdelicRowVector K ι → ℂ} (hg : ∀ v ∈ S, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (g v)) (h : Away S Φ) :
    IsAdelicSchwartzBruhat (tn S g Φ) := by
  convert isAdelicSchwartzBruhat_prod_local_mul S g hg h.2 using 2 with p
  rw [tn, ← away_eq h]
end CyclicBaseChange.E.PartialFourierSchwartz
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.PartialFourierSchwartz
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi finiteAdeleAddChar)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT Lev wt em fin den_cpt den_one)
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι] {v : Pl K}
theorem mv_fst (B : Matrix ι ι (AdeleRingProduct K)) (q : AdelicRowVector K ι) (i) : ((B *ᵥ q) i).1 = ∑ k, (B i k).1 * (q k).1 := by
  simp [mulVec, dotProduct, Prod.fst_sum]
theorem mv_snd (B : Matrix ι ι (AdeleRingProduct K)) (q : AdelicRowVector K ι) (i) : ((B *ᵥ q) i).2 = ∑ k, (B i k).2 * (q k).2 := by
  simp [mulVec, dotProduct, Prod.snd_sum]
def tM (A : Matrix ι ι (AdeleRingProduct K)) : ArchimedeanRowVector K ι →ₗ[ℝ] ArchimedeanRowVector K ι where
  toFun a i := ∑ k, (A i k).1 * a k
  map_add' a b := funext fun i => by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r a := funext fun i => by simp [Finset.smul_sum]
def tC (A : Matrix ι ι (AdeleRingProduct K)) : ArchimedeanRowVector K ι →L[ℝ] ArchimedeanRowVector K ι := LinearMap.toContinuousLinearMap (tM A)
theorem tC_inf_eq_inf_mulVec (A : Matrix ι ι (AdeleRingProduct K)) (q : AdelicRowVector K ι) : tC A (inf q) = inf (A *ᵥ q) := funext fun i => (mv_fst A q i).symm
theorem archimedeanMatrixMap_left_inv {A B : Matrix ι ι (AdeleRingProduct K)} (h : B * A = 1) (a : ArchimedeanRowVector K ι) : tC B (tC A a) = a := by
  have e : a = inf (jn a 0 : AdelicRowVector K ι) := rfl
  rw [e, tC_inf_eq_inf_mulVec, tC_inf_eq_inf_mulVec, mulVec_mulVec, h, one_mulVec]
theorem lev_mat {D L : ℕ} {B : Matrix ι ι (AdeleRingProduct K)} (hD : ∀ i k, (D : FiniteAdeles₄ K) * (B i k).2 ∈ IntegralFiniteAdeles₃ K) {q : AdelicRowVector K ι} (h : Lev L q) :
    Lev (L * D) (B *ᵥ q) := fun i => by
  rw [mv_snd, Finset.mul_sum]
  refine sum_mem fun k _ => ?_
  have : ((L * D : ℕ) : FiniteAdeles₄ K) * ((B i k).2 * (q k).2) = ((D : FiniteAdeles₄ K) * (B i k).2) * (L * (q k).2) := by push_cast; ring
  rw [this]
  exact mul_mem (hD i k) (h k)
theorem sch_comp_mulVec {A B : Matrix ι ι (AdeleRingProduct K)} (h1 : A * B = 1) (h2 : B * A = 1) {Φ : AdelicRowVector K ι → ℂ} (hΦ : IsAdelicSchwartzBruhat Φ) :
    IsAdelicSchwartzBruhat fun p => Φ (A *ᵥ p) := by
  obtain ⟨L, L0, a, b, c, d⟩ := hΦ
  obtain ⟨D, D0, hD⟩ := den_cpt (C := range (fun x : ι × ι => (A x.1 x.2).2) ∪ range (fun x : ι × ι => (B x.1 x.2).2))
    ((finite_range _).union (finite_range _)).isCompact
  have hA : ∀ i k, (D : FiniteAdeles₄ K) * (A i k).2 ∈ IntegralFiniteAdeles₃ K := fun i k => hD _ (Or.inl ⟨(i, k), rfl⟩)
  have hB : ∀ i k, (D : FiniteAdeles₄ K) * (B i k).2 ∈ IntegralFiniteAdeles₃ K := fun i k => hD _ (Or.inr ⟨(i, k), rfl⟩)
  have ej : ∀ (x : ArchimedeanRowVector K ι) y, A *ᵥ (jn x y : AdelicRowVector K ι) = jn (tC A x) (fin (A *ᵥ (jn 0 y : AdelicRowVector K ι))) := fun x y => funext fun i =>
    Prod.ext (mv_fst A _ i) ((mv_snd A (jn x y : AdelicRowVector K ι) i).trans (mv_snd A (jn 0 y : AdelicRowVector K ι) i).symm)
  refine ⟨L * D, by positivity, fun p e => ?_, fun x y u hu => ?_, fun y => ?_, fun m N => ?_⟩
  · have := lev_mat hB (a _ e)
    rwa [mulVec_mulVec, h2, one_mulVec] at this
  · have e : A *ᵥ (jn x fun i => y i + ((L * D : ℕ) : FiniteAdeles₄ K) * u i : AdelicRowVector K ι) =
        jn (tC A x) fun i => fin (A *ᵥ (jn 0 y : AdelicRowVector K ι)) i + L * ∑ k, ((D : FiniteAdeles₄ K) * (A i k).2) * u k := funext fun i => by
      refine Prod.ext (mv_fst A _ i) ?_
      rw [mv_snd]
      show _ = (fin (A *ᵥ (jn 0 y : AdelicRowVector K ι)) i + L * ∑ k, ((D : FiniteAdeles₄ K) * (A i k).2) * u k)
      rw [fin, mv_snd, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      show (A i k).2 * (y k + _) = (A i k).2 * y k + _
      push_cast; ring
    show Φ (A *ᵥ _) = Φ (A *ᵥ _)
    rw [e, b _ _ _ fun i => sum_mem fun k _ => mul_mem (hA i k) (hu k), ej x y]
  · have : (fun x => Φ (A *ᵥ (jn x y : AdelicRowVector K ι))) = (fun x => Φ (jn x (fin (A *ᵥ (jn 0 y : AdelicRowVector K ι))))) ∘ tC A :=
      funext fun x => congrArg Φ (ej x y)
    show ContDiff ℝ ∞ (fun x => Φ (A *ᵥ (jn x y : AdelicRowVector K ι)))
    rw [this]
    exact (c _).comp (tC A).contDiff
  · obtain ⟨C, hC⟩ := d m N
    have C0 : 0 ≤ C := by
      have := (norm_nonneg _).trans (hC 0 0)
      exact nonneg_of_mul_nonneg_left this (by positivity)
    refine ⟨C * ‖tC A‖ ^ m * (1 + ‖tC B‖) ^ N, fun x y => ?_⟩
    set b' := fin (A *ᵥ (jn 0 y : AdelicRowVector K ι))
    have e0 : (fun x => Φ (A *ᵥ (jn x y : AdelicRowVector K ι))) = (fun x => Φ (jn x b')) ∘ tC A :=
      funext fun x => congrArg Φ (ej x y)
    show ‖iteratedFDeriv ℝ m (fun x => Φ (A *ᵥ (jn x y : AdelicRowVector K ι))) x‖ ≤ _
    rw [e0, (tC A).iteratedFDeriv_comp_right (c b') x (by exact_mod_cast le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have n1 : 1 + ‖x‖ ≤ (1 + ‖tC B‖) * (1 + ‖tC A x‖) := by
      have : ‖x‖ ≤ ‖tC B‖ * ‖tC A x‖ := by
        conv_lhs => rw [← archimedeanMatrixMap_left_inv h2 x]
        exact (tC B).le_opNorm _
      nlinarith [norm_nonneg (tC B), norm_nonneg (tC A x)]
    have n2 : (1 + ‖tC A x‖) ^ (-(N : ℝ)) ≤ (1 + ‖tC B‖) ^ N * (1 + ‖x‖) ^ (-(N : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), Real.rpow_natCast, Real.rpow_natCast, ← div_eq_mul_inv,
        le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), ← mul_pow, mul_comm (1 + ‖tC A x‖)]
      exact pow_le_pow_left₀ (by positivity) n1 N
    calc _ ≤ C * (1 + ‖tC A x‖) ^ (-(N : ℝ)) * ‖tC A‖ ^ m := by gcongr; exact hC _ _
      _ ≤ C * ((1 + ‖tC B‖) ^ N * (1 + ‖x‖) ^ (-(N : ℝ))) * ‖tC A‖ ^ m := by gcongr
      _ = _ := by ring
section alg
variable {A : Type} [CommRing A] {j : ℕ}
theorem act_one (p : X A j) : act 1 p = p := by
  funext i; rcases i with ⟨a, b⟩ | a | a <;> simp [act, mk, mt, rw, cl]
theorem act_act (x y : GL (Fin j) A) (p : X A j) : act y (act x p) = act (x * y) p := by
  have e1 : ∀ g v w, mt (mk g v w : X A j) = g := fun _ _ _ => rfl
  have e2 : ∀ g v w, rw (mk g v w : X A j) = v := fun _ _ _ => rfl
  have e3 : ∀ g v w, cl (mk g v w : X A j) = w := fun _ _ _ => rfl
  simp only [act, e1, e2, e3, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc, vecMul_vecMul, mulVec_mulVec]
def actLinearMap₂ (x : GL (Fin j) A) : X A j →ₗ[A] X A j where
  toFun := act x
  map_add' p q := by
    funext i
    rcases i with ⟨a, b⟩ | a | a
    · have : mt (p + q) = mt p + mt q := rfl
      simp [act, mk, this, Matrix.mul_add, Matrix.add_mul]
    · have : rw (p + q) = rw p + rw q := rfl
      simp [act, mk, this, add_vecMul]
    · have : cl (p + q) = cl p + cl q := rfl
      simp [act, mk, this, mulVec_add]
  map_smul' c p := by
    funext i
    rcases i with ⟨a, b⟩ | a | a
    · have : mt (c • p) = c • mt p := rfl
      simp [act, mk, this]
    · have : rw (c • p) = c • rw p := rfl
      simp [act, mk, this, smul_vecMul]
    · have : cl (c • p) = c • cl p := rfl
      simp [act, mk, this, mulVec_smul]
end alg
theorem isAdelicSchwartzBruhat_comp_act {j : ℕ} (x : G K j) {Φ : X (AdeleRingProduct K) j → ℂ} (hΦ : IsAdelicSchwartzBruhat Φ) : IsAdelicSchwartzBruhat fun p => Φ (act (jG x) p) := by
  have e : ∀ p, act (jG x) p = LinearMap.toMatrix' (actLinearMap₂ (jG x)) *ᵥ p := fun p => (LinearMap.toMatrix'_mulVec (actLinearMap₂ (jG x)) p).symm
  have i1 : (actLinearMap₂ (jG x)) ∘ₗ (actLinearMap₂ (jG x)⁻¹) = LinearMap.id := LinearMap.ext fun p => by
    show act _ (act _ p) = p
    rw [act_act, inv_mul_cancel, act_one]
  have i2 : (actLinearMap₂ (jG x)⁻¹) ∘ₗ (actLinearMap₂ (jG x)) = LinearMap.id := LinearMap.ext fun p => by
    show act _ (act _ p) = p
    rw [act_act, mul_inv_cancel, act_one]
  simp_rw [e]
  exact sch_comp_mulVec (B := LinearMap.toMatrix' (actLinearMap₂ (jG x)⁻¹)) (by rw [← LinearMap.toMatrix'_comp, i1, LinearMap.toMatrix'_id])
    (by rw [← LinearMap.toMatrix'_comp, i2, LinearMap.toMatrix'_id]) hΦ
end CyclicBaseChange.E.PartialFourierSchwartz
end
end
