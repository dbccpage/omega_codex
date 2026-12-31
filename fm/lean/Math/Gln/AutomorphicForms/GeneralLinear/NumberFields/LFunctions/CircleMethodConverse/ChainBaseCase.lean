import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.Recursion

noncomputable section
namespace GeneralLinearForms.Arcs.ChainBaseCase
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise
variable {E : Type} [Field E] [NumberField E] {r n : ℕ}

open RecursiveChain

lemma re_int {X : Type} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] {F : X → ℂ} (c : Continuous F) (s : HasCompactSupport F) (h : ∀ x, 0 ≤ (F x).re) :
    0 ≤ (∫ x, F x ∂μ).re ∧ ∀ x, 0 < (F x).re → 0 < (∫ x, F x ∂μ).re := by
  have e : (∫ x, F x ∂μ).re = ∫ x, (F x).re ∂μ := (integral_re (c.integrable_of_hasCompactSupport s)).symm
  rw [e]
  exact ⟨integral_nonneg h, fun x hx => (Complex.continuous_re.comp c).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (s.comp_left (g := Complex.re) rfl) h hx.ne'⟩

lemma nested {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] {V : Set G} (hV : V ∈ 𝓝 1) :
    ∃ T : ℕ → Set G, T 0 = V ∧ (∀ i, T i ∈ 𝓝 1) ∧ Antitone T ∧ ∀ i, ∀ g ∈ T (i + 1), ∀ s ∈ T (i + 1), g * s⁻¹ ∈ T i := by
  choose f hf hf' using fun s : {s : Set G // s ∈ 𝓝 1} => exists_nhds_split_inv s.2
  let T : ℕ → {s : Set G // s ∈ 𝓝 1} := fun i => Nat.rec ⟨V, hV⟩ (fun _ s => ⟨f s, hf s⟩) i
  refine ⟨fun i => (T i).1, rfl, fun i => (T i).2, antitone_nat_of_succ_le fun i g m => ?_, fun i g m s m' => ?_⟩
  · simpa using hf' (T i) g m 1 (mem_of_mem_nhds (hf _))
  · simpa only [div_eq_mul_inv] using hf' (T i) g m s m'

lemma re_psi {z : Adele E} (h : z ∈ integral E) (t : |tr (arch z)| ≤ 1 / 4) : 0 ≤ (psi z : ℂ).re := by
  rw [psi_integral h, Real.fourierChar_apply, Complex.exp_ofReal_mul_I_re]
  have := Real.pi_pos
  obtain ⟨a, b⟩ := abs_le.1 t
  exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith) (by nlinarith)

lemma exists_alpha (n : ℕ) : ∃ α : SchwartzMap (Fin n → mixedEmbedding.mixedSpace E) ℂ, (∀ y, α y ≠ 0 → ‖y‖ ≤ 1) ∧ (∀ y, (‖α y‖ : ℂ) = α y) ∧
    α 0 = 1 ∧ (∀ y, α (-y) = α y) ∧ ∀ y b, α y ≠ 0 → (∀ i, ‖b i‖ ≤ 2) → |tr (b ⬝ᵥ y)| ≤ 1 / 4 := by
  set M : ℝ := 8 * n * ‖tr (F := E)‖ + 1 with hM
  have M1 : 1 ≤ M := by rw [hM]; exact le_add_of_nonneg_left (by positivity)
  have M0 : 0 < M⁻¹ := by positivity
  let f : ContDiffBump (0 : Fin n → mixedEmbedding.mixedSpace E) := ⟨M⁻¹ / 2, M⁻¹, by linarith, by linarith⟩
  have s : ∀ y, ((f y : ℝ) : ℂ) ≠ 0 → ‖y‖ ≤ M⁻¹ := fun y h => by
    have : y ∈ Function.support f := by simpa using h
    rw [f.support_eq, mem_ball_zero_iff] at this
    exact this.le
  refine ⟨HasCompactSupport.toSchwartzMap (f := fun y => ((f y : ℝ) : ℂ)) (f.hasCompactSupport.comp_left (g := Complex.ofReal) rfl)
    (Complex.ofRealCLM.contDiff.comp f.contDiff), fun y h => (s y h).trans (inv_le_one_of_one_le₀ M1), fun y => ?_, ?_, fun y => ?_, fun y b h hb => ?_⟩
  · show ((‖((f y : ℝ) : ℂ)‖ : ℝ) : ℂ) = f y
    rw [Complex.norm_real, Real.norm_of_nonneg f.nonneg]
  · show ((f 0 : ℝ) : ℂ) = 1
    rw [f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le), Complex.ofReal_one]
  · show ((f (-y) : ℝ) : ℂ) = f y
    rw [f.neg]
  · have : ‖b ⬝ᵥ y‖ ≤ n * (2 * M⁻¹) := by
      refine (norm_sum_le_of_le (n := fun _ => 2 * M⁻¹) _ fun i _ => (norm_mul_le _ _).trans
        (mul_le_mul (hb i) ((norm_le_pi_norm y i).trans (s y h)) (norm_nonneg _) zero_le_two)).trans (by simp)
    refine ((tr (F := E)).le_of_opNorm_le_of_le le_rfl this).trans ?_
    have e : M * M⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
    nth_rw 1 [hM] at e
    nlinarith

lemma cut_pos (D : Data E n) (h1 : ∀ y, (‖D.α y‖ : ℂ) = D.α y) (h2 : D.α 0 = 1) (h3 : ∀ y, D.α (-y) = D.α y)
    (h4 : ∀ y b, D.α y ≠ 0 → (∀ i, ‖b i‖ ≤ 2) → |tr (b ⬝ᵥ y)| ≤ 1 / 4) {b : Fin (n + 1) → Adele E} (i : ∀ j, b j ∈ integral E) (l : ∀ j, ‖arch (b j)‖ ≤ 2) :
    ∃ t : ℝ, 0 < t ∧ D.cut b = t := by
  have re : ∀ y, (‖adelicCutoffFunction D y‖ : ℂ) = adelicCutoffFunction D y := fun y => by
    unfold adelicCutoffFunction; split_ifs
    · exact h1 _
    · simp
  refine ⟨(D.cut b).re, ?_, (Complex.conj_eq_iff_re.1 ?_).symm⟩
  · rw [cut_eq]
    refine (re_int ((continuous_cutoff D).mul (continuous_coe_psi.comp (continuous_const.dotProduct continuous_id))) (hasCompactSupport_cutoff₂ D).mul_right fun y => ?_).2 0 ?_
    · show 0 ≤ (adelicCutoffFunction D y * psi (b ⬝ᵥ y)).re
      by_cases z : adelicCutoffFunction D y = 0
      · simp [z]
      obtain ⟨m, z⟩ := ite_ne_right_iff.1 z
      rw [← re, Complex.re_ofReal_mul]
      refine mul_nonneg (norm_nonneg _) (re_psi (Subring.sum_mem _ fun j _ => Subring.mul_mem _ (i j) (m j)) ?_)
      simpa only [dotProduct, map_sum arch, map_mul] using h4 _ _ z l
    · show 0 < (adelicCutoffFunction D 0 * psi (b ⬝ᵥ 0)).re
      have : adelicCutoffFunction D 0 = 1 := by
        refine (ite_eq_left fun _ => zero_mem _).trans (Eq.trans ?_ h2); congr 1; ext1 i; exact map_zero _
      simp [this]
  · rw [cut_eq, ← integral_conj, ← integral_neg_eq_self]
    congr 1 with y
    have : adelicCutoffFunction D (-y) = adelicCutoffFunction D y := by
      simp only [adelicCutoffFunction, Pi.neg_apply, neg_mem_iff, map_neg]
      split_ifs
      · exact h3 _
      · rfl
    rw [this, map_mul, ← re, Complex.conj_ofReal, dotProduct_neg, AddChar.map_neg_eq_inv, ← Circle.coe_inv_eq_conj, inv_inv]

lemma exists_phi {S : Set (GL (Fin r) (mixedEmbedding.mixedSpace E))} (hS : S ∈ 𝓝 1) : ∃ φ : RealMat r r E → ℂ, Bump φ ∧ (∀ u, (‖φ u‖ : ℂ) = φ u) ∧
    φ (realMat (1 : GA r E).1) = 1 ∧ ∀ x ∈ unitsOff r ∅, φ (realMat (x : GA r E).1) ≠ 0 → |detPos x| ≤ 1 / 2 ∧ compArch x ∈ S := by
  have e1 := Grand.Jacquet.eventually_narrow (S := ∅) (P := fun x : GA r E => |detPos x| ≤ 1 / 2 ∧ compArch x ∈ S)
    ((continuous_detPos.abs.continuousAt.eventually_le_const (by simp only [detPos_one]; norm_num)).and
      (continuous_compArch.continuousAt.preimage_mem_nhds (by rwa [map_one]))) fun v _ g k m h => by
      have := log_detNorm (matrixAt v k)
      rw [Grand.Jacquet.detNorm_matrixAt, (mem_max.1 m).2, Real.log_one, eq_comm, neg_eq_zero] at this
      rwa [detPos_mul, this, add_zero, map_mul, compArch_matrixAt, mul_one]
  have e2 := Grand.Jacquet.eventually_entries (n := r) (R := mixedEmbedding.mixedSpace E) (P := fun _ => True) (.of_forall fun _ => trivial)
  obtain ⟨δ, ⟨h1, h2⟩, d⟩ := (((e1.and e2).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  obtain ⟨φ, a, b, c⟩ := Grand.Jacquet.exists_real_bump (realMat (1 : GA r E).1) d
  have ts : tsupport φ ⊆ Metric.closedBall (realMat (1 : GA r E).1) δ := closure_minimal c Metric.isClosed_closedBall
  refine ⟨φ, ⟨φ.smooth', (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure ts, fun x m => ?_⟩, a, b, fun x m h => h1 x m fun i j => ⟨?_, by simp⟩⟩
  · obtain ⟨g, -, e⟩ := h2 (of x.curry) fun i j => by
      have := (dist_le_pi_dist x _ (i, j)).trans (ts m)
      rw [dist_eq_norm] at this
      convert this using 2
      simp only [realMat, ← compArch_apply, map_one]; rfl
    exact ⟨g, e⟩
  · have := (dist_le_pi_dist _ _ (i, j)).trans (c _ h)
    rwa [dist_eq_norm, realMat, realMat, ← map_sub] at this

lemma power_pos (x : GA r E) : ∃ t : ℝ, 0 < t ∧ power (n + 2) x = t :=
  ⟨Real.exp (-(n + 2) * detPos x), Real.exp_pos _, by rw [power]; push_cast; rfl⟩

theorem main (hk : St_ker E) (hc : St_chain E) : St_one E := by
  intro n
  have hV : {g : GL (Fin (n + 1)) (mixedEmbedding.mixedSpace E) | (∀ j, ‖g.1 (.last n) j‖ ≤ 2) ∧ |tr (simple (entries g.1))| ≤ 1 / 4} ∈ 𝓝 1 := by
    refine Filter.Eventually.and (eventually_all.2 fun j => ?_) ?_
    · refine (Units.continuous_val.matrix_elem _ j).norm.continuousAt.eventually_le_const ?_
      show ‖(1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (mixedEmbedding.mixedSpace E)) (.last n) j‖ < 2
      rw [one_apply]
      split_ifs
      · refine lt_of_le_of_lt (norm_le_iff_normAtPlace.2 fun w => (map_one _).le) one_lt_two
      · simp
    · refine ((tr (F := E)).continuous.comp (continuous_simple.comp (continuous_entries.comp Units.continuous_val))).abs.continuousAt.eventually_le_const ?_
      simp only [Function.comp]
      rw [← upper_zero, entries_upper, simple_zero]; simp
  obtain ⟨T, T0, Tn, Ta, Ts⟩ := nested hV
  obtain ⟨φ, bump, φ1, φ2, φ3⟩ := exists_phi (Tn (n + 2))
  obtain ⟨α, ball, h1, h2, h3, h4⟩ := exists_alpha (E := E) (n + 1)
  set D : Data E n := ⟨φ, bump, fun x m h => (φ3 x m h).1, α, ball⟩
  refine ⟨D, fun a ha => ?_⟩
  have h : Chain D a := (hc n D a ha).1
  have key : ∀ i ≤ n + 1, ∀ g ∈ unitsOff (n + 1) ∅, compArch g ∈ T (i + 1) → 0 ≤ (W D a i g).re ∧ (g = 1 → 0 < (W D a i g).re) := by
    intro i
    induction i with
    | zero =>
      intro _ g m t
      rw [W_zero hk, seed]
      have := re_int (μ := volume) (Series.continuous_integrand (a := 1) (kap_cont D) g) (HasCompactSupport.mul_right
        ((kap_compact D hk).comp_isClosedEmbedding (g := fun y => upper y * g)
          ((Homeomorph.mulRight g).isClosedEmbedding.comp isClosedEmbedding_upper))) fun y => ?_
      · refine ⟨this.1, fun e => this.2 0 ?_⟩
        rw [e, upper_zero, simple_zero, mul_one, kap, Set.indicator_of_mem (one_mem _)]
        simp only [D, φ2]; simp
      by_cases z : kap D (upper y * g) = 0
      · simp [z]
      have u : upper y * g ∈ unitsOff (n + 1) ∅ := Set.mem_of_indicator_ne_zero z
      rw [kap, Set.indicator_of_mem u] at z ⊢
      have t' := Ts 0 _ (Ta (by omega) (φ3 _ u z).2) _ t
      rw [map_mul, mul_inv_cancel_right, T0, show compArch (upper y) = _ from map_upper arch y] at t'
      have t2 := t'.2
      rw [entries_upper, ← map_simple] at t2
      rw [Subgroup.mul_mem_cancel_right _ m] at u
      rw [show D.φ = φ from rfl, ← φ1, Complex.re_ofReal_mul, adeleClassCharacter_apply, map_one, one_mul]
      refine mul_nonneg (norm_nonneg _) (re_psi (neg_mem (Subring.sum_mem _ fun p _ => ?_)) (by rwa [map_neg, map_neg, abs_neg]))
      have := (mem_unitsOff_empty.1 u p.1.1 p.1.2).1
      rwa [upper_apply, dif_pos p.2] at this
    | succ i ih =>
      intro hi g m t
      rw [W_succ hk ha h]
      have cut : ∀ g ∈ unitsOff (n + 1) ∅, compArch g ∈ T (i + 1) → ∃ t : ℝ, 0 < t ∧ D.cut (g.1 (.last n)) = t := fun g m t =>
        cut_pos D h1 h2 h3 h4 (fun j => (mem_unitsOff_empty.1 m _ j).1) fun j => (T0 ▸ Ta (Nat.zero_le _) t :).1 j
      have := re_int (μ := .haar) (step_cont hk ha h i g) (step_compact hk ha h i g) fun x => ?_
      · refine ⟨this.1, fun e => this.2 1 ?_⟩
        have t1 : compArch (1 : GA (n + 1) E) ∈ T (i + 1) := by rw [map_one]; exact mem_of_mem_nhds (Tn _)
        obtain ⟨s, s0, hs⟩ := cut 1 (one_mem _) t1
        rw [e, inv_one, mul_one, hs, ker_unit _ _ _ (one_mem _), show D.φ = φ from rfl, φ2, Grand.Jacquet.power_one, mul_one, mul_one, Complex.re_ofReal_mul]
        exact mul_pos s0 ((ih (by omega) 1 (one_mem _) t1).2 rfl)
      by_cases z : ker (a i) D.φ (n + 2) 0 x = 0
      · simp [z]
      by_cases z' : W D a i (g * x⁻¹) = 0
      · simp [z']
      have u : x ∈ unitsOff (n + 1) ∅ := mem_unitsOff.2 fun v _ => by
        rw [ker_zero] at z
        have b : ∀ j l, ‖(comp v x).1 j l‖ ≤ 1 := fun j l => mem_integral.1 ((ite_ne_right_iff.1 z).1 j l) v
        obtain ⟨y, c⟩ := W_support hk ha h i z'
        refine mem_max.2 ⟨b, le_antisymm (int_det b) ?_⟩
        have e : ‖(comp v (upper y * (g * x⁻¹))).1.det‖ * ‖(comp v x).1.det‖ = 1 := by
          rw [← norm_mul, ← det_mul, ← Units.val_mul, ← map_mul, mul_assoc, inv_mul_cancel_right, map_mul, Units.val_mul, det_mul,
            show comp v (upper y) = _ from map_upper (ev v) y, det_coe_upper, one_mul, (mem_max.1 (mem_unitsOff.1 m v (by simp))).2]
        exact e.symm.le.trans (mul_le_of_le_one_left (norm_nonneg _) (int_det (c v)))
      rw [ker_unit _ _ _ u] at z ⊢
      have t' : compArch (g * x⁻¹) ∈ T (i + 1) := by
        rw [map_mul, map_inv]
        exact Ts _ _ t _ (Ta (by omega) (φ3 _ u (left_ne_zero_of_mul z)).2)
      have m' := mul_mem m (inv_mem u)
      obtain ⟨s, s0, hs⟩ := cut _ m' t'
      obtain ⟨p, p0, hp⟩ := power_pos (n := n) x
      rw [hs, hp, show D.φ = φ from rfl, ← φ1, ← Complex.ofReal_mul, Complex.re_mul_ofReal, Complex.re_ofReal_mul]
      exact mul_nonneg (mul_nonneg s0.le (ih (by omega) _ m' t').1) (by positivity)
  have := (key (n + 1) le_rfl 1 (one_mem _) (by rw [map_one]; exact mem_of_mem_nhds (Tn _))).2 rfl
  rw [rows_zero]
  intro e
  rw [e] at this
  simp at this

end GeneralLinearForms.Arcs.ChainBaseCase

theorem GeneralLinearForms.Arcs.s_one {E : Type} [Field E] [NumberField E] (hk : GeneralLinearForms.Arcs.St_ker E) (hc : GeneralLinearForms.Arcs.St_chain E) :
    GeneralLinearForms.Arcs.St_one E := ChainBaseCase.main hk hc
