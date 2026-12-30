import Gln.GaussianModel.AllRanks.Zeros.TwoBounds
import Gln.GaussianModel.AllRanks.Zeros.NearbyLabels
import Gln.GaussianModel.AllRanks.Chart.Atlas

noncomputable section
namespace Grand.Zero
open Matrix MeasureTheory Filter Topology 𝔸 Zeta Limit Tube Series
open scoped SchwartzMap FourierTransform
variable {n k r M : ℕ} {ι κ B B' : Type} [NormedAddCommGroup B] [NormedAddCommGroup B'] {H b : ι → ℝ} {x : ι → Coord n} {Δ : ℝ}

variable [NormedSpace ℂ B] [NormedSpace ℂ B']

structure Decays (H : ι → ℝ) (x : ι → Coord n) (F : ι → 𝓢(Euc (Fin n × Fin k), B)) : Prop where
  near : Rapid (H ·.1) (fun p : ι × Euc (Fin n × Fin k) => (x p.1).q'.trace + len (x p.1).Q p.2) fun p => F p.1 p.2
  far : Rapid (H ·.1) (fun p : ι × Euc (Fin n × Fin k) => (x p.1).q'.trace + len (x p.1).Q⁻¹ p.2) fun p => 𝓕 (F p.1) p.2

structure Uniform (M : ℕ) (H : ι → ℝ) (x : ι → Coord n) (φ : ι → Test (Fin n × Fin k) B) : Prop where
  ne_zero : M ≠ 0
  level (i) : (φ i).level ∣ M
  decays : Decays (H ·.1) (x ·.1) fun p : ι × (Fin n × Fin k → 𝔸f) => (φ p.1).slice p.2

variable {F : ι → 𝓢(Euc (Fin n × Fin k), B)} {φ : ι → Test (Fin n × Fin k) B}

theorem Decays.comp (h : Decays H x F) (e : κ → ι) : Decays (fun j => H (e j)) (fun j => x (e j)) fun j => F (e j) :=
  ⟨h.1.comp (Prod.map e id), h.2.comp (Prod.map e id)⟩

theorem Uniform.comp (h : Uniform M H x φ) (e : κ → ι) : Uniform M (fun j => H (e j)) (fun j => x (e j)) fun j => φ (e j) := ⟨h.1, fun _ => h.2 _, h.3.comp (Prod.map e id)⟩

theorem Decays.of_exists [Finite κ] {G : κ → ι → 𝓢(Euc (Fin n × Fin k), B)} (h : ∀ a, Decays H x (G a)) (e : ∀ i, F i = 0 ∨ ∃ a, F i = G a i) : Decays H x F := by
  have := Fintype.ofFinite κ
  refine ⟨(Rapid.sum (s := .univ) fun a _ => (h a).1.norm).of_le fun p => ?_, (Rapid.sum (s := .univ) fun a _ => (h a).2.norm).of_le fun p => ?_⟩ <;>
    obtain e | ⟨a, e⟩ := e p.1 <;> rw [e]
  · simp only [_root_.zero_apply, norm_zero]; positivity
  · exact Finset.single_le_sum (f := (‖G · p.1 p.2‖)) (fun _ _ => norm_nonneg _) (Finset.mem_univ a)
  · simp only [FourierTransform.fourier_zero, _root_.zero_apply, norm_zero]; positivity
  · exact Finset.single_le_sum (f := fun a => ‖𝓕 (G a p.1) p.2‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a)

theorem Decays.of_subtype (p : ι → Prop) (h : Decays (fun i : {i // p i} => H i) (x ·) (F ·)) (z : ∀ i, ¬p i → F i = 0) : Decays H x F :=
  ⟨.by_cases (p ·.1) (h.1.comp fun a : {a : ι × Euc _ // p a.1} => (⟨_, a.2⟩, a.1.2)) (Rapid.zero.congr fun a => by simp [z _ a.2]),
    .by_cases (p ·.1) (h.2.comp fun a : {a : ι × Euc _ // p a.1} => (⟨_, a.2⟩, a.1.2)) (Rapid.zero.congr fun a => by simp [z _ a.2])⟩

theorem Decays.map [CompleteSpace B] [CompleteSpace B'] (h : Decays H x F) {L : ι → B →L[ℂ] B'} (b : Bounded H L) : Decays H x fun i => (F i).postcompCLM (L i) :=
  ⟨h.1.of_le_mul (b.comp _) fun p => ((L p.1).le_opNorm _).trans (mul_comm ..).le,
    h.2.of_le_mul (b.comp _) fun p => (congrArg norm (fourier_map (L p.1) (F p.1) p.2)).trans_le (((L p.1).le_opNorm _).trans (mul_comm ..).le)⟩

theorem mat_support {φ : Test (Fin n × Fin k) B} (m : M ≠ 0) (l : φ.level ∣ M) (X) (z : φ.mat X ≠ 0) (a c) : (X a c).2 ∈ multiples (M : ℚ)⁻¹ :=
  mem_lattice.1 ((Test.hasLevel_iff.2 ⟨m, l⟩).support z) (a, c)

theorem Uniform.rapid (d : Uniform M H x φ) :
    Rapid (H ·.1) (fun p : ι × Matrix (Fin n) (Fin k) 𝔸 => (x p.1).q'.trace + len (x p.1).Q fun a => (p.2 a.1 a.2).1) fun p => (φ p.1).mat p.2 :=
  d.3.near.comp fun p : ι × Matrix (Fin n) (Fin k) 𝔸 => ((p.1, finite fun a => p.2 a.1 a.2), real fun a => p.2 a.1 a.2)

theorem Uniform.sparse [HasField n] (p : Uniform M H x φ) (h : HasHeights H x) {A} (a : Acts A (x · |>.Q)) (r : ∀ i, Regular (Test.slide (ratGL (A i)) 1 (φ i)).mat)
    (l : ∀ i, (x i).density ≤ Δ) : Sparse fun i => (Test.slide (ratGL (A i)) 1 (φ i)).mat :=
  have := HasField.neZero n
  (h.sparse l).sparse a p.1 (F := (φ · |>.mat)) (fun _ _ => by simp) r (fun i => mat_support p.1 (p.2 i)) p.rapid

theorem norm_transform_le_of_slice {J : Type} [Fintype J] [DecidableEq J] [NeZero M] {φ : Test J B} (l : φ.level ∣ M) {ξ} {C : ℝ}
    (h : ∀ y, ‖𝓕 (φ.slice y) (real ξ)‖ ≤ C) : ‖Test.transform φ ξ‖ ≤ Fintype.card (J → ZMod (M ^ 2)) * C := by
  rw [Test.transform_apply, Test.integral_psi_eq l, Test.sum_apply]
  refine (norm_sum_le_of_le (n := fun _ => C) _ fun t _ => le_trans ?_ (h (Test.cellPoint (M : ℚ)⁻¹ t))).trans (by simp)
  rw [Test.modulate_apply, norm_smul, Circle.norm_coe, one_mul, Test.smul_apply, norm_smul, Test.cell_apply _ _ (by simp [NeZero.ne M])]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (by split_ifs <;> simp)
  simpa using inv_le_one_of_one_le₀ (one_le_pow₀ (n := Fintype.card J) (Nat.one_le_cast (α := ℝ) |>.2 (NeZero.one_le (n := M))))

theorem Uniform.crowded [HasField n] [CompleteSpace B] (p : Uniform M H x φ) (h : HasHeights H x) {A} (a : Acts A (x · |>.Q))
    (r : ∀ i, Regular (Test.fieldFourierTransform (Test.slide (ratGL (A i)) 1 (φ i))).mat) (l : ∀ i, 1 ≤ Δ * (x i).density) :
    Crowded fun i => (Test.slide (ratGL (A i)) 1 (φ i)).mat := by
  have : NeZero M := ⟨p.1⟩
  have := HasField.neZero n
  refine Sparse.crowded <| (h.dense l).sparse (a.dual (h.proper · |>.posDef)) p.1 (F := fun i => (Test.transform (φ i)).mat) (fun _ _ => fieldFourierTransform_rat ..) r
    (fun i => mat_support p.1 ((Test.level_transform_dvd _).trans (p.2 i))) <|
    p.3.far.imp fun C c K => (c K).elim fun A a => ⟨Fintype.card (Fin n × Fin k → ZMod (M ^ 2)) * A, fun q => ?_⟩
  rw [← le_div_iff₀' (big_pow_pos ..), mul_assoc, mul_div_assoc]
  exact norm_transform_le_of_slice (p.2 _) fun y => (le_div_iff₀' (big_pow_pos ..)).2 (a ((q.1, y), real fun a => q.2 a.1 a.2))

theorem exists_weight (m : M ≠ 0) : ∃ w : (Fin n → 𝔸) → ℝ, Integrable w ∧ 0 ≤ w ∧ ∀ v, finite v ∈ lattice _ (M : ℚ)⁻¹ → w v = ((1 + ‖real v‖ ^ 2) ^ (n + 1))⁻¹ := by
  have a := integrable_rpow_neg_one_add_norm_sq (μ := volume) (E := Euc (Fin n)) (r := 2 * (n + 1 : ℕ)) (by simp; linarith [n.cast_nonneg (α := ℝ)])
  have c : IsCompact (lattice (Fin n) (M : ℚ)⁻¹ : Set (Fin n → 𝔸f)) := isCompact_univ_pi fun _ => isCompact_multiples
  have := a.mul_prod ((integrableOn_const (μ := volume) (C := (1 : ℝ)) c.measure_ne_top).integrable_indicator c.measurableSet)
  refine ⟨_, (volume_measurePreserving_arrowProdEquivProdArrow ℝ 𝔸f (Fin n)).integrable_comp_of_integrable
    (((PiLp.volume_preserving_toLp _).prod (.id _)).integrable_comp_of_integrable this),
    fun v => mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => zero_le_one) _), fun v h => ?_⟩
  change (1 + ‖real v‖ ^ 2) ^ _ * Set.indicator _ _ (finite v) = _
  rw [Set.indicator_of_mem h, mul_one, neg_div, mul_div_cancel_left₀ _ two_ne_zero, Real.rpow_neg (by positivity), Real.rpow_natCast]

theorem face_rat [HasField n] (f) (A : GL (Fin n) ℚ) (φ : Test (Fin n × Fin (k + 1)) B) (X : Matrix (Fin n) (Fin k) 𝔸) :
    face f (Test.slide (ratGL A) 1 φ).mat X = face f φ.mat ((ratGL A).1 * X) := by
  have e (v : Fin n → 𝔸) : (Test.slide (ratGL A) 1 φ).mat (of fun a => Fin.snoc (X a) (v a)) = φ.mat (of fun a => Fin.snoc (((ratGL A).1 * X) a) (((ratGL A).1 *ᵥ v) a)) := by
    rw [Test.mat_slide, Units.val_one, Matrix.mul_one]
    exact congrArg _ (Matrix.ext fun a => Fin.lastCases (by simp [mul_apply, mulVec, dotProduct]) (by simp [mul_apply]))
  cases f
  · exact (e 0).trans (by rw [mulVec_zero]; rfl)
  · simp only [face, e, ↓reduceIte]
    exact (integral_mulVec (ratGL A) fun v => φ.mat (of fun a => Fin.snoc (((ratGL A).1 * X) a) (v a))).trans (by simp)

theorem Uniform.sparse_face [HasField n] {φ : ι → Test (Fin n × Fin (k + 1)) B} (p : Uniform M H x φ) (h : HasHeights H x) {A} (acts : Acts A (x · |>.Q))
    (r : ∀ i (v : Fin n → 𝔸), Regular fun X : Matrix (Fin n) (Fin k) 𝔸 => (Test.slide (ratGL (A i)) 1 (φ i)).mat (of fun a => Fin.snoc (X a) (v a)))
    (l : ∀ i, (x i).density ≤ Δ) (f) : Sparse fun i => face f (Test.slide (ratGL (A i)) 1 (φ i)).mat := by
  have := HasField.neZero n
  have z (F : Matrix (Fin n) (Fin (k + 1)) 𝔸 → B) (X) (e : ∀ v : Fin n → 𝔸, F (of fun a => Fin.snoc (X a) (v a)) = 0) : face f F X = 0 := by
    cases f; exacts [e 0, by simp [face, e]]
  refine (h.sparse l).sparse acts p.1 (F := fun i => face f (φ i).mat) (fun _ _ => face_rat ..) (fun i X v a b => z _ X fun u => r i u X v a b)
    (fun i X ne a c => by_contra fun m => ne <| z _ X fun v => by_contra fun ne => m (by simpa using mat_support p.1 (p.2 i) _ ne a c.castSucc)) ?_
  obtain ⟨C, d⟩ := p.rapid
  obtain ⟨R, b, s⟩ := h.shape
  obtain ⟨D, b⟩ := ((Bounded.const (1 : ℝ)).add b).exists_le
  obtain ⟨w, wi, w0, we⟩ := exists_weight (n := n) p.1
  refine ⟨D * (n + 1) + C, fun K => (d (K + (n + 1))).elim fun A d => ⟨max 1 (∫ v, w v) * A, fun ⟨i, X⟩ => ?_⟩⟩
  dsimp only
  set L := (x i).q'.trace + len (x i).Q fun a : Fin n × Fin k => (X a.1 a.2).1
  have L0 : 0 ≤ L := add_nonneg (s i).q'.trace_nonneg (len_nonneg (s i).posSemidef _)
  have key (v : Fin n → 𝔸) : ‖(φ i).mat (of fun a => Fin.snoc (X a) (v a))‖ ≤ ((1 + ‖real v‖ ^ 2) ^ (n + 1))⁻¹ * (A * big (H i) ^ (D * (n + 1) + C) / big L ^ K) := by
    have q := (s i).nonneg (real v)
    have d := d (i, of fun a => Fin.snoc (X a) (v a))
    simp only [len, Fin.sum_univ_castSucc, of_apply, Fin.snoc_castSucc, Fin.snoc_last, ← add_assoc (x i).q'.trace] at d
    change big (L + quad (x i).Q (real v)) ^ _ * _ ≤ _ at d
    have a : 1 + ‖real v‖ ^ 2 ≤ big (H i) ^ D * big (L + quad (x i).Q (real v)) := by
      have := (s i).lower (real v)
      simp only [dotProduct, ← sq, ← EuclideanSpace.real_norm_sq_eq] at this
      nlinarith [b i, (s i).pos, one_le_big (L + quad (x i).Q (real v)), le_big (L + quad (x i).Q (real v))]
    have c : big L ≤ big (L + quad (x i).Q (real v)) := max_le_max le_rfl (abs_le_abs_of_nonneg L0 (by linarith))
    rw [le_inv_mul_iff₀ (by positivity), le_div_iff₀ (big_pow_pos ..)]
    have := big_pos L; have := big_pos (H i); have := big_pos (L + quad (x i).Q (real v))
    grw [a, c]
    exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left d (big_pow_pos (H i) (D * (n + 1))).le).trans_eq (by ring))
  have k0 := key 0
  simp only [map_zero, norm_zero, zero_pow two_ne_zero, add_zero, one_pow, inv_one, one_mul] at k0
  have o := (norm_nonneg _).trans k0
  rw [← le_div_iff₀' (big_pow_pos ..), mul_assoc, mul_div_assoc]
  cases f
  · exact k0.trans (le_mul_of_one_le_left o (le_max_left ..))
  refine (norm_integral_le_of_norm_le (wi.mul_const _) (.of_forall fun v => ?_)).trans ((integral_mul_const ..).trans_le (mul_le_mul_of_nonneg_right (le_max_right ..) o))
  by_cases e : (φ i).mat (of fun a => Fin.snoc (X a) (v a)) = 0
  · rw [e, norm_zero]; exact mul_nonneg (w0 v) o
  · exact we v (mem_lattice.2 fun a => by simpa using mat_support p.1 (p.2 i) _ e a (.last k)) ▸ key v

theorem abs_le_of_gram {g : Matrix (Fin n) (Fin n) ℝ} {R : ℝ} (o : 1 ≤ R) (l : ∀ t, (g *ᵥ t) ⬝ᵥ (g *ᵥ t) ≤ R * (t ⬝ᵥ t)) (i j) : |g i j| ≤ R :=
  abs_le_of_sq_le_sq (le_trans (by simpa using (sq_le_dot _ i).trans (l (Pi.single j 1))) (le_self_pow₀ o two_ne_zero)) (by linarith)

theorem sharp_bounds {y : Coord n} {R} (h : y.ShapeLE R) (q : y.q = 0) (q' : y.q' = 0) :
    y.g.det ≠ 0 ∧ (∀ t, (y.g *ᵥ t) ⬝ᵥ (y.g *ᵥ t) ≤ R * (t ⬝ᵥ t)) ∧ ∀ t, (y.g⁻¹ *ᵥ t) ⬝ᵥ (y.g⁻¹ *ᵥ t) ≤ R * (t ⬝ᵥ t) := by
  have d : y.g.det ≠ 0 := by simpa [Coord.density_sharp q q'] using Coord.density_pos h.posDef
  exact ⟨d, by simpa only [Coord.Q, q, q', quad_form_sharp] using h.upper, fun t => by
    simpa only [Coord.Q, q, q', quad_form_sharp, mulVec_mulVec, mul_nonsing_inv _ d.isUnit, one_mulVec] using h.lower (y.g⁻¹ *ᵥ t)⟩

theorem negligible_schwartz (f : 𝓢(Euc (Fin n × Fin k), B)) : Negligible (‖·‖) fun t => f t := fun K => ⟨2 ^ K * Schwartz.size K f, fun t => by
  have := big_pos ‖t‖
  grw [← Schwartz.apply_le_size f K t, ← mul_assoc, ← mul_pow]
  gcongr
  exact max_le (by simp) (by rw [abs_norm]; linarith [norm_nonneg t])⟩

theorem decays_near (U : ι → Box n) {y : ι → Coord n} (m : ∀ i, y i ∈ U i) (q : ∀ i, (y i).q = 0) (q' : ∀ i, (y i).q' = 0) (Φ : 𝓢(Euc (Fin n × Fin k), ℂ)) :
    Decays (U · |>.height) (U · |>.center) fun i => near r (y i).g Φ := by
  have s (i) := (Box.heightLE (m i)).1
  choose d _ l using fun i => sharp_bounds (s i) (q i) (q' i)
  replace l (i) := abs_le_of_gram (s i).one_le (l i)
  have R : Bounded (U · |>.height) fun i => 2 * (U i).height := (Bounded.const _).mul .self
  have a : Bounded (U · |>.height) fun i => Jet.comp (r := r) (mulRight (y i).g⁻¹) := (((Bounded.const 1).max ((Bounded.const (n : ℝ)).mul R)).pow r).of_le fun i => by
    grw [Jet.norm_comp_le, norm_mulRight_le (s i).pos.le (l i)]
  have b : Bounded (U · |>.height) fun i => (y i).g⁻¹.det := ((Bounded.const (n.factorial : ℝ)).mul (R.pow n)).of_le fun i => by
    simpa using det_le (abv := AbsoluteValue.abs) (l i)
  have tr (i) : (U i).center.q'.trace ≤ n := (Finset.sum_le_card_nsmul _ _ 1 fun j _ => by
    have := ((Coord.abs_q'_le _ j j).trans (m i).2).trans ((radius_le (U i).one_le).trans (inv_le_one_of_one_le₀ (U i).one_le))
    exact (le_abs_self _).trans (by simpa [q'] using this)).trans (by simp)
  have key (f : 𝓢(Euc (Fin n × Fin k), Jet r (Mat n))) (g Q : ι → Matrix (Fin n) (Fin n) ℝ) (p : ∀ i, (Q i).PosDef) (h : ∀ i t, quad (Q i) t ≤ 2 * ((g i *ᵥ t) ⬝ᵥ (g i *ᵥ t))) :
      Rapid (U ·.1 |>.height) (fun p : ι × Euc (Fin n × Fin k) => (U p.1).center.q'.trace + len (Q p.1) p.2) fun p => f (act k (g p.1) p.2) :=
    .of_negligible <| ((negligible_schwartz f).comp _).trans <| ((Bounded.const (n : ℝ)).add ((Bounded.const 2).mul (Bounded.self.pow 2))).of_nonneg
      (fun _ => add_nonneg (U _).center_le.q'.trace_nonneg (len_nonneg (p _).posSemidef _)) fun p => add_le_add (tr _) <| by
        simp only [norm_sq_eq, col_act, Finset.mul_sum]; exact Finset.sum_le_sum fun _ _ => h ..
  constructor
  · refine (key (nearOne r Φ) (y · |>.g) _ (U · |>.center_le.posDef) fun i t => ?_).of_le_mul (a.comp _) fun p => ?_
    · have := Box.quad_le (U i).center_mem (m i) t
      rw [Coord.Q.eq_1 (y i), q, q', quad_form_sharp] at this
      linarith [dot_nonneg ((y i).g *ᵥ t)]
    · rw [coe_near Φ (d _), mul_comm]; exact ContinuousLinearMap.le_opNorm ..
  · refine (key (𝓕 (nearOne r Φ)) (fun i => (y i).g⁻¹ᵀ) _ (U · |>.center_le.posDef.inv) fun i t => ?_).of_le_mul (((b.abs.pow k).mul a.norm).comp _) fun p => ?_
    · have := Box.quad_le (m i) (U i).center_mem ((U i).center.Q⁻¹ *ᵥ t)
      have c := two_mul_dot_le .one ((y i).g⁻¹ᵀ *ᵥ t) ((y i).g *ᵥ (U i).center.Q⁻¹ *ᵥ t)
      rw [Coord.Q.eq_1 (y i), q, q', quad_form_sharp, quad, mulVec_mulVec t (U i).center.Q, mul_nonsing_inv _ (U i).center_le.posDef.det_pos.ne'.isUnit,
        one_mulVec, dotProduct_comm _ t] at this
      rw [one_mulVec, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, ← transpose_mul, nonsing_inv_mul _ (d i).isUnit, transpose_one, one_mulVec, quad_one, quad_one] at c
      rw [quad]
      linarith [dot_nonneg ((y i).g⁻¹ᵀ *ᵥ t)]
    · grw [fourier_near Φ (d _), norm_smul, ContinuousLinearMap.le_opNorm, norm_mul, norm_norm]
      exact le_of_eq (by ring)

end Grand.Zero
