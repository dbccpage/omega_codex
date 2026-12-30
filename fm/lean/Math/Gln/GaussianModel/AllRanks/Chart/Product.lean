import Gln.GaussianModel.AllRanks.Chart.Decay.Ends

noncomputable section

namespace Grand.Tube

open Matrix Limit Ample AtomicBall Filter Topology

variable {n : ℕ} [HasField n] {N : Window} {c : Chain n} {S Δ A T a s t t' : ℝ} {x : Coord n} {B : AtomicBall n N}

structure Falls (S Δ A : ℝ) (χ : AtomicBall n N → ℝ) : Prop where
  upper {B : AtomicBall n N} : χ B ≠ 0 → B.Spans S → B.density ≤ A * Δ
  lower {B : AtomicBall n N} : χ B ≠ χ 0 → B.Spaced S → B.BlurLE S → Δ ≤ A * B.density

theorem falls_basicCut (z : n ≠ 0) {R : ℝ} {k : ℤ} (r : S ≤ reach n N R) (l : Real.exp (2 * |a|) ≤ A) (u : (11 / 10) ^ k ≤ A * Δ) (v : Δ ≤ A * (11 / 10) ^ k) :
    Falls S Δ (2 * A ^ (n + 1)) (basicCut (n := n) N R k a) := by
  have := (Real.exp_pos _).trans_le l
  refine ⟨fun h s => ?_, fun h s b => ?_⟩
  · grw [density_of_cut_ne_zero (mt (basicCut_eq_zero (s.mono r)) h) l, u]; apply le_of_eq; ring
  · rw [basicCut_origin z] at h
    grw [v, density_of_cut_ne_one (mt (basicCut_eq_one (s.mono r) (b.mono r)) h) l]; apply le_of_eq; ring

theorem falls_chart (z : n ≠ 0) {U : Chart n N} {χ : AtomicBall n N → ℝ} (l : Real.exp (2 * |a|) ≤ A) (h : ∀ B, χ B ≠ 0 → U.ω (B.move a) ≠ 0) :
    Falls S U.density (2 * A ^ (n + 1)) χ := by
  have o := (Real.one_le_exp (by positivity)).trans l
  have k {B} (w : χ B ≠ 0) : B.rank = n ∧ B.density ≤ 2 * A ^ n * U.density ∧ U.density ≤ 2 * A ^ n * B.density := by
    obtain ⟨x, p, e, w⟩ := Datum.exists_of_sum_ne (h B w)
    obtain ⟨u, v⟩ := e ▸ Chart.density_near (U.box.mem_of_ne p.1 w)
    have d := U.density_pos
    exact ⟨by simpa using congrArg AtomicBall.rank e, by nlinarith [le_density_move B l, one_le_pow₀ (n := n) o], by linarith [density_move_le B l]⟩
  have p := U.density_pos
  refine ⟨fun w _ => (k w).2.1.trans (by gcongr; omega), fun {B} w _ _ => (k fun e => w (e.trans ?_)).2.2.trans ?_⟩
  · exact (by_contra fun w => z (by simpa using (k (B := 0) w).1.symm) : χ 0 = 0).symm
  · have := B.density_nonneg; gcongr; omega

theorem Coord.Valid.det_flow_le (v : x.Valid) (o : 1 ≤ s) : (1 + s • x.q').det * (x.flow s).Q.det ≤ (1 + x.q').det * x.Q.det := by
  have p : 0 < s := by linarith
  let f (s ε : ℝ) := (fromBlocks (s⁻¹ • (ε • 1 + x.q)) x.gᵀ (-x.g) (1 + s • x.q')).det
  have k (s) : Tendsto (f s) (𝓝[>] 0) (𝓝 (f s 0)) := (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  suffices f s 0 ≤ f 1 0 by rw [← v.det_block, ← Coord.q'_flow, ← (v.flow p.le).det_block]; simpa [f] using this
  refine le_of_tendsto_of_tendsto (k s) (k 1) (eventually_nhdsWithin_of_forall fun ε (e : 0 < ε) => ?_)
  have q := ((PosDef.one (n := Fin n) (R := ℝ)).smul e).add_posSemidef v.q
  simp only [f]
  generalize ε • 1 + x.q = Q at q
  have w : (x.q' + x.g * Q⁻¹ * x.gᵀ).PosSemidef := v.q'.add (by simpa using q.inv.posSemidef.mul_mul_conjTranspose_same x.g)
  have e {s : ℝ} (p : 0 < s) : (fromBlocks (s⁻¹ • Q) x.gᵀ (-x.g) (1 + s • x.q')).det = Q.det * ((1 + s • (x.q' + x.g * Q⁻¹ * x.gᵀ)).det / s ^ n) := by
    have := (q.smul (inv_pos.2 p)).isUnit.invertible
    rw [det_fromBlocks₁₁, invOf_eq_right_inv (b := s • Q⁻¹) (by simp [mul_nonsing_inv _ q.det_pos.ne'.isUnit, p.ne'])]
    simp [add_assoc]; ring
  rw [e p, e one_pos, one_pow, div_one, one_smul]
  refine mul_le_mul_of_nonneg_left ((div_le_iff₀' (by positivity)).2 ?_) q.det_pos.le
  simpa only [Fintype.card_fin] using det_le_of_le (c := s) (PosDef.one.add_posSemidef w) (PosSemidef.one.add (w.smul p.le))
    fun t => by rw [quad_add, quad_smul, quad_add 1, quad_one]; nlinarith [dot_nonneg t]

theorem compare_balls (m : t ∈ c.times N.mod) (m' : t' ∈ c.times N.mod) (r : (c.ball N t).rank = n) (o : 1 ≤ A) (l : 1 ≤ T)
    (d : (c.ball N t).density ≤ A * (c.ball N t').density) : ((c.ball N t).Spans T → (c.ball N t').Spans (A ^ 2 * T)) ∧
    ((c.ball N t').Spaced T → (c.ball N t).Spaced (A ^ 2 * T)) ∧ ((c.ball N t').BlurLE T → (c.ball N t).BlurLE (2 * (A ^ 2 * T))) := by
  have u : T ≤ A ^ 2 * T := le_mul_of_one_le_left (by linarith) (one_le_pow₀ o)
  rcases le_total t t' with e | e
  · have p := precedes m' e
    exact ⟨fun h => (p.spans h).mono u, fun h => (p.spaced (by linarith) h).mono u, fun h => (p.blurLE h).mono (by linarith)⟩
  have r' := rank_of_density (pos_of_mul_pos_right ((density_pos r).trans_le d) (by linarith))
  have k := (precedes m e).reverse r' (by linarith) d
  refine ⟨k.spans (sq_nonneg A), k.spaced (by linarith), fun h => ?_⟩
  rcases c.z_nonneg.eq_or_lt' with s | s
  · exact (isSharp_of_z s ..).blurLE (by linarith)
  obtain ⟨D, x, p, b⟩ := exists_datum r'
  rw [ball_eq_move s N t' t, b, Datum.move_ball _ p] at d ⊢
  have w := Real.one_le_exp (mul_nonneg zero_le_two (div_nonneg (sub_nonneg.2 e) s.le))
  generalize Real.exp _ = σ at d w ⊢
  have q := p.flow (zero_lt_one.trans_le w)
  rw [D.density_ball p, D.density_ball q, mul_left_comm] at d
  have d₁ := (Coord.det_le_iff p.posDef q.posDef (by linarith)).2 (le_of_mul_le_mul_left d (Nat.cast_pos.2 Nat.card_pos))
  have P := PosDef.one.add_posSemidef p.q'
  have d₂ : (1 + σ • x.q').det ≤ A ^ 2 * (1 + x.q').det :=
    le_of_mul_le_mul_right (by linarith [p.det_flow_le w, mul_le_mul_of_nonneg_left d₁ P.det_pos.le]) q.posDef.det_pos
  intro ξ
  have d₃ := (quad_mul_det_le P (PosSemidef.one.add q.q').1 (fun t => by
    rw [quad_add, quad_add, Coord.q'_flow, quad_smul]; nlinarith [quad_nonneg p.q' t]) ξ).trans (mul_le_mul_of_nonneg_left d₂ (quad_nonneg P.posSemidef ξ))
  rw [← mul_assoc, mul_le_mul_iff_of_pos_right P.det_pos, quad_add, quad_add, quad_one] at d₃
  have v := h ξ
  rw [b, D.q'_ball p] at v
  rw [D.q'_ball q]
  linarith [mul_le_mul_of_nonneg_left (add_le_add v (le_mul_of_one_le_left (dot_nonneg ξ) l)) (sq_nonneg A), dot_nonneg ξ]

variable {P ι κ : Type} [Setting n P] [Fintype κ] [Nonempty κ] {R S Δ : ι → ℝ} {ℓ : Fin 2 → ℕ}

theorem exists_root {J : ℝ → ℝ} (h : Bounded (fun T => T) J) (R : ι → ℝ) : ∃ T : ι → ℝ, Bounded T R ∧ (∀ i, 0 ≤ T i) ∧ ∀ i, 4 ≤ T i → J (T i) < big (R i) := by
  obtain ⟨C, h⟩ := h.exists_le
  have k (i) : ∃ T ≥ 0, T ^ (C + 1) = big (R i) := ⟨_, Real.rpow_nonneg (big_pos _).le _, Real.rpow_inv_natCast_pow (big_pos _).le (by simp)⟩
  choose T p e using k
  refine ⟨T, (Bounded.self.pow (C + 1)).of_abs_le fun i => (abs_le_big _).trans (e i).ge, p, fun i l => (h _).trans_lt ?_⟩
  rw [← e, big_eq (by linarith)]; exact pow_lt_pow_right₀ (by linarith) C.lt_succ_self

theorem exists_root₂ {J : ℝ → ℝ} (h : Bounded (fun T => T) J) {X Y : ι → ℝ} (a : Bounded X R) (b : Bounded Y R) (X0 : ∀ i, 0 ≤ X i) (Y0 : ∀ i, 0 ≤ Y i) :
    ∃ T : ι → ℝ, Bounded T R ∧ (∀ i, 0 ≤ T i) ∧ ∀ i, 4 ≤ T i → J (T i) < X i ∧ J (T i) < Y i := by
  obtain ⟨C, a⟩ := a.exists_big_le
  obtain ⟨D, b⟩ := b.exists_big_le
  refine (exists_root (h.big.pow (C + D)) R).imp fun T ⟨u, v, w⟩ => ⟨u, v, fun i l => ?_⟩
  have k {X : ℝ} {E} (p : 0 ≤ X) (e : E ≤ C + D) (a : big (R i) ≤ big X ^ E) : J (T i) < X := lt_of_not_ge fun z => (w i l).not_ge <|
    a.trans ((big_pow_le _ e).trans (pow_le_pow_left₀ (big_pos _).le (max_le_max le_rfl (abs_le_abs_of_nonneg p z)) _))
  exact ⟨k (X0 i) (by omega) (a i), k (Y0 i) (by omega) (b i)⟩

section

variable (P) {M : ℕ} [NeZero M] {χ : κ → ι → AtomicBall n (.sym M) → ℝ} {Ψ : Test (Fin n × κ) ℂ} (adm : Admissible ℓ Ψ) (lev : Ψ.level ∣ M)
  (h : ∀ a, Basic R (fun _ => .sym M) (χ a)) (falls : ∀ a i, Falls (S i) (Δ i) A (χ a i)) (hS : Bounded S R) (S0 : ∀ i, 0 ≤ S i)

include adm lev h falls hS S0

theorem negligible_of_falls {X : ι → ℝ} {J : ℝ → ℝ} (hJ : Bounded (fun T => T) J) (hX : Bounded X R) (X0 : ∀ i, 0 ≤ X i) (far : ∀ i T, 2 ≤ T → J T < X i →
    (∀ c, (∀ a, Sees (χ a i) c) → ∀ t ∈ c.times M, (c.ball (.sym M) t).density ≤ A * Δ i → ¬(c.ball (.sym M) t).Spans T) ∨
    ∀ c, (∀ a, Sees (χ a i) c) → ∀ t ∈ c.times M, Δ i ≤ A * (c.ball (.sym M) t).density → (c.ball (.sym M) t).BlurLE T → ¬(c.ball (.sym M) t).Spaced T) :
    Negligible R fun i => product P (χ · i) Ψ := by
  have b := (Bounded.const (M ^ 2 : ℝ)).mul ((Bounded.self (R := fun T => T)).pow 2)
  obtain ⟨T, hT, T0, k⟩ := exists_root₂ (b.max ((hJ.comp _).trans b)) hS hX S0 X0
  have o : (1 : ℝ) ≤ M ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 (NeZero.pos M))
  have u {i} (l : 4 ≤ T i) : M ^ 2 * T i ≤ M ^ 2 * T i ^ 2 := by gcongr; nlinarith
  have v (i) : T i ^ 2 ≤ M ^ 2 * T i ^ 2 := le_mul_of_one_le_left (sq_nonneg _) o
  have w {i} (l : 4 ≤ T i) : M ^ 2 * T i ^ 2 ≤ S i := le_of_max_le_left (k i l).1.le
  have st {I : Type} (R : I → ℝ) : Steady R (fun _ => M) fun _ => Ψ := ⟨fun _ => lev, 0, fun l => ⟨Ψ.seminorm l, by simp⟩⟩
  obtain ⟨C, flat⟩ := adm.flat
  refine .by_cases (fun i => ∀ c, (∀ a, Sees (χ a i) c) → ∀ t ∈ c.times M, (c.ball (.sym M) t).density ≤ A * Δ i → ¬(c.ball (.sym M) t).Spans (M ^ 2 * T i ^ 2)) ?_ ?_
  · exact negligible_thin P (fun a => basic_reindex (h a) Subtype.val .self) (st _) (hT.comp _) (fun _ => T0 _) (fun _ => adm)
      fun i c l s a t m z p => i.2 c s t m ((falls a i).upper z (p.mono ((u l).trans (w l)))) (p.mono (u l))
  refine negligible_thick P (fun a => basic_reindex (h a) Subtype.val .self) (st _) (hT.comp _) (fun _ => T0 _)
    (fun _ => flat) (fun _ _ _ _ => .inl adm) fun i c l s a t m z b => ⟨adm, fun p => ?_⟩
  exact (far i _ (le_trans (by nlinarith) (v i)) (max_lt_iff.1 (k i l).2).2).resolve_left i.2 c s t m
    ((falls a i).lower z (p.mono ((u l).trans (w l))) (b.mono ((v i).trans (w l)))) (b.mono (v i)) (p.mono (u l))

theorem negligible_ends (pos : ∀ i, 0 < Δ i) (far : Bounded (fun i => max (Δ i) (Δ i)⁻¹) R) : Negligible R fun i => product P (χ · i) Ψ := by
  obtain ⟨C, hC⟩ := AtomicBall.exists_shapeLE n
  have b := (Bounded.self (R := fun T => T)).max (.const (max |A| (Window.sym M).size))
  refine negligible_of_falls P adm lev h falls hS S0 (b.mul ((b.pow n).mul ((b.pow C).pow n))) far (fun i => le_max_of_le_left (pos i).le) fun i T two l => ?_
  obtain ⟨u, v, w⟩ : T ≤ max T (max |A| (Window.sym M).size) ∧ A ≤ max T (max |A| (Window.sym M).size) ∧ (Window.sym M).size ≤ max T (max |A| (Window.sym M).size) := by
    simp only [le_max_iff, le_refl, le_abs_self, true_or, or_true, and_self]
  generalize max T (max |A| (Window.sym M).size) = X at u v w l
  have p := pos i
  have o : 1 ≤ X := by linarith
  refine (le_total (Δ i) 1).imp (fun e c _ t _ d s => l.not_ge ?_) fun e c _ t _ d _ s => l.not_ge ?_
  · replace d := d.trans (mul_le_mul_of_nonneg_right v p.le)
    have := (hC _ _ X (two.trans u) (.inr (.inr ⟨s.mono u, d.trans (by nlinarith)⟩))).le_density
    grw [max_eq_right (e.trans ((one_le_inv₀ p).2 e)), inv_le_iff_one_le_mul₀ p, ← one_le_pow₀ (n := n) o]
    exact this.trans (by grw [d]; apply le_of_eq; ring)
  · replace d := d.trans (mul_le_mul_of_nonneg_right v (density_nonneg _))
    grw [max_eq_left ((inv_le_one_of_one_le₀ e).trans e), d, (hC _ _ X (two.trans u) (.inr (.inl ⟨s.mono u, w, e.trans d⟩))).density_le w]

theorem negligible_chart {three : 3 ≤ (Window.sym M).size} {U : ι → Index n (.sym M)} (e : ∀ i, Δ i = (Chart.of three (U i)).density)
    (on : ∀ i, ∃ a b, ∀ B, χ a i B ≠ 0 → (Chart.of three (U i)).ω (B.move b) ≠ 0) (far : Bounded (fun i => ((atlas n).box (U i).1).height) R) :
    Negligible R fun i => product P (χ · i) Ψ := by
  obtain ⟨C, hC⟩ := AtomicBall.exists_shapeLE n
  refine negligible_of_falls P adm lev h falls hS S0 (J := fun T => 2 * (2 * ((2 * big A) ^ 2 * T)) ^ (C + 1)) (by have := Bounded.self (R := fun T : ℝ => T); bounded) far
    (fun _ => (Box.height_pos _).le) fun i T two l => ?_
  have o : 1 ≤ 2 * big A := by linarith [one_le_big A]
  have r : 2 ≤ (2 * big A) ^ 2 * T := two.trans (le_mul_of_one_le_left (by linarith) (one_le_pow₀ o))
  have d := (Chart.of three (U i)).density_pos
  have meets {c} (s : ∀ a, Sees (χ a i) c) : ∃ t x, (Chart.of three (U i)).Meets c t x ∧ (Chart.of three (U i)).ω (c.ball _ t) ≠ 0 := by
    obtain ⟨a, b, k⟩ := on i
    obtain ⟨t, m, z⟩ := s a
    replace z := move_ball_eq c _ t b ▸ k _ z
    exact ⟨_, (Chart.exists_meets ((move_mem_times b).2 m) z).imp fun _ w => ⟨w, z⟩⟩
  rw [e]
  refine (em (∃ x ∈ (Chart.of three (U i)).box, Tube.Spans x.Q ((2 * big A) ^ 2 * T))).symm.imp (fun z c s t m u p => z ?_) fun ⟨y, my, sp⟩ c s t m u b p => ?_ <;>
    obtain ⟨t₀, x, k, w⟩ := meets s <;> obtain ⟨d₁, d₂⟩ := k.ball ▸ Chart.density_near k.mem
  · have := (compare_balls (N := .sym M) m k.time p.rank_eq o (by linarith : 1 ≤ T) (u.trans (by nlinarith [le_big A]))).1 p
    rw [k.ball, Datum.ball, spans_ball, Datum.frame_forms, ← BallForms.coords_Q, k.proper.coords_forms] at this
    exact ⟨x, k.mem, this⟩
  have q := (compare_balls (N := .sym M) k.time m k.heightLE.rank_eq o (by linarith : 1 ≤ T)
    (by linarith [mul_le_mul_of_nonneg_right (le_big A) (c.ball (.sym M) t).density_nonneg])).2
  have v : (c.ball (.sym M) t₀).Spans (2 * ((2 * big A) ^ 2 * T)) := by
    rw [k.ball, Datum.ball, spans_ball, Datum.frame_forms, ← BallForms.coords_Q, k.proper.coords_forms]
    exact Tube.Embeds.spans ⟨1, by simp, fun t => by rw [ofInt_one, one_mulVec]; linarith [Box.quad_le k.mem my t, my.1.nonneg t]⟩ zero_le_two sp
  exact l.not_gt (height_lt w (((hC _ _ _ (by linarith) (.inl ⟨(q.1 p).mono (by linarith), v⟩)).mono (pow_le_pow_two (by linarith) C.le_succ)).heightLE
    ((q.2 b).mono (le_self_pow₀ (by linarith) (by simp)))))

end

variable (P) in
theorem decays_blur {M : ι → ℕ} [∀ i, NeZero (M i)] {χ : κ → ∀ i, AtomicBall n (.sym (M i)) → ℝ} {Ψ : ι → Test (Fin n × κ) ℂ} {U : ∀ i, Chart n (.sym (M i))} {F : ℝ}
    (h : ∀ a, Basic R (fun i => .sym (M i)) (χ a)) (st : Steady R M Ψ)
    (flat : ∀ i X, (Test.fieldFourierTransform (Ψ i)).mat X ≠ 0 → SpansBy F (X.map Prod.fst))
    (falls : ∀ a i, Falls (S i) (U i).density A (χ a i)) (hU : Bounded R fun i => (U i).height) (hS : ∀ i, 2 * (U i).height ≤ S i)
    (on : ∀ i, ∃ a b, ∀ B, χ a i B ≠ 0 → (U i).ω (B.move b) ≠ 0) :
    ∃ C : ℕ, ∀ K : ℕ, ∃ A, ∀ i, big (U i).box.center.q'.trace ^ K * ‖product P (χ · i) (Ψ i)‖ ≤ A * big (R i) ^ C := by
  obtain ⟨C, hC⟩ := bounded_product P h st.level fun l => st.size.elim fun C k => (k l).elim fun A k =>
    ((Bounded.const A).mul (Bounded.self.big.pow C)).of_nonneg (fun _ => Test.seminorm_nonneg ..) k
  refine ⟨1 + C, fun K => ?_⟩
  let X (i) := (U i).box.center.q'.trace
  let I := {i // big (R i) ≤ big (X i) ^ K}
  have tr {i T} (l : ∀ j, (U i).box.center.q' j j ≤ T) : X i ≤ n * T := (Finset.sum_le_card_nsmul _ _ T fun j _ => l j).trans_eq (by simp)
  have top (i) := tr (T := (U i).height) fun j => by simpa using (U i).box.center_le.blur (Pi.single j 1)
  have hX : Bounded (fun i : I => X i) fun i => R i := ⟨K, fun i => (abs_le_big _).trans i.2⟩
  have X0 (i : I) : 0 ≤ X i := (U i).box.center_le.q'.trace_nonneg
  obtain ⟨T, hT, T0, k⟩ := exists_root₂ (J := fun T => n * (2 * ((2 * big A) ^ 2 * T ^ 2) + 1)) (by have := Bounded.self (R := fun T : ℝ => T); bounded) hX hX X0 X0
  have key : Negligible (fun i : I => R i) fun i => product P (χ · i) (Ψ i) := by
    refine negligible_thick P (ℓ := 0) (M := fun i : I => M i) (fun a => basic_reindex (h a) Subtype.val .self)
      ⟨fun _ => st.level _, st.size.imp fun _ k l => (k l).imp fun _ k _ => k _⟩ hT T0 (fun i => flat i)
      (fun i c _ _ => .inr ((on i).imp fun a ⟨b, w⟩ => by_contra fun z => c.dim_ne_zero (by simpa using (Box.heightLE_of_sum _ (w 0 z)).rank_eq.symm)))
      fun i c l s a t m z b => ((k i l).1.not_ge (tr fun j => ?_)).elim
    obtain ⟨t₀, x, e⟩ : c ∈ (U i).patch := let ⟨a, b, w⟩ := on i; let ⟨t, m, z⟩ := s a; ⟨_, Chart.exists_meets ((move_mem_times b).2 m) (move_ball_eq c _ t b ▸ w _ z)⟩
    have o := one_le_big A
    have p := (c.ball (.sym (M i)) t).density_nonneg
    have d : (c.ball (.sym (M i)) t₀).density ≤ 2 * big A * (c.ball (.sym (M i)) t).density := by
      rcases le_total t₀ t with u | u
      · exact (precedes (N := .sym (M i)) m u).density_le.trans (le_mul_of_one_le_left p (by linarith))
      have H := e.heightLE.mono (hS i)
      have v := (falls a i).lower z ((precedes e.time u).spaced (zero_le_one.trans H.one_le) H.shapeLE.spaced) ((precedes e.time u).blurLE H.blurLE)
      rw [e.ball]; linarith [(Chart.density_near e.mem).1, (U i).density_pos, mul_le_mul_of_nonneg_right (le_big A) p]
    have v := (compare_balls e.time m e.heightLE.rank_eq (by linarith) (by nlinarith) d).2.2 b (Pi.single j 1)
    rw [e.ball, Datum.q'_ball _ e.proper, quad_single, dotProduct_single, Pi.single_eq_same] at v
    have w : |x.q' j j - (U i).box.center.q' j j| ≤ 1 :=
      ((Coord.abs_q'_le _ j j).trans e.mem.2).trans ((radius_le (U i).box.one_le).trans (inv_le_one_of_one_le₀ (U i).box.one_le))
    linarith [neg_le_of_abs_le w]
  obtain ⟨B, hB⟩ := (((((Bounded.const (n : ℝ)).mul (hU.comp _)).of_nonneg X0 fun i => top i).big.pow K).mul_negligible key.norm).exists_le
  refine ⟨big B, fun i => ?_⟩
  have o := one_le_big (R i)
  have p := big_pos B
  rcases le_total (big (R i)) (big (X i) ^ K) with e | e
  · exact (le_of_abs_le (hB ⟨i, e⟩)).trans ((le_big B).trans (le_mul_of_one_le_right p.le (one_le_pow₀ o)))
  · exact (mul_le_mul e (hC i) (norm_nonneg _) (by linarith)).trans (by rw [pow_add, pow_one]; exact le_mul_of_one_le_left (by positivity) (one_le_big B))

end Grand.Tube
