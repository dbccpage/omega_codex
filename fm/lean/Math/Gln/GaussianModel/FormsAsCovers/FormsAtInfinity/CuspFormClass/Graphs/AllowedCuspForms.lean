import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.ResonantPoissonCorrection

namespace FormsAsCovers.Infinity.True.Single

open Newton Thom Filter Topology
open FormsAsCovers.Infinity.Norm (Size by₁ Atlas Setup Same Jet)
open Capelli (extend Weights Mat)
open ResonantSeries (ratio ratio_pos Derived Scheme Short Affords Tamed inputs model)
open scoped MatrixGroups

variable {P : Type} {Y : Tests.Space P} {F : Setup Y} {m d e N : ℕ} {A : Atlas (m + 2) F.toFibre} {y₀ θ u : ℝ} {ht : Mat (m + 2) → ℝ} {f : Weights (m + 2)}
  {π : Scheme (m + 2)} {Q : ℝ → Point (m + 2) → Prop}

theorem tendsto_of_short {w : Point _ → _} {X : ℕ → _ → _} (h : Short A θ d e fun j x => w x - X j x) (x) : Tendsto (X · x) atTop (𝓝 (w x)) := by
  simpa using (h.null x).const_sub (w x)

variable (A) in
theorem exists_dets (fit : Fit A y₀) : ∃ K : Set ℂ, IsCompact K ∧ (∀ b ∈ K, b ≠ 0) ∧ ∀ {t x y}, Beside A t x → Same A.Γ x y → detAt y ∈ K :=
  ⟨norm ⁻¹' Set.Icc 3⁻¹ 3, (isCompact_closedBall (0 : ℂ) 3).of_isClosed_subset (isClosed_Icc.preimage continuous_norm) fun _ m => mem_closedBall_zero_iff.2 m.2,
    fun _ m => norm_pos_iff.1 (lt_of_lt_of_le (by simp) m.1), fun h s => have h := h.same fit s; ⟨inv_le_of_inv_le₀ (norm_pos_iff.2 h.inDom.2) h.det_le.2, h.det_le.1⟩⟩

namespace Ample

variable (h : Ample π u ht f) (fix : ∀ γ ∈ A.Γ, Fixes γ f) (r : Affords y₀ u A fun γ => ht (γ · ·)) (mod : IsModerate N ht) (bdd : BoundedBy ht f)
  (q : Rates A (fun γ => ht (γ · ·)) (2 * (m + 1)) ((2 * (m + 1) + 1 : ℕ) + (2⁻¹ - u)) Q) {Δ : ℂ → Point (m + 2) → Jet (m + 2)}
  (lim : ∀ b ≠ 0, ∀ x, Tendsto (fun j => rounded π j (extend b (W f)) x - rounded π j (extend (detAt x) (W f)) x) atTop (𝓝 (Δ b x).1))
include h fix r mod bdd q lim

set_option maxHeartbeats 400000 in
theorem expands {ω : Point _ → Jet _} {a : Fin 3 → Point _ → _} (factor : ∀ i x, Tendsto (fun j => rounded π j (extend (detAt x) (inputs f i)) x) atTop (𝓝 (a i x)))
    (eq : ∀ x ∈ A.Ω, (ω x).2 = (model x 0 (a · x)).2) (c : ℂ) : Expands A (c • ω) (c • Δ) := by
  obtain ⟨K, compact, ne, mem⟩ := exists_dets A r.fit
  have u₁ e := (Derived.self (f := f)).vary e; have u₂ e f := (u₁ e).vary f
  have leaf {U} (v : Derived f U) (j) (b : K) := (h.flows fix v).leaf j b (ne b b.2)
  have size {U} (v : Derived f U) := q.size (fun i : ℕ × K => IsDifferentialOfDegree.id.hor (leaf v i.1 i.2)) (h.hasDecayingCoefs_rounded_extend fix r mod bdd v compact ne)
  have third := q.size (fun i => IsDifferentialOfDegree.id.hor (Submodule.smul_mem _ _ ?_)) (damped_remainder (O := rounded π) (U := W f) (fun j => (firm_rounded π j).fam) r.pos ne
    (L := (fun a : ℂ × ℂ => a.1 * a.2.exp) '' (K ×ˢ Metric.closedBall 0 1)) (fun b m h l => ⟨(b, h), ⟨m, by simpa⟩, rfl⟩) fun e f g => h.hasDecayingCoefs_rounded_extend fix r mod bdd ((u₂ e f).vary g)
      ((compact.prod (isCompact_closedBall ..)).image (by fun_prop)) (Set.forall_mem_image.2 fun a m => mul_ne_zero (ne _ m.1) (Complex.exp_ne_zero _)))
  swap
  · simp only [remainder, map_sub, map_add, map_sum, map_smul]
    exact sub_mem (sub_mem ((h.flows fix .self).leaf _ _ (mul_ne_zero (ne _ i.2.1.2) (Complex.exp_ne_zero _))) (leaf .self _ _))
      (add_mem (sum_mem fun e _ => Submodule.smul_mem _ _ (leaf (u₁ e) _ _)) (sum_mem fun e _ => sum_mem fun f _ => Submodule.smul_mem _ _ (leaf (u₂ e f) _ _)))
  obtain ⟨C, pC, c₁, c₂, c₃⟩ := ((eventually_gt_atTop 0).and ((eventually_all.2 fun e => size (u₁ e)).and
    ((eventually_all.2 fun e => eventually_all.2 fun f => size (u₂ e f)).and third))).exists
  refine (eventually_ge_atTop (‖c‖ * (2 * C))).mono fun B large t x beside => ?_
  obtain ⟨y, s, same, small, rated⟩ := q.label beside
  have m := mem beside same; have le := mul_le_of_le_one_right pC.le small.2
  choose b lb using fun e f => ((h.flows fix (u₂ e f)).exists_limit r).imp fun _ s => tendsto_of_short s y
  refine ⟨y, same, (hasTaylor (O := rounded π) (U := W f) (a := (cond · (a 0 y) (-a 1 y))) (b := (b · · y)) (ω := ω y) pC ?_ lb
    (fun h => lim _ (mul_ne_zero (ne _ m) h.exp_ne_zero) y) ?_ (fun e j => (c₁ e rated (j, ⟨_, m⟩)).of_le le) (fun e f j => (c₂ e f rated (j, ⟨_, m⟩)).of_le le)
    fun h l j => (c₃ rated (j, ⟨_, m⟩, ⟨h, l⟩)).of_le le).smul c large⟩
  · rintro (_ | _); exacts [by simpa [inputs] using (factor 1 y).neg, factor 0 y]
  have e₁ : b false true y = -a 2 y := tendsto_nhds_unique (lb _ _) (by simpa [inputs] using (factor 2 y).neg)
  have e₂ : b false true y = b true false y := tendsto_nhds_unique (lb _ _) (vary_swap (ne _ m) (W f) ▸ lb _ _)
  rw [eq y (beside.same r.fit same).mem]; simp [model, ← e₂, e₁]; module

theorem exists_rate {b} (z : b ≠ 0) : ∃ C > 0, ∀ {t x}, Beside A t x → ∃ y c, Same A.Γ x y ∧ c ≤ 1 ∧ Q c y ∧ Size (A.short y) (2 * (m + 1)) (Δ b y).1 (C * c) := by
  obtain ⟨K, compact, ne, mem⟩ := exists_dets A r.fit
  replace ne : ∀ c ∈ insert b K, c ≠ 0 := Set.forall_mem_insert.2 ⟨z, ne⟩
  obtain ⟨C, pC, size⟩ := ((eventually_gt_atTop 0).and (q.size (fun i : ℕ × ↥(insert b K) => IsDifferentialOfDegree.id.hor ((h.flows fix .self).leaf i.1 _ (ne _ i.2.2)))
    (h.hasDecayingCoefs_rounded_extend fix r mod bdd .self (compact.insert b) ne))).exists
  refine ⟨3 * C, by positivity, fun beside => ?_⟩
  obtain ⟨y, c, same, small, rated⟩ := q.label beside
  exact ⟨y, c, same, small.2, rated, Polar.size_limit (lim b z y) (fun j => (size rated (j, ⟨b, .inl rfl⟩)).sub (size rated (j, ⟨_, .inr (mem beside same)⟩)))
    (by nlinarith [small.1])⟩

end Ample

variable [Grand.Limit.Divisors P] (fit : Fit A y₀) (py : 0 < y₀) (even : IsUniform A) (ready : IsReady A N) (group : A.Γ = Polar.congruence _ N)
include fit even ready group

theorem eventually_tamed : ∀ᶠ a in atTop, ∀ {d ht f V U} {b : ℂ} (β : ContDiffBump b) (c : ℂ), IsModerate d ht → (∀ g, 0 < ht g) → Reduces A.Γ ht a → (∀ γ ∈ A.Γ, Fixes γ f) →
    Tamed ht f U → U ∈ round _ → Inside A y₀ V → Steady A V β → Approaches A V (m + 1) fun x => (β (detAt x) * c) • jetOf x U := by
  filter_upwards [eventually_round fit even ready group] with a green d ht f V U b β c mod pos red fix tamed rounded inside steady
  refine (green.filter_mono (show pure (ops (m + 2) : Set (FormOperator _)) ≤ _ by simp [enough]) (U := fun _ => (c / 2) • U) β mod pos red fix
    (fun B o M => (Submodule.smul_mem _ (c / 2) tamed.tame B o M).imp fun _ h _ => h ()) (fun _ => Submodule.smul_mem _ _ tamed.leaf)
    (fun _ γ z => by rw [map_smul, tamed.fixed z]) (fun _ => Submodule.smul_mem _ _ rounded) inside steady).congr fun x _ => ?_
  simp only [map_smul]
  rw [((Complex.hasSum_ofReal.2 hasSum_scale).smul_const _).tsum_eq]; push_cast; module

include py

set_option maxHeartbeats 400000 in
theorem exists_mild {L : Polar.Labels (m + 2) P} {M κ} (atlas : L.IsAtlas A M κ y₀) (fix : ∀ γ ∈ A.Γ, Fixes γ f) (mild : ResonantSeries.Mild A.Γ f) :
    ∃ ω Δ, (∃ e, IsShape y₀ A f ω e) ∧ Expands A ω Δ ∧ ∀ {V}, Inside A y₀ V → ∀ b ≠ 0, IsPart A V ω (Δ b) b := by
  obtain ⟨⟨u, half, mild⟩, o, ample⟩ := And.intro mild (eventually_ample m).exists
  obtain ⟨k, ⟨r, shape⟩, rates, green⟩ := (((ResonantSeries.eventually_affords atlas fit half).and (ResonantSeries.eventually_shape fit py)).and
    ((eventually_rates (d := 2 * (m + 1)) (ρ := (2 * (m + 1) + 1 : ℕ) + (2⁻¹ - u)) atlas fit even (by push_cast; linarith)).and (eventually_tamed fit even ready group))).exists
  obtain ⟨d, π, ht, mod, pos, bdd, red, serves⟩ := mild k o
  replace r := r pos red; have h := ample @serves
  obtain ⟨⟨Q, q⟩, C, w, a, tends⟩ := And.intro (rates r.pos red.polar) (h.exists_tends fix r mod bdd)
  obtain ⟨ω, e, eq, shape⟩ := shape mod pos bdd red fix r.ratio tends
  have fam j := (firm_rounded π j).fam; have flows := h.flows fix .self
  obtain ⟨v, lv⟩ := flows.exists_limit r
  choose! z lz using fun b (ne : b ≠ 0) => (flows.const ne).exists_limit r
  let Δ b x : Jet (m + 2) := (z b x, 0) - model x (v x) (a · x)
  have lim b ne x : Tendsto _ _ (𝓝 (Δ b x).1) := (tendsto_of_short (lz b ne) x).sub (tendsto_of_short lv x)
  have expands := h.expands fix r mod bdd q lim (fun i x => by simpa only [diag_apply (fam _)] using tendsto_of_short (tends.factor i) x) eq (2⁻¹ ^ (m + 1))
  refine ⟨_, _, ⟨e, shape⟩, expands, fun {V} inside b ne => ?_⟩
  obtain ⟨B, pB, size⟩ := h.exists_rate fix r mod bdd q lim ne
  refine ⟨fun x m => by simp [Δ, eq x m, model], fun β central steady => ?_, ⟨B, fun beside => ?_⟩, fun _ => expands.short ne, ?_, fun ε p => ?_⟩
  · have tamed j := have t := (firm_rounded π j).tamed .self mod bdd (flows.leaf j); (t.2 b ne).sub t.1
    simp only [Pi.smul_apply, smul_smul]
    refine approaches_of_short atlas even r.ratio (tamed · |>.leaf) (fun j γ m => (tamed j).fixed (fix γ m)) (fun x => ?_) central
      (fun j => green β _ mod pos red fix (tamed j) (sub_mem (rounded_round π j f ne) fun g => ?_) inside steady) fun p => ?_
    · rw [norm_mul, Complex.norm_of_nonneg β.nonneg, norm_pow]; exact (mul_le_of_le_one_left (by positivity) β.le_one).trans (pow_le_one₀ (by simp) (by norm_num))
    · by_cases z : (Matrix.of g).det = 0
      · exact ⟨0, by rintro x m rfl; cases m.2 z⟩
      exact (rounded_round π j f z g).imp fun c k x m e => by rw [← k x m e, dil_apply, dil_apply, diag_apply (fam j), ← e]; rfl
    have null {e D} (is : IsDifferentialOfDegree (e + 1) D) := (flows.const ne).null r is
    fin_cases p <;> [refine ((lz b ne).add ratio_pos lv.neg).congr fun j x => ?_; refine ((tends.jets 1).add ratio_pos (null .one)).neg.congr fun j x => ?_;
      refine ((tends.jets 2).add ratio_pos (null .two)).neg.congr fun j x => ?_; refine ((tends.jets 3).add ratio_pos (null .both)).neg.congr fun j x => ?_] <;>
      simp [Δ, part, partOp, model, d₂_d₁_apply, diag_apply (fam j)] <;> abel
  · obtain ⟨y, c, same, le, -, s⟩ := size beside
    exact ⟨y, same, size_half (m := m + 1) (s.of_le (mul_le_of_le_one_right pB.le le))⟩
  · exact ((continuousOn_flows flows r continuous_const (fun _ _ => ne) (fun _ _ => rfl) (tendsto_of_short (lz b ne))).sub
      (continuousOn_flows flows r Polar.continuous_det (fun _ => And.right) (fun j => diag_apply (fam j) _) (tendsto_of_short lv))).const_smul ((2⁻¹ : ℂ) ^ (m + 1))
  refine (q.modest _ (div_pos p pB)).imp fun R modest t x beside => ?_
  obtain ⟨y, c, same, -, rated, s⟩ := size beside
  exact ⟨y, same, (le_total _ c).imp (modest rated) fun l => size_half (m := m + 1) (s.of_le ((le_div_iff₀' pB).1 l))⟩

theorem exists_shifts {L : Polar.Labels (m + 2) P} {M κ μ} (atlas : L.IsAtlas A M κ y₀) (cusp : Exact.Cuspidal N μ f)
    (free : (∀ e k, Capelli.NonResonant (μ e) k) ∨ ResonantSeries.Mild (Polar.congruence _ N) f) :
    ∃ ω Δ, (∃ e, IsShape y₀ A f ω e) ∧ Expands A ω Δ ∧ ∀ {V}, Inside A y₀ V → ∀ b ≠ 0, IsPart A V ω (Δ b) b :=
  free.elim (exists_parts fit py even ready group cusp) fun mild => exists_mild fit py even ready group atlas (group ▸ cusp.fixes) (group ▸ mild)

end FormsAsCovers.Infinity.True.Single
