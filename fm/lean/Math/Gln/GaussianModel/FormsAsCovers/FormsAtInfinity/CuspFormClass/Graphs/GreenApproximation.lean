import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.Volume

namespace FormsAsCovers.Infinity.True.Single

open Filter Topology Matrix Metric Exact
open Polar hiding Bounds close_iff
open FormsAsCovers.Infinity.Norm (Setup Term jet Jet)
open Newton (Forms dom)
open Thom (scale)
open scoped ContDiff

variable {P J : Type} {Y : Tests.Space P} {n m N : ℕ} {F : Setup Y} (A : Norm.Atlas n F.toFibre) {δ y₀ : ℝ} {x : Point n} {D : P → ℝ} {v w : Point n → ExteriorFockSpace (Idx n)}
  {θ η : Point n → Jet n}

def Gone (U : Ultrafilter P) : Prop := A.Escapes F.z U ∧ ∃ c > 0, ∀ᶠ p in U, ∀ x ∈ A.Ω, A.At p x → c ≤ ‖yAt x‖

def IsNegligibleCoordinate (f : F.coords) : Prop := ∀ U, Gone A U → ∀ g, F.co (F.near F.z U) (g * f) = 0

def Approaches (D : P → ℝ) (m : ℕ) (θ : Point n → Jet n) : Prop := ∀ ε > 0, ∃ G : List (Term F m), (∀ a ∈ G, IsNegligibleCoordinate A a.f) ∧
  ∀ x ∈ A.points D, ∃ w, A.Presents x G w ∧ A.JetLE x m (θ x - jet w x) ε

def Steady (D : P → ℝ) (β : ℂ → ℝ) : Prop := ∀ x ∈ A.points D, ∀ᶠ z in 𝓝 (detAt x), β z = β (detAt x)

variable {A}

theorem limit_cut {β} (h : A.Limit D m θ) (s : ContDiff ℝ ∞ β) (le : ∀ z, |β z| ≤ 1) (steady : Steady A D β) : A.Limit D m fun x => (β (detAt x) : ℂ) • θ x := fun ε p => by
  obtain ⟨w, piece, close⟩ := h ε p
  refine ⟨fun x => (β (detAt x) : ℂ) • w x, ⟨(Complex.ofRealCLM.contDiff.comp (s.comp Newton.contDiff_detAt)).smul piece.1,
    ⟨fun c d e u v x s => ?_, fun x => ?_, fun x => ?_⟩, fun x s ne => by simp [piece.degree x s ne], fun γ k x => ?_,
    piece.compact.imp fun K => .imp_right (.imp_right fun r x ne => r x (right_ne_zero_of_smul ne))⟩, fun x mem => ?_⟩
  · simp only [Pi.smul_apply, mul_smul_comm, piece.leaf.1 c d e u v]; rfl
  iterate 2 simp only [map_smul, smul_comm _ (β _ : ℂ), ← Finset.smul_sum, piece.leaf.2, piece.leaf.3, smul_zero]
  · simp only [map_smul, piece.fixed γ k x, (Norm.Same.base (Γ := A.Γ) (x := x) (y := Norm.translate γ.1 x) ⟨γ, k, 1, 1, by simp, by simp [rescale]⟩).1]
  rw [Norm.jet_congr (w := (β (detAt x) : ℂ) • w) (((continuous_det.tendsto x).eventually (steady x mem)).mono fun _ e => by simp only [e, Pi.smul_apply]),
    Norm.jet_smul piece.1]
  exact ((close x mem).smul (β (detAt x))).congr (smul_sub ..).symm (mul_le_of_le_one_left p.le (by simpa using le _))

theorem smooth_of_presents {G : List (Term F m)} (h : A.Presents x G w) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ w y := by
  induction h with
  | zero => exact .of_forall fun _ => contDiffAt_const
  | term c h k => exact .of_forall fun _ => (((Norm.smooth h).smul (Norm.closed_hessProd k).1).const_smul c).contDiffAt
  | add _ _ a b => exact (a.and b).mono fun _ s => s.1.add s.2
  | congr _ e a => exact (a.and e.eventuallyEq_nhds).mono fun _ s => s.1.congr_of_eventuallyEq s.2.symm

theorem jet_plus (a : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ v y) (b : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ w y) : jet (v + w) x = jet v x + jet w x := by
  obtain ⟨v', s, e⟩ := exists_smooth a; obtain ⟨w', t, f⟩ := exists_smooth b
  rw [Norm.jet_congr e, Norm.jet_congr f, ← Norm.jet_add s t]; exact Norm.jet_congr (e.add f)

theorem approaches_of_limit (h : A.Limit D m θ) : Approaches A D m θ := fun ε p => by
  obtain ⟨w, piece, close⟩ := h ε p
  obtain ⟨G, vanish, present⟩ := piece.exists_green
  exact ⟨G, fun a m U gone g => by rw [Setup.co_congr (g := 0) ((vanish a m U gone.1).mono fun p e => by simp [e]), map_zero], fun x m => ⟨w, present x, close x m⟩⟩

namespace Approaches

theorem congr (h : Approaches A D m θ) (e : ∀ x ∈ A.points D, θ x = η x) : Approaches A D m η :=
  fun ε p => (h ε p).imp fun _ => .imp_right fun h x m => e x m ▸ h x m

theorem add (h : Approaches A D m θ) (k : Approaches A D m η) : Approaches A D m (θ + η) := fun ε p => by
  obtain ⟨G, d, h⟩ := h _ (half_pos p); obtain ⟨G', d', k⟩ := k _ (half_pos p)
  refine ⟨G ++ G', List.forall_mem_append.2 ⟨d, d'⟩, fun x m => ?_⟩
  obtain ⟨v, a, s⟩ := h x m; obtain ⟨w, b, t⟩ := k x m
  exact ⟨_, a.add b, (s.add t).congr (by rw [jet_plus (smooth_of_presents a) (smooth_of_presents b)]; exact add_sub_add_comm ..) (add_halves ε).le⟩

theorem series {θ : J → _} {c : J → ℝ} (h : ∀ j, Approaches A D m (θ j)) (sum : Summable c)
    (k : ∀ x ∈ A.points D, HasSum (θ · x) (η x) ∧ ∀ j, A.JetLE x m (θ j x) (c j)) : Approaches A D m η := fun ε p => by
  obtain ⟨s, lt⟩ := ((tendsto_tsum_compl_atTop_zero c).eventually_lt_const (half_pos p)).exists
  refine (Finset.sum_induction (s := s) θ (Approaches A D m) (fun _ _ => add) (fun ε p => ⟨[], nofun, fun x _ => ⟨0, .zero nofun, Norm.Atlas.jetLE_zero.congr (by simp) p.le⟩⟩)
    (fun j _ => h j) _ (half_pos p)).imp fun G => .imp_right fun a x mem => (a x mem).imp fun w => .imp_right fun close => ?_
  exact (Norm.Atlas.JetLE.add (length_sum (G := A.JetLE x m) (v := fun j : {j // j ∉ s} => θ j x) Norm.Atlas.jetLE_zero (fun a b => (a.add b).congr rfl) (fun t a => a.smul t)
    ((k x mem).2 ·.1) ((s.hasSum_iff_compl).1 (k x mem).1) (sum.subtype _).hasSum lt) close).congr (by simp) (add_halves ε).le

end Approaches

variable [NeZero n] [Grand.Limit.Divisors P] {L : Labels n P} {κ : L.Cell}

theorem vanishes_of_decays (tiny : Tiny n N δ) {B h S} (s : Sized B h) (r : Ready A F.z L N κ δ s.frame S) {f : F.coords} (fades : A.TendsToConstantAtEscape F.z f)
    (on : ∀ {p}, f.1 p ≠ 0 → ∃ x, L.HasLabelModulo N κ p x ∧ Close δ (s.frame.map x)) : IsNegligibleCoordinate A f := by
  rintro U ⟨escapes, c, pc, low⟩ g
  obtain ⟨t, lim, e⟩ := fades.co_mul le_rfl escapes g
  suffices t = 0 by rw [e, this, zero_smul]
  by_contra ne
  have dom {x} (cl : Close δ (s.frame.map x)) (one : ‖(s.frame.map x).2.1‖ = 1) : x ∈ dom n := by
    have u := (tiny.sized (near_of_close (close_iff.1 cl))).1
    rw [s.map, move_fst, mul_one, det_mul] at u
    exact ⟨fun z => by simp [move, z] at one, right_ne_zero_of_mul u.ne_zero⟩
  have ci := (contDiff_invar (n := n) (k := 0)).continuous
  have compact : IsCompact {x : Point n | Close δ x ∧ ‖x.2.1‖ = 1} := (isCompact_closedBall 0 (2 + |δ + ‖origin n‖|)).of_isClosed_subset
    ((isClosed_le (by fun_prop) continuous_const).and (isClosed_eq (by fun_prop) continuous_const)) fun x ⟨cl, one⟩ => by
      have g := norm_matrix.2 (tiny.sized (near_of_close (close_iff.1 cl))).2
      have u := (norm_sq_le x).trans ((norm_snd_le _).trans (norm_le_of_mem_closedBall (close_iff.1 cl)))
      have := abs_nonneg (δ + ‖origin n‖); have := le_abs_self (δ + ‖origin n‖)
      rw [one] at u
      exact mem_closedBall_zero_iff.2 (norm_prod_le_iff.2 ⟨g.trans (by linarith), norm_prod_le_iff.2 ⟨by linarith, by nlinarith⟩⟩)
  have : ∀ᶠ p in U, ∃ x, A.At p (s.frame.back x) ∧ (Close δ x ∧ ‖x.2.1‖ = 1) ∧ c ≤ ‖yAt (s.frame.back x)‖ := by
    filter_upwards [lim.eventually_ne ne, low] with p ne low
    obtain ⟨x, on, cl⟩ := on ne
    have hp : (s.frame.map x).2.1 ≠ 0 := fun z => on.ne (by rw [← s.frame.back_map x]; exact (congrArg (_ *ᵥ ·) z).trans (mulVec_zero _))
    have u : ‖(‖(s.frame.map x).2.1‖ : ℂ)⁻¹ * ‖(s.frame.map x).2.1‖‖ = 1 := by rw [inv_mul_cancel₀ (mod_cast norm_ne_zero_iff.2 hp), norm_one]
    refine ⟨rescale (‖(s.frame.map x).2.1‖ : ℂ)⁻¹ ‖(s.frame.map x).2.1‖ (s.frame.map x), ?_⟩
    rw [Frame.back, move_rescale, ← Frame.back, s.frame.back_map, close_iff, phase_invariant_invar _ _ u, r.labels]
    refine ⟨⟨x, on, _, _, u, rfl⟩, ⟨close_iff.1 cl, by simp [-Sized.map, rescale, norm_smul, hp]⟩, (low x (r.mem x cl on.ne fun z => ?_)
      (r.labels ▸ ⟨x, on, 1, 1, by simp, by simp [rescale]⟩)).trans (Norm.Same.base (Γ := A.Γ) ⟨1, one_mem _, _, _, u, by simp [Norm.translate]⟩).2.ge⟩
    exact (L.tame on.choose_spec.1).2.alpha_ne 1 one_ne_zero (by simp [alphaAt, z])
  obtain ⟨x, good⟩ := this.choice
  obtain ⟨y, m, conv⟩ := compact.ultrafilter_le_nhds' (U.map x) (good.mono fun _ g => g.2.1)
  replace conv : Tendsto (fun p => s.frame.back (x p)) U (𝓝 (s.frame.back y)) := ((moveContinuousLinearMap₂ _ _).continuous.tendsto y).comp conv
  rw [← s.frame.map_back y] at m
  generalize s.frame.back y = y at m conv
  have d := dom m.1 m.2
  have cont : ContinuousAt yAt y := (Continuous.dotProduct (by fun_prop) ((Continuous.matrix_adjugate (A := fun x : Point n => .of x.1) continuous_fst).matrix_mulVec
    continuous_snd.fst)).continuousAt.div continuous_det.continuousAt d.2
  exact escapes.2 y (r.mem y m.1 d.1 fun z => (ge_of_tendsto (cont.tendsto.comp conv).norm (good.mono fun _ g => g.2.2)).not_gt (by simpa [yAt, z]))
    fun O o => (good.and (conv o)).mono fun _ g => ⟨_, g.2, g.1.1⟩

theorem exists_term (tiny : Tiny n N δ) (pos : 0 < δ) {C S : ℕ} {B h K a} (two : 2 ≤ B) (s : Sized B h) (r : Ready A F.z L N κ δ s.frame (B ^ S)) (k : 0 < K)
    (bit : Bit N δ h B K C a) (t : ℂ) : ∃ τ : Term F (m + 1), IsNegligibleCoordinate A τ.f ∧ ∀ x ∈ A.points F.z, A.Presents x [τ] (volume (m + 1) t fun x => a x * tips pos N h x) := by
  obtain ⟨E, mild⟩ := exists_mild_mul_tip tiny pos C
  replace mild := mild B two s k bit
  set f := fun v => a (move h⁻¹ 1 (bare v)) * tip pos v
  have sub : f.support ⊆ closedBall (origin n) (δ / 4) := fun _ ne => dist_origin_le_of_cutoff_ne_zero (right_ne_zero_of_mul ne)
  have sm : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.2 fun v => (mild v).1.self_of_nhds
  obtain ⟨φ, lift, -⟩ := r.exists_coord pos (one_le_pow₀ (by linarith)) (by positivity) mild sub
  obtain ⟨σ, dσ, eσ⟩ := r.period
  have eq {x γ} (m : γ ∈ congruence n N) (l : dist (move h γ.1 x).1 unit ≤ δ) : a x * tips pos N h x = f (invar (move h γ.1 x)) := by
    rw [tiny.tips_eq pos m l, ← bit.fixed m x]
    exact congrArg (· * _) (bit.label (show 1 * of x.1 * γ.1 = h⁻¹ * (h * of x.1 * γ.1) * 1 by
      rw [mul_one, one_mul, mul_assoc, nonsing_inv_mul_cancel_left _ _ s.1]))
  have ph : IsUnitScalingInvariant fun x => a x * tips pos N h x := fun c d e x => congrArg₂ (· * ·) (bit.label rfl) (phase_invariant_tips c d e x)
  have on {p x γ} (a : A.At p x) (m : γ ∈ congruence n N) (c : Close δ (move h γ.1 x)) : σ p = period L p ∧ φ.1 p = f (invar (move h γ.1 x)) := by
    obtain ⟨y, on, c', d, one, e⟩ := (r.labels ▸ a).same (by have := r.three; omega) (y := move 1 γ.1 x) ⟨γ, m, 1, 1, by simp, by simp [rescale, translate_eq]⟩
    have e : invar (s.frame.map y) = invar (move h γ.1 x) := by rw [← phase_invariant_invar c' d one, s.map, ← move_rescale, ← e, move_move, mul_one, mul_one]
    rw [close_iff, ← e, ← close_iff] at c
    exact ⟨eσ p y on c, e ▸ lift.eq on c⟩
  have val {p x} (at' : A.At p x) : φ.1 p = a x * tips pos N h x := by
    by_cases e : ∃ γ ∈ congruence n N, Close δ (move h γ.1 x)
    · obtain ⟨γ, m, c⟩ := e
      rw [(on at' m c).2, eq m (near_of_close (close_iff.1 c))]
    rw [show tips pos N h x = 0 from by_contra fun ne => e ((exists_of_spread ne).imp fun γ m => ⟨m.1, close_iff.2 (by linarith [dist_origin_le_of_cutoff_ne_zero m.2])⟩), mul_zero]
    by_contra ne
    obtain ⟨y, on, c⟩ := lift.zero ne
    obtain ⟨γ, m, c', d, one, rfl⟩ := (r.labels ▸ at').unique r.three (y := y) ⟨y, on, 1, 1, by simp, by simp [rescale]⟩
    rw [close_iff, s.map, move_rescale, phase_invariant_invar _ _ one, translate_eq, move_move, mul_one, mul_one] at c
    exact e ⟨γ, m, close_iff.2 c⟩
  let τ : Term F (m + 1) := ⟨t.re • φ, fun _ => ⟨σ, _, by positivity, dσ⟩⟩
  refine ⟨τ, vanishes_of_decays tiny s r ?_ fun ne => lift.zero (right_ne_zero_of_mul ne), fun x mem => ?_⟩
  · refine fades r.convex r.z r.labels pos r.cuts r.calm r.mem (f := fun v => t.re * f v) (fun _ ne => sub (right_ne_zero_of_mul ne))
      (c := fun g => t.re * f (fun a => g a.1 a.2, 0)) (contDiff_const.mul ((sm.of_le (by norm_cast)).comp (by fun_prop))) ?_
      ⟨fun on c => congrArg (t.re * ·) (lift.eq on c), fun ne => lift.zero (right_ne_zero_of_mul ne)⟩ F.z
    have e := (bump pos (0 : Fin n × Fin n → Fin n × Fin n → ℂ)).eventuallyEq_one
    filter_upwards [e]
    rintro _ one x rfl
    simp only [f, tip, one, e.self_of_nhds]; rfl
  have both : (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (fun x => a x * tips pos N h x) y) ∧
      ((fun x => a x * tips pos N h x) =ᶠ[𝓝 x] 0 ∨ ∀ᶠ y in 𝓝 x, ∀ p, A.At p y → σ p = period L p) := by
    by_cases e : ∃ γ ∈ congruence n N, dist (move h γ.1 x).1 unit < δ
    · obtain ⟨γ, m, l⟩ := e
      have e : (fun x => a x * tips pos N h x) =ᶠ[𝓝 x] _ := (eventually_dist l).mono fun _ => eq m
      have c : ContDiff ℝ ∞ fun y => invar (move h γ.1 y) := contDiff_invar.comp ((moveContinuousLinearMap₂ h γ.1).restrictScalars ℝ).contDiff
      have d := (c.continuous.dist (continuous_const (y := origin n))).tendsto x
      refine ⟨e.eventuallyEq_nhds.mono fun _ => (sm.comp c).contDiffAt.congr_of_eventuallyEq,
        (le_or_gt δ (dist (invar (move h γ.1 x)) (origin n))).imp (fun l => ?_) fun l => (d.eventually_le_const l).mono fun y l p a => (on a m (close_iff.2 l)).1⟩
      exact e.trans ((d.eventually_const_lt (show δ / 4 < _ by linarith)).mono fun y l => by_contra fun ne => l.not_ge (sub ne))
    have z : (fun x => a x * tips pos N h x) =ᶠ[𝓝 x] 0 := (eventually_ball s.1 (A.ne mem.1).2.2.isUnit (show δ / 8 < δ by linarith)).mono fun y l =>
      by_contra fun ne => e ((bit.support (left_ne_zero_of_mul ne)).imp fun γ m => ⟨m.1, l _ m.2⟩)
    exact ⟨(Mild.zero z le_rfl).1, .inl z⟩
  exact presents_volume r.convex r.z r.labels mem.1 (r.lifts x mem).1 (r.lifts x mem).2 ph both.1 (fun p y a => congrArg (t.re * ·) (val a)) both.2 _

theorem approaches_bit (fit : Fit A y₀) (group : A.Γ = congruence n N) (tiny : Tiny n N δ) (pos : 0 < δ) {C S : ℕ} {B h K a} (two : 2 ≤ B) (s : Sized B h)
    (r : Ready A F.z L N κ δ s.frame (B ^ S)) (inside : Thom.Inside A y₀ D) (k : 0 < K) (bit : Bit N δ h B K C a) {t : ℂ} (le : ‖t‖ ≤ 1) :
    Approaches A D (m + 1) (jet (volume (m + 1) t fun x => a x * cutoff x)) := by
  obtain ⟨τ, dies, tip⟩ := exists_term (m := m) tiny pos two s r k bit t
  obtain ⟨R, c, rest⟩ := spotted_rest group tiny pos two s bit
  replace tip (x) (m : x ∈ A.points D) := tip x ⟨m.1, closure_mono (s := {x | ∃ p, 0 < D p ∧ A.At p x})
    (by rintro _ ⟨p, -, a⟩; exact ⟨p, r.z ▸ (r.labels ▸ a).choose_spec.1.pos, a⟩) m.2⟩
  refine (Approaches.add (θ := jet (volume (m + 1) t fun x => a x * tips pos N h x)) (fun ε p => ⟨[τ], by simpa, fun x m => ⟨_, tip x m,
    Norm.Atlas.jetLE_zero.congr (sub_self _) p.le⟩⟩) (approaches_of_limit (rest.limit fit inside le))).congr fun x m => ?_
  rw [Pi.add_apply, ← jet_plus (smooth_of_presents (tip x m)) (eventually_of_mem (A.isOpen.mem_nhds m.1) fun _ => rest.contDiffAt)]
  congr 1; ext1 y; simp only [Pi.add_apply, volume, ← add_smul]; congr 1; push_cast; ring

set_option maxHeartbeats 800000 in
theorem approaches_harmonic {A : Norm.Atlas (m + 2) F.toFibre} {L : Labels (m + 2) P} {κ h ψ C Q} {S : ℕ} (fit : Fit A y₀) (u : IsUniform A) (group : A.Γ = congruence _ N)
    (tiny : Tiny (m + 2) N δ) (pos : 0 < δ) (p : Partition (n := m + 2) N δ h ψ C Q) (ready : ∀ i : ℕ, Ready A F.z L N κ δ (p.sized i).frame ((i + 2) ^ S)) :
    ∃ a, ∀ {D K} {U : ℕ → Forms (m + 2)} {β : ℂ → ℝ}, Thom.Inside A y₀ D → Steady A D β → 0 < K →
    (∀ j, Falls N a K fun x => β (detAt x) * (coef (U j) x).re) → (∀ j, Falls N a K fun x => β (detAt x) * (coef (U j) x).im) →
    ∀ w : _ → Jet _, (∀ x ∈ dom _, HasSum (fun j => Thom.jetOf x ((scale j : ℂ) • Thom.harmonic (U j))) (w x)) →
      Approaches A D (m + 1) fun x => (β (detAt x) : ℂ) • w x := by
  obtain ⟨E, bit⟩ := p.exists_bit
  obtain ⟨e, size⟩ := jetLE_bit fit u group tiny pos (m + 1) E
  refine ⟨Q * (e + 2), fun {D K U β} ins one k re im w sum => ?_⟩
  have each {c} (f : Falls N (Q * (e + 2)) K c) (i j : ℕ) (t : ℂ) (le : ‖t‖ ≤ 1) : letI v := volume (m + 1) t fun x => scale j * (c x * ψ i x) * cutoff x
      Approaches A D (m + 1) (jet v) ∧ ∀ x ∈ A.Ω, ContDiffAt ℝ ∞ v x ∧ A.JetLE x (m + 1) (jet v x) ((((i : ℝ) + 2) ^ 2)⁻¹ * scale j * K) := by
    have s := Thom.scale_pos j
    have two : (2 : ℝ) ≤ i + 2 := by simp
    have b := bit f k.le _ s.le i
    exact ⟨approaches_bit fit group tiny pos two _ (ready i) ins (by positivity) b le, fun x m =>
      (size _ two (p.sized i) (by positivity) b t le x m).imp_right (·.congr rfl (le_of_eq (by field_simp; ring)))⟩
  have all (a : ℕ × ℕ) : letI v x := jet (fun y => (ψ a.1 y : ℂ) • ((β (detAt x) : ℂ) • (scale a.2 : ℂ) • Thom.harmonic (U a.2)) y) x
      Approaches A D (m + 1) v ∧ ∀ x ∈ A.points D, A.JetLE x (m + 1) (v x) ((((a.1 : ℝ) + 2) ^ 2)⁻¹ * scale a.2 * (2 * K)) := by
    obtain ⟨r, s⟩ := each (re a.2) a.1 a.2 1 (by simp)
    obtain ⟨i, t⟩ := each (im a.2) a.1 a.2 .I (by simp)
    have eq (x) (mem : x ∈ A.points D) := (jet_plus (eventually_of_mem (A.isOpen.mem_nhds mem.1) (s · · |>.1)) (eventually_of_mem (A.isOpen.mem_nhds mem.1)
        (t · · |>.1))).symm.trans <| Norm.jet_congr (w := fun y => (ψ a.1 y : ℂ) • ((β (detAt x) : ℂ) • (scale a.2 : ℂ) • Thom.harmonic (U a.2)) y) <| by
      filter_upwards [(continuous_det.tendsto x).eventually (one x mem)] with y e
      simp only [Pi.add_apply, volume, e, Thom.harmonic, Newton.Forms.smul_apply, Newton.mul_apply, smul_smul, ← add_smul]
      congr 1
      change _ = _ * (_ * (cutoff y * coef (U a.2) y))
      conv_rhs => rw [← Complex.re_add_im (coef _ y)]
      push_cast; ring
    exact ⟨(r.add i).congr eq, fun x m => ((s x m.1).2.add (t x m.1).2).congr (eq x m).symm (by linarith)⟩
  refine .series (all · |>.1) ((summable_two.mul_of_nonneg Thom.hasSum_scale.summable (fun _ => by simp only [Pi.zero_apply]; positivity)
    fun j => (Thom.scale_pos j).le).mul_right (2 * K)) fun x mem => ⟨?_, fun a => (all a).2 x mem⟩
  have hx : x ∈ dom _ := ⟨(A.ne mem.1).1, (A.ne mem.1).2.2⟩
  obtain ⟨R, two, s⟩ := exists_sized (h := Matrix.of x.1) hx.2.isUnit
  obtain ⟨I, -, late⟩ := p.late R two x 1 (one_mem _) (by simpa)
  refine hasSum_jets (ψ := fun i y => (ψ i y : ℂ)) (u := fun j => ⇑((β (detAt x) : ℂ) • (scale j : ℂ) • Thom.harmonic (U j))) (I := I) (fun i => ?_)
    (fun j => eventually_of_mem (Newton.isOpen_dom.mem_nhds hx) (Newton.Forms.smooth _)) (late.mono fun _ e => mod_cast e) 
    (by simpa only [Thom.jet_eq hx, (Thom.jetOf x).map_smul (β _ : ℂ)] using (sum x hx).const_smul (β (detAt x) : ℂ))
  exact ((p.bit i).mild (max (i + 2) (max ‖x‖ R)) (le_max_left ..) x (by simp) (s.mono (by simp))).1.mono fun y s => Complex.ofRealCLM.contDiff.comp_contDiffAt y s

end FormsAsCovers.Infinity.True.Single
