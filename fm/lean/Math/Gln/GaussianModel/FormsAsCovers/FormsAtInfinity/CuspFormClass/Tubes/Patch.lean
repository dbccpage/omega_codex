import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Tubes.PatchRadii
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.Main

namespace FormsAsCovers.Infinity.True.Tubes

open Filter Topology Patch
open Real (exp exp_le_one_iff exp_le_exp exp_add exp_nat_mul exp_pos)
open Polar (toReal move complex pol)
open Exact (Sized)
open Tests.Flat (Label std)
open Tests.Global (columns)
open Near.Arch (Around HasForm Patches)
open Matrix (of)

variable {n k N : ℕ} (K : Complexify n k) {P : Type} {Y : Tests.Space P} {F : Norm.Setup Y}

structure OnTube (ε C l m : ℝ) (g : Label n) (x : Point k) : Prop where
  small : gap K x ≤ ε
  label : g = columns (toReal K (of x.1))
  deep : 0 < l
  pos : 0 < radius K x
  le : radius K x ≤ C * exp (-l)
  ge : 0 < m → exp (-2 * l) ≤ C * radius K x

structure IsPatch (A : Norm.Atlas k F.toFibre) (J : Basis k → Prop) (a : Matrix (Fin k) (Fin k) ℂ) (ε δ C : ℝ) (W e m : P → ℝ) (g : P → Label n)
    (Θ : Tests.Poly P) : Prop where
  nonneg (p) : 0 ≤ e p
  pos {p y} : A.At p y → 0 < F.z p
  on {p y} : A.At p y → 0 < e p → ∃ γ, J γ ∧ OnTube K ε C (W p / F.z p) (m p) (g p) (move a (complex γ.1) y)
  label {p γ} : 0 < F.z p → 0 < e p → J γ → ∃ y, A.At p y ∧ OnTube K ε C (W p / F.z p) (m p) (g p) (move a (complex γ.1) y)
  core {p y γ} : A.At p y → J γ → gap K (move a (complex γ.1) y) ≤ δ → C * radius K (move a (complex γ.1) y) ≤ exp (-2 * (W p / F.z p)) → W p ≤ e p
  form {x γ} : x ∈ A.Ω → J γ → gap K (move a (complex γ.1) x) ≤ ε → ∀ c : ℂ, HasForm A x (k - 1) (c.re • Θ) (c • thomForm x)

def IsSmall (ε y₀ : ℝ) : Prop := n * ε ≤ 10⁻¹ ∧ ∀ x, gap K x ≤ ε → ‖yAt x‖ < y₀

variable {K} {A : Norm.Atlas k F.toFibre} {J : Basis k → Prop} {a : Matrix (Fin k) (Fin k) ℂ} {ε δ C y₀ η r : ℝ} {τ V W e m : P → ℝ} {g : P → Label n}
  {Θ : Tests.Poly P} {x : Point k} {γ : Basis k} {U : Ultrafilter P}

theorem OnTube.rescale {l m g} (h : OnTube K ε C l m g x) {c d : ℂ} (one : ‖c * d‖ = 1) : OnTube K ε C l m g (rescale c d x) :=
  have e := (phase_invariant_radius K c d one x).symm
  ⟨(phase_invariant_gap K c d one x).trans_le h.1, h.2, h.3, e ▸ h.4, e ▸ h.5, e ▸ h.6⟩

theorem IsSmall.drift (s : IsSmall K ε y₀) (h : gap K x ≤ ε) : drift K x ≤ 5⁻¹ := ((drift_le K h).trans s.1).trans (by norm_num)

theorem late {f : ℝ → ℝ} (h : ∃ C : ℕ, ∀ R ≥ 2, f R ≤ R ^ C) : ∀ᶠ C : ℕ in atTop, ∀ R ≥ 2, f R ≤ R ^ C :=
  let ⟨C, h⟩ := h; (eventually_ge_atTop C).mono fun _ l R two => (h R two).trans (pow_le_pow_right₀ (one_le_two.trans two) l)

variable [NeZero n]

namespace IsPatch

variable (h : IsPatch K A J a ε δ C W e m g Θ) (small : IsSmall K ε y₀) (unit : IsUnit a.det)
include h small unit

theorem covers_zero {π : Patches P} {i} (ee : π.e i = e) (mem : x ∈ A.Ω) (far : ∀ γ, J γ → ¬drift K (move a (complex γ.1) x) < 5⁻¹) (B) : Covers A V W π B x i 0 := by
  have off : Around A x fun p _ => π.e i p = 0 := (eventually_basis K unit (A.ne mem).2.2).mono fun y near p l => ee ▸ (h.nonneg p).eq_of_not_lt' fun q =>
    let ⟨γ, j, on⟩ := h.on l q; far γ j (near _ ((drift_le K on.small).trans small.1))
  exact ⟨by simp, contDiff_const, fun b _ _ => by have := b.two; simp; positivity, off.mono fun _ h p l q => absurd (h p l) q.ne',
    fun _ => .of_forall (by simp), .inl (off.mono fun _ h p l _ => h p l)⟩

variable (dom : A.Ω = Polar.domain k y₀) (slender : IsSlender A.At F.z τ V W y₀ η) (j : J γ)
include dom slender j

theorem exists_compact (pr : 0 < r) : ∃ S ⊆ A.Ω, IsCompact S ∧ ∀ p, 0 < F.z p → 0 < e p → ∃ y, A.At p y ∧
    OnTube K ε C (W p / F.z p) (m p) (g p) (move a (complex γ.1) y) ∧ (r ≤ radius K (move a (complex γ.1) y) → y ∈ S) := by
  have u := isUnit_complex γ.isUnit
  have c := ((isCompact_gap K ε).image (continuous_move (a := a⁻¹) (γ := (complex γ.1)⁻¹))).inter_right
    (t := {y | gap K (move a (complex γ.1) y) ≤ ε ∧ r ≤ radius K (move a (complex γ.1) y)})
    (.and (isClosed_le (by fun_prop) continuous_const) (isClosed_le continuous_const (by fun_prop)))
  refine ⟨_, ?inside, c.of_isClosed_subset (ContinuousOn.preimage_isClosed_of_isClosed (f := (‖yAt ·‖))
    (fun y m => (continuousAt_y (det_ne K (small.drift m.2.1))).norm.continuousWithinAt) c.isClosed (isClosed_Iic (a := y₀ / 2))) Set.inter_subset_left, fun p z q => ?_⟩
  case inside => exact fun y ⟨⟨_, l, q⟩, _⟩ => dom ▸ ⟨fun z => pr.not_ge (by simpa [radius, move, z] using q), fun z => pr.not_ge (by simpa [radius, move, z] using q),
      det_ne K (small.drift l), y_move unit u ▸ small.2 _ l⟩
  obtain ⟨y, l, on⟩ := h.label z q j
  have ne := right_ne_zero_of_mul on.pos.ne'
  have one : ‖(‖rightMap K (move a (complex γ.1) y).2.1‖ : ℂ)⁻¹ * ‖rightMap K (move a (complex γ.1) y).2.1‖‖ = 1 := by
    rw [inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 ne), norm_one]
  have on := on.rescale one
  have l := A.same l ⟨1, one_mem _, _, _, one, congrArg _ (show _ = y by simp [Norm.translate])⟩
  rw [← Polar.move_rescale] at on
  refine ⟨_, l, on, fun q => ⟨⟨⟨_, ⟨?_, on.small⟩, ?_⟩, on.small, q⟩, ?_⟩⟩
  · rw [Polar.move_rescale]; simpa [Infinity.rescale, norm_smul] using one
  · rw [Polar.move_move, a.nonsing_inv_mul unit, Matrix.mul_nonsing_inv _ u]; generalize Infinity.rescale _ _ y = y; simp [move]
  have lt := y_move unit u ▸ small.2 _ on.small
  exact (slender.wide.choose_spec p _ l (det_ne K (small.drift on.small)) lt ((div_pos_iff_of_pos_right z).1 on.deep)).2.1.trans
    (mul_le_of_le_one_right (half_pos ((norm_nonneg _).trans_lt lt)).le (exp_le_one_iff.2 (by linarith [on.deep])))

theorem escape (dV : V ∈ Y.Div) (dW : W ∈ Y.Div) (fin : Near.Arch.IsFinite F W U) (on : ∀ᶠ p in U, F.z p ≤ 2 * V p) (esc : A.Escapes V U) :
    ∀ᶠ p in F.near F.z U, e p = 0 := by
  obtain ⟨⟨z, l, top⟩, ⟨c, near⟩, ⟨B, comp⟩, R, two, s⟩ := And.intro fin (And.intro slender.near (And.intro (exists_compare K) (Exact.exists_sized unit)))
  obtain ⟨S, sub, compact, label⟩ := h.exists_compact small unit dom slender j (r := exp (-4 * (l + 1) - c) / ((k + 1) * R ^ B)) (by positivity)
  have none : ∀ᶠ p in F.near F.z U, ∀ y ∈ S, ¬A.At p y := compact.induction_on (by simp) (fun _ _ s h => h.mono fun _ h y m => h y (s m))
    (fun _ _ a b => (a.and b).mono fun _ h y m => m.elim (h.1 y) (h.2 y)) fun x mem => by
      obtain ⟨O, o, ext⟩ := A.extend (sub mem) univ_mem
      obtain ⟨f, good, one, -⟩ := ext 1
      obtain ⟨_, zero, eq⟩ := good.exists_coord
      exact ⟨O, mem_nhdsWithin_of_mem_nhds o, (zero U ⟨z, esc.2⟩).mono fun p z y m l => one_ne_zero (((eq p y l).trans (one m)).symm.trans z)⟩
  have dz := F.dom.div
  have band : ∀ᶠ p in F.near F.z U, 0 < F.z p ∧ 0 < V p ∧ W p / F.z p ≤ l + 1 := ⟨((2 : ℝ) • V) ⊓ ((l + 1 : ℝ) • F.z - W), by divisor,
    (on.and top).mono fun p h => le_min h.1 (by dsimp; linarith), fun p z _ q => by
      obtain ⟨a, b⟩ := lt_min_iff.1 q; exact ⟨z, by simpa using a, (div_le_iff₀ z).2 (sub_pos.1 b).le⟩⟩
  filter_upwards [none, band] with p none ⟨z, pV, top⟩
  refine (h.nonneg p).eq_of_not_lt' fun q => ?_
  obtain ⟨y, lab, on, mem⟩ := label p z q
  have u := isUnit_complex γ.isUnit; have d := small.drift on.small; have := on.pos
  refine none y (mem ((div_le_iff₀' (by positivity)).2 ((exp_le_exp.2 (by linarith)).trans ((near p y lab (det_ne K d) (y_move unit u ▸ small.2 _ on.small) pV).2.trans ?_)))) lab
  grw [Thom.yAt_le, (comp R two _ _ y s u d).1.ge, ← mul_assoc]; gcongr; simp

theorem edge (pC : 0 < C) : ∃ B : ℝ, ∀ (U : Ultrafilter P) (l : ℕ), (∀ᶠ p in U, 0 < F.z p ∧ 0 < min (e p) (m p) ∧ l * F.z p < W p ∧ W p ≤ (l + 1) * F.z p) →
    ∃ x ∈ A.Ω, A.Converges U x ∧ HasForm A x (k - 1) Θ (thomForm x) ∧ exp (-2 * l) ≤ B * Thom.rho x ∧
      Thom.rho x ≤ B * exp (-l) ∧ ‖x.2.1‖ = 1 ∧ ‖x.1‖ ≤ B ∧ ∀ a b, ‖(of x.1)⁻¹ a b‖ ≤ B := by
  have u := isUnit_complex γ.isUnit
  obtain ⟨⟨c, comp⟩, ⟨R, two, s⟩, T, _, t⟩ := And.intro (exists_compare K) (And.intro (Exact.exists_sized unit) (Exact.exists_sized u))
  obtain ⟨B, B₁, B₂, B₃⟩ := ((eventually_ge_atTop (exp 2 * (C * R ^ c))).and ((eventually_ge_atTop (R ^ c * C)).and (eventually_ge_atTop (k * (R ^ c * T))))).exists
  have pB : 0 ≤ B := B₂.trans' (by positivity)
  refine ⟨B, fun U l on => ?_⟩
  obtain ⟨S, sub, compact, label⟩ := h.exists_compact small unit dom slender j (r := exp (-2 * (l + 1)) / C) (by positivity)
  have compact := compact.inter_right (t := {y | gap K (move a (complex γ.1) y) ≤ ε ∧ radius K (move a (complex γ.1) y) ∈ Set.Icc (exp (-2 * (l + 1)) / C) (C * exp (-l))})
    (.and (isClosed_le (by fun_prop) continuous_const) (isClosed_Icc.preimage (f := fun y => radius K (move a (complex γ.1) y)) (by fun_prop)))
  choose! y lab tube mem using label
  obtain ⟨x, ⟨mem, near, lo, up⟩, lim⟩ := compact.ultrafilter_le_nhds' (U.map y) <| on.mono fun p ⟨z, q, a, b⟩ => by
    obtain ⟨q, r⟩ := lt_min_iff.1 q
    have lo := (div_le_iff₀' pC).2 ((exp_le_exp (x := -2 * (l + 1)).2 (by linarith [(div_le_iff₀ z).2 b])).trans ((tube p z q).ge r))
    exact ⟨mem p z q lo, (tube p z q).small, lo, (tube p z q).le.trans (by grw [← (lt_div_iff₀ z).2 a])⟩
  obtain ⟨x, mem, conv, one, near, lo, up⟩ : ∃ x ∈ A.Ω, A.Converges U x ∧ ‖x.2.1‖ = 1 ∧ gap K (move a (complex γ.1) x) ≤ ε ∧
      radius K (move a (complex γ.1) x) ∈ Set.Icc (exp (-2 * (l + 1)) / C) (C * exp (-l)) := by
    have one : ‖(‖x.2.1‖ : ℂ)⁻¹ * ‖x.2.1‖‖ = 1 := by simp [(A.ne (sub mem)).1]
    have gen := Generic.rescale (A.ne (sub mem)) one
    rw [← phase_invariant_gap K _ _ one, ← Polar.move_rescale] at near
    rw [← phase_invariant_radius K _ _ one, ← Polar.move_rescale] at lo up
    exact ⟨_, dom ▸ ⟨gen.1, gen.2.1, gen.2.2, y_move unit u ▸ small.2 _ near⟩,
      fun N o => (on.and (lim (Continuous.tendsto (f := rescale _ _) (by unfold rescale; fun_prop) x o))).mono fun p q =>
        ⟨_, q.2, A.same (lab p q.1.1 (lt_min_iff.1 q.1.2.1).1) ⟨1, one_mem _, _, _, one, by simp [Norm.translate]⟩⟩, by simpa [rescale, norm_smul] using one, near, lo, up⟩
  obtain ⟨alike, sized⟩ := comp R two _ _ x s u (small.drift near)
  have sized := (sized.mul t.inv).mono B₃
  rw [Matrix.mul_nonsing_inv_cancel_right _ _ u] at sized
  have := alike.1.2.2
  have form : HasForm A x (k - 1) Θ (thomForm x) := by simpa using h.form mem j near 1
  have top : Thom.rho x ≤ B * exp (-l) := by grw [alike.ge, up, ← mul_assoc, B₂]
  have bound : ‖x.1‖ ≤ B := (pi_norm_le_iff_of_nonneg pB).2 fun i => (pi_norm_le_iff_of_nonneg pB).2 (sized.le i)
  have := sized.ge
  suffices exp (-2 * l) ≤ B * Thom.rho x from ⟨x, mem, by and_intros <;> assumption⟩
  grw [← B₁, mul_assoc, mul_assoc, ← alike.le, ← (div_le_iff₀' pC).1 lo, ← exp_add]; exact exp_le_exp.2 (by linarith)

end IsPatch

theorem eventually_covers (small : IsSmall K ε y₀) (dom : A.Ω = Polar.domain k y₀) (group : A.Γ = Polar.congruence k N) (three : 3 ≤ N)
    (slender : IsSlender A.At F.z τ V W y₀ η) (pC : 0 < C) (pδ : 0 < δ) (one : y₀ ≤ 2) {s : ℕ} (ne : s ≠ 0) :
    ∀ᶠ B in atTop, ∀ {π : Patches P} {i : ℕ} {J a m g w x γ}, IsPatch K A J a ε δ C W (π.e i) m g (π.Θ i) → Sized ((i + 2) ^ s) a → (∀ p, π.w i p = w (g p)) →
      Near.Copy.IsGentle w 1 → (∀ y, w y ≠ 0 → n * dist y std ≤ δ) → x ∈ A.Ω → J γ → drift K (move a (complex γ.1) x) < 5⁻¹ →
        Covers A V W π B x i (w ∘ label K a (complex γ.1)) := by
  obtain ⟨⟨c, comp⟩, ⟨d, second⟩, ⟨T, reduce⟩, L, near⟩ := And.intro (exists_compare K) (And.intro (exists_two K) (And.intro (exists_reduce k three) slender.near))
  filter_upwards [late (pol fun R => (R ^ s + (R ^ s) ^ c + R) ^ d), late (pol fun R => (C + δ⁻¹) * (R ^ s) ^ c + 1),
    late (pol fun R => ((R ^ s) ^ c) ^ 4 * (C ^ 4 * exp L)), late (pol fun R => k * ((R ^ s) ^ c * T))] with B B₁ B₂ B₃ B₄ π i J a m g w x γ h sized ew gentle supp mem j lt
  have two : (2 : ℝ) ≤ i + 2 := by simp
  obtain ⟨alike, moved⟩ := comp _ (two.trans (le_self_pow₀ (by linarith) ne)) a _ x sized (isUnit_complex γ.isUnit) lt.le
  have cy := (continuousAt_y (A.ne mem).2.2).norm
  have tube : Around A x fun p y => 0 < π.e i p → OnTube K ε C (W p / F.z p) (m p) (g p) (move a (complex γ.1) y) :=
    (eventually_basis K sized.unit (A.ne mem).2.2).mono fun y near p l q =>
      let ⟨δ, _, on⟩ := h.on l q; basis_unique K (near _ ((drift_le K on.small).trans small.1)).le lt.le ▸ on
  have inside : ∀ᶠ y in 𝓝 x, y ∈ Polar.domain k y₀ := dom ▸ A.isOpen.mem_nhds mem
  have pos := Generic.rho_pos (A.ne mem); have := alike.1.2.1
  refine ⟨gentle.abs_le _, gentle.smooth.comp (ContinuousLinearMap.contDiff _), fun {R} b r l => ?_,
    tube.mono fun y t p l q => (ew p).trans (congrArg w (t p l q).label), fun core => ?_, or_iff_not_imp_left.2 fun active => ?_⟩
  · have := b.two
    obtain ⟨X, e, u, v⟩ : ∃ X, (i + 2) * R = X ∧ i + 2 ≤ X ∧ R ≤ X := ⟨_, rfl, by nlinarith, by nlinarith⟩
    have p₁ : 0 ≤ X ^ s := pow_nonneg (by linarith) _
    have p₂ := pow_nonneg p₁ c
    exact e ▸ (second _ (by linarith) (sized.mono (by grw [u]; linarith)) (moved.mono (by grw [u]; linarith)) (b.mono (by linarith)) gentle r l).trans (B₁ X (by linarith))
  · filter_upwards [inside, ContinuousAt.eventually_lt (f := fun y => ((C + δ⁻¹) * radius K (move a (complex γ.1) y)) ^ 2) (by fun_prop) cy
      (core.trans_lt' (by gcongr ?_ ^ 2; grw [alike.le, ← B₂ _ two]; linarith))] with y ins lt p l pV ne
    have pW := pV.trans_le (slender.le p); have := div_pos pW (h.pos l)
    have : 0 ≤ radius K (move a (complex γ.1) y) := by unfold radius; positivity
    have le : (C + δ⁻¹) * radius K (move a (complex γ.1) y) ≤ exp (-2 * (W p / F.z p)) := le_of_sq_le_sq (by
      grw [lt, (slender.wide.choose_spec p y l ins.2.2.1 ins.2.2.2 pW).2.1, one, ← exp_nat_mul]; simp; linarith) (exp_pos _).le
    exact h.core l j (max_le (of_dist K (x := move a (complex γ.1) y) (supp _ ne)).2
      ((inv_mul_le_one₀ pδ).1 (le_trans (by gcongr; linarith) (le.trans (exp_le_one_iff.2 (by linarith)))))) (le.trans' (by gcongr; simp [pδ.le]))
  have often : ∃ᶠ y in 𝓝 x, gap K (move a (complex γ.1) y) ≤ ε ∧ radius K (move a (complex γ.1) y) ^ 4 ≤ C ^ 4 * exp L * ‖yAt y‖ :=
    ((not_eventually.1 active).and_eventually (inside.and tube)).mono fun y ⟨q, ins, tube⟩ => by
      push Not at q
      obtain ⟨p, l, pV, ne⟩ := q
      have on := tube p l ((h.nonneg p).lt_of_ne' ne); have := on.pos
      refine ⟨on.small, ?_⟩
      grw [on.le, ← (near p y l ins.2.2.1 ins.2.2.2 pV).2, mul_pow, mul_assoc, ← exp_add, ← exp_nat_mul]; gcongr; push_cast; linarith
  obtain ⟨δ, mδ, b, sb, eδ⟩ := reduce γ
  have sized := (moved.mul sb).mono (B₄ _ two)
  rw [mul_assoc, ← eδ] at sized
  refine ⟨h.form mem j (le_of_tendsto_of_frequently ((continuous_gap K).comp continuous_move).continuousAt (often.mono fun _ => And.left)), ?_, δ, group ▸ mδ,
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (pi_norm_le_iff_of_nonneg (by positivity)).2 (sized.le i), sized.ge⟩
  grw [alike.ge, mul_pow, le_of_tendsto_of_tendsto_of_frequently (Continuous.tendsto (by fun_prop) x) (Tendsto.const_mul _ cy) (often.mono fun _ => And.right),
    ← mul_assoc, B₃ _ two]

end FormsAsCovers.Infinity.True.Tubes
