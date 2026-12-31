import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ExactTest.DivisorPowers
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Defs
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ExactTest.LocalDerivativeBounds
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.DivisorPolynomial
import Gln.GaussianModel.FormsAsCovers.NearClass.RealPlaces.ThomDivisors

namespace FormsAsCovers.Infinity.True.Tubes

open Filter Topology Real
open FormsAsCovers.Infinity.Norm (Fn cx Fibre)
open Grand.Limit (Divisors IsConvex units)
open Polar (Labels invar sect move)
open Near.Copy (slot)
open Near.Arch (Around HasForm)
open Thom (Slot slotFunction slots)
open Newton (βC)
open scoped ContDiff Matrix ComplexConjugate

noncomputable section

variable {n N : ℕ} {x : Point n} {P : Type} [Divisors P] {Y : Tests.Space P}

def Generic (x : Point n) : Prop := x.2.1 ≠ 0 ∧ x.2.2 ≠ 0 ∧ detAt x ≠ 0

theorem Generic.eventually (h : Generic x) : ∀ᶠ y in 𝓝 x, Generic y :=
  (continuous_snd.fst.continuousAt.eventually_ne h.1).and ((continuous_snd.snd.continuousAt.eventually_ne h.2.1).and
    (Polar.continuous_det.continuousAt.eventually_ne h.2.2))

theorem ne_of_phase {c d : ℂ} (e : ‖c * d‖ = 1) : c ≠ 0 ∧ d ≠ 0 := mul_ne_zero_iff.1 fun z => by simp [z] at e

theorem Generic.rescale (h : Generic x) {c d : ℂ} (e : ‖c * d‖ = 1) : Generic (rescale c d x) :=
  ⟨smul_ne_zero (ne_of_phase e).1 h.1, smul_ne_zero (ne_of_phase e).2 h.2.1, h.2.2⟩

theorem beta_eq (x : Point n) : (βC · x) = x.2.2 ᵥ* (Matrix.of x.1)⁻¹ := funext fun _ => Newton.βC_apply ..

theorem Generic.beta (h : Generic x) : (βC · x) ≠ 0 := fun z => h.2.1 <| funext fun k => by
  simp [← Newton.sum_βC_mul ⟨h.1, h.2.2⟩ k, show ∀ i, βC i x = 0 from congrFun z]

theorem exists_fn {w f} (weight : HasWeight w f) (s : ∀ y : Point n, Generic y → ContDiffAt ℝ ∞ f y) (h : Generic x) :
    ∃ (k : Fn n) (i : _), x.2.1 i ≠ 0 ∧ ∀ᶠ y in 𝓝 x, f y = k.1 y + w * log ‖y.2.1 i‖ := by
  obtain ⟨a, ne⟩ := Polar.exists_uAt h.1 h.2.1
  have smooth : ContDiff ℝ ∞ (invar (n := n)) := by
    have : ContDiff ℝ ∞ fun z : ℂ => conj z := Complex.conjCLE.contDiff
    unfold invar Polar.outerProductEntry; fun_prop
  obtain ⟨g, sg, eg⟩ := Exact.exists_smooth (f := f ∘ sect a) (x := invar x) <| by
    obtain ⟨c, d, one, e⟩ := Polar.exists_sect ne
    filter_upwards [Polar.eventually_pos ne, (Polar.contDiffAt_sect (k := 0) (Polar.invar_pos.2 ne)).continuousAt.eventually (e ▸ (h.rescale one).eventually)] with v p q
    exact (s _ q).comp v (Polar.contDiffAt_sect p)
  refine ⟨⟨g ∘ invar, sg.comp smooth, fun c d e y => congrArg g (Polar.phase_invariant_invar c d e y)⟩, a.1, left_ne_zero_of_mul ne, ?_⟩
  filter_upwards [smooth.continuous.continuousAt.eventually (Eventually.and eg (Polar.eventually_pos ne))] with y ⟨e, p⟩
  have p := Polar.invar_pos.1 p
  have := left_ne_zero_of_mul p
  rw [Function.comp, ← e, Function.comp, Polar.sect_invar p, weight _ _ (by simp [this, p]) _ fun z => this (by simp [z])]
  simp

theorem hessian_congr {f g : Point n → ℂ} (e : f =ᶠ[𝓝 x] g) : hessian f x = hessian g x :=
  congrArg (·.2.2.2) (Norm.jet_congr (e.mono fun _ e => congrArg (· • (exteriorUnit : ExteriorFockSpace (Idx n))) e))

theorem hessian_linear {f g : Point n → ℂ} (a : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) (b : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y) (c : ℂ) :
    hessian (fun y => c * f y + g y) x = c • hessian f x + hessian g x := by
  obtain ⟨⟨F, sF, eF⟩, G, sG, eG⟩ := And.intro (Exact.exists_smooth a) (Exact.exists_smooth b)
  rw [hessian_congr eF, hessian_congr eG, hessian_congr (f := fun y => c * f y + g y) (g := fun y => c * F y + G y) ((EventuallyEq.rfl.mul eF).add eG)]
  refine .trans ?_ (congrArg (·.2.2.2) (Norm.jet_linear (x := x) (sF.smul (contDiff_const (c := exteriorUnit))) (sG.smul (contDiff_const (c := exteriorUnit))) c))
  simp only [hessian, add_smul, mul_smul]; rfl

theorem smooth_real {f : Point n → ℝ} (s : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (fun y => (f y : ℂ)) x := Complex.ofRealCLM.contDiff.comp_contDiffAt x s

theorem smooth_log {i} (ne : x.2.1 i ≠ 0) : ContDiffAt ℝ ∞ (fun y : Point n => (log ‖y.2.1 i‖ : ℂ)) x :=
  smooth_real (((Exact.entry i).contDiff.contDiffAt.norm ℝ ne).log (norm_ne_zero_iff.2 ne))

theorem hessian_log {i} (ne : x.2.1 i ≠ 0) : hessian (fun y : Point n => (log ‖y.2.1 i‖ : ℂ)) x = 0 := by
  have on := Exact.eventually_entry ne
  obtain ⟨g, sg, eg⟩ := Exact.exists_smooth (on.mono fun _ => smooth_log)
  suffices ∀ a b, Norm.der false a (Norm.der true b g) x = 0 by
    rw [hessian_congr eg, Norm.hessian_eq sg]; simp [Norm.by₂, Norm.hessianMatrix, Norm.curl, this]
  intro a b
  obtain ⟨c, e⟩ : ∃ c : ℂ, Norm.der true b g =ᶠ[𝓝 x] fun y => c * (conj (y.2.1 i))⁻¹ := by
    refine ⟨if b = .inr (.inl i) then 2⁻¹ else 0, ?_⟩
    filter_upwards [eg.eventuallyEq_nhds, on] with y e ne
    have d := Complex.ofRealCLM.hasFDerivAt.comp y ((((Exact.entry i).hasFDerivAt (x := y)).norm_sq.log (by simpa [Exact.entry])).const_mul 2⁻¹)
    rw [Norm.der, Newton.wirtingerDeriv, (d.congr_of_eventuallyEq (e.mono fun y e => by simp [← e, Exact.entry])).fderiv]
    obtain (b | b) | b | b := b <;> simp [Norm.vec, slide, dir, Exact.entry]
    split_ifs with h <;> simp [h, Newton.tw, Complex.inv_def (conj _), Complex.normSq_eq_norm_sq]
    linear_combination ((‖y.2.1 i‖ : ℂ) ^ 2)⁻¹ * Complex.re_add_im (y.2.1 i)
  have d := ((hasDerivAt_inv (x := conj (x.2.1 i)) (by simpa)).comp_hasFDerivAt x (Complex.conjCLE.toContinuousLinearMap ∘L Exact.entry i).hasFDerivAt).const_mul c
  rw [Norm.der, Newton.wirtingerDeriv, (d.congr_of_eventuallyEq e).fderiv]
  obtain (a | a) | a | a := a <;> simp [Norm.vec, slide, dir, Exact.entry, Newton.tw]
  ring_nf; simp

theorem smooth_len {v : Point n → Vec n} (s : ∀ i, ContDiffAt ℝ ∞ (v · i) x) (ne : v x ≠ 0) : ContDiffAt ℝ ∞ (fun y => log (len (v y))) x := by
  simp only [Near.Copy.len_eq_norm]
  exact ((contDiffAt_piLp' 2 (f := fun y => WithLp.toLp 2 (v y)) s).norm ℂ (by simpa)).log (by simpa)

theorem rho_eq (x : Point n) : Thom.rho x = len (βC · x) * len x.2.1 := rfl

theorem Generic.rho_pos (h : Generic x) : 0 < Thom.rho x := mul_pos (Near.Copy.len_pos_iff.2 h.beta) (Near.Copy.len_pos_iff.2 h.1)

def level (s : Slot n) (x : Point n) : ℝ := if s = .inl false then log (Thom.rho x) - log (len x.2.1) else slot s x

theorem Generic.level (h : Generic x) (s) : level s x = slot s x := ite_eq_right_iff.2 fun e => by
  rw [rho_eq, log_mul (Near.Copy.len_pos_iff.2 h.beta).ne' (Near.Copy.len_pos_iff.2 h.1).ne', e, add_sub_cancel_right]; rfl

def wt : Slot n → ℝ := Sum.elim (cond · 1 (-1)) 0

theorem level_eq {y : Point n} {c d : ℂ} (one : ‖c * d‖ = 1) (ne : x.2.1 ≠ 0) (p : y.2.1 = c • x.2.1) (β : (βC · y) = d • (βC · x)) (s) :
    level s y = level s x + wt s * log ‖c‖ := by
  obtain ⟨c0, d0⟩ := ne_of_phase one
  have l : log (len y.2.1) = log (len x.2.1) + log ‖c‖ := by rw [p, Polar.len_mul, log_mul (by simpa) (Near.Copy.len_pos_iff.2 ne).ne', add_comm]
  have entry {u : Fin n → Newton.Coef n} {c} (e : ∀ i, u i y = c * u i x) (i j) : Thom.entry u i j y = (‖c‖ ^ 2 : ℝ) * Thom.entry u i j x := by
    rw [Thom.entry_apply, Thom.entry_apply, e, e, map_mul, mul_mul_mul_comm, Complex.mul_conj, Complex.re_ofReal_mul, Complex.im_ofReal_mul, ← mul_add,
      Complex.ofReal_mul, Complex.sq_norm]
  have lp : Newton.len y.2.1 = ‖c‖ * Newton.len x.2.1 := p ▸ Polar.len_mul ..
  have lβ : Newton.len (βC · y) = ‖d‖ * Newton.len (βC · x) := (congrArg _ β).trans (Polar.len_mul ..)
  have : (‖c‖ : ℂ) ≠ 0 := by simpa
  have : (‖d‖ : ℂ) ≠ 0 := by simpa
  obtain (_ | _) | ⟨_ | _, a⟩ := s
  · have : Thom.rho y = Thom.rho x := by rw [Thom.rho, lp, lβ, mul_mul_mul_comm, mul_comm ‖d‖, ← norm_mul, one, one_mul]; rfl
    simp [level, this, l, wt]; ring
  · simp [level, slot, l, wt]
  · suffices Thom.slotFunction (.inr (false, a)) y = Thom.slotFunction (.inr (false, a)) x by simp [level, slot, wt, this]
    have β i : βC i y = d * βC i x := congrFun β i
    have e : yAt y = c * d * yAt x := by simp only [Newton.yAt_eq, β, p, Finset.mul_sum]; congr! 1; simp; ring
    rw [Thom.slotFunction, Thom.slotFunction, entry (c := d) fun i => ?_, Thom.sqC_apply, Thom.sqC_apply, lβ]
    · push_cast; field_simp
    change βC i y - Newton.yC y * Newton.dualP i y = d * (βC i x - Newton.yC x * Newton.dualP i x)
    simp only [Newton.yC_apply_eq_yAt, Thom.dualP_apply, lp, β, e]
    simp [p, show conj c = ‖c‖ ^ 2 / c by rw [← Complex.mul_conj']; field_simp]; field_simp
  · suffices Thom.slotFunction (.inr (true, a)) y = Thom.slotFunction (.inr (true, a)) x by simp [level, slot, wt, this]
    simp [Thom.slotFunction, Thom.entryP, lp, entry (u := Newton.pC) (c := c) (by simp [p])]; field_simp

theorem weight_level (s : Slot n) : HasWeight (wt s) (level s) := fun _ _ e _ ne => level_eq e ne rfl (by simp [beta_eq, rescale, Matrix.smul_vecMul]) s

theorem beta_move {γ : Matrix (Fin n) (Fin n) ℂ} (u : IsUnit γ.det) : (βC · (move 1 γ x)) = (βC · x) := by
  rw [beta_eq, beta_eq, Exact.move_fst, one_mul, Matrix.mul_inv_rev]
  simp [move, Matrix.mul_nonsing_inv_cancel_left _ _ u]

theorem level_move {γ : Matrix (Fin n) (Fin n) ℂ} (u : IsUnit γ.det) {c d : ℂ} (one : ‖c * d‖ = 1) (ne : x.2.1 ≠ 0) (s) :
    level s (rescale c d (move 1 γ x)) = level s x + wt s * log ‖c‖ := by
  rw [weight_level s c d one _ (by simpa [move]), level_eq (x := x) (c := 1) (d := 1) (by simp) ne (by simp [move]) (by rw [beta_move u, one_smul])]; simp

theorem slotFunction_inr_re (a) (x : Point n) : ((Thom.slotFunction (.inr a) x).re : ℂ) = Thom.slotFunction (.inr a) x := Complex.conj_eq_iff_re.1 <| by
  obtain ⟨_ | _, a⟩ := a <;> simp [Thom.slotFunction, Thom.entryP, Thom.entry_apply, Thom.sqC_apply]

theorem smooth_level (s : Slot n) (x) (h : Generic x) : ContDiffAt ℝ ∞ (level s) x := by
  refine .congr_of_eventuallyEq (f := slot s) ?_ (h.eventually.mono fun _ h => h.level s)
  have sm (c : Newton.Coef n) : ContDiffAt ℝ ∞ c x := c.smooth x ⟨h.1, h.2.2⟩
  obtain (_ | _) | ⟨_ | _, a⟩ := s
  · exact smooth_len (v := fun x => (βC · x)) (fun _ => sm _) h.beta
  · exact smooth_len (v := (·.2.1)) (fun _ => by fun_prop) h.1
  · exact contDiffAt_const.mul (Complex.reCLM.contDiff.comp_contDiffAt x ((sm (Thom.entry Thom.sC a.1 a.2)).mul ((sm (Thom.sqC βC)).inv (by
      rw [Thom.sqC_apply]; exact Complex.ofReal_ne_zero.2 (pow_pos (Near.Copy.len_pos_iff.2 h.beta) 2).ne'))))
  · exact contDiffAt_const.mul (Complex.reCLM.contDiff.comp_contDiffAt x (sm (Thom.entryP a)))

def IsChart (x : Point n) (k : Slot n → Fn n) : Prop := ∀ s, ∃ i, x.2.1 i ≠ 0 ∧ ∀ᶠ y in 𝓝 x, level s y = (k s).1 y + wt s * log ‖y.2.1 i‖

theorem Generic.exists_chart (h : Generic x) : ∃ k, IsChart x k := Classical.skolem.1 fun s => exists_fn (weight_level s) (smooth_level s) h

theorem IsChart.hessian {k} (c : IsChart x k) (h : Generic x) (a) : slots (fun a => hessian (cx (k a)) x) a = (2⁻¹ : ℂ) • hessian (Thom.slotFunction a) x := by
  have e s : Infinity.hessian (cx (k s)) x = Infinity.hessian (fun y => (level s y : ℂ)) x := by
    obtain ⟨i, ne, e⟩ := c s
    have := hessian_linear (g := cx (k s)) ((Exact.eventually_entry ne).mono fun _ => smooth_log) (.of_forall fun _ => (Norm.smooth _).contDiffAt) (wt s)
    rw [hessian_log ne, smul_zero, zero_add] at this
    exact this.symm.trans (hessian_congr (e.mono fun y e => by simp [e, cx, add_comm]))
  have sm s := h.eventually.mono fun y h => smooth_real (smooth_level s y h)
  have half {f : Point n → ℂ} (s : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) (e : ∀ y, Generic y → Thom.slotFunction a y = 1 * f y + f y) :
      Infinity.hessian f x = (2⁻¹ : ℂ) • Infinity.hessian (Thom.slotFunction a) x := by
    rw [hessian_congr (h.eventually.mono e), hessian_linear s s]; module
  simp only [slots, e]
  split_ifs with q
  · rw [← one_smul ℂ (Infinity.hessian (fun y => (level a y : ℂ)) x), ← hessian_linear (sm _) (sm _)]
    refine half (((sm a).and (sm (.inl true))).mono fun _ s => (contDiffAt_const.mul s.1).add s.2) fun y _ => ?_
    simp [q, level, slot, Thom.slotFunction, two_mul]
  refine half (sm a) fun y h => ?_
  rw [h.level]
  obtain (_ | _) | a := a
  · exact (q rfl).elim
  · simp [slot, Thom.slotFunction, two_mul]; rfl
  · simp [slot, slotFunction_inr_re]; ring

omit [Divisors P] in
theorem over_congr {F : Fibre Y} {At : P → Point n → Prop} {c u v} (h : F.Over At x c u) (e : ∀ᶠ y in 𝓝 x, ∀ p, At p y → u p y = v p y) : F.Over At x c v :=
  let ⟨_, o, s, a, b⟩ := h
  ⟨_, inter_mem o e, s, fun p y m => a p y m.1, fun E m => (b E m).imp_right (.imp fun _ => .imp_right fun h p y m l q => m.2 p l ▸ h p y m.1 l q)⟩

theorem isUnit_complex {γ : Matrix (Fin n) (Fin n) GaussianInt} (u : IsUnit γ) : IsUnit (Polar.complex γ).det := (Matrix.isUnit_iff_isUnit_det _).1 (u.map _)

theorem IsChart.reads {k} (c : IsChart x k) (h : Generic x) {L : Labels n P} {F : Norm.Setup Y} {A : Norm.Atlas n F.toFibre} {κ} (e : A.At = L.Lies N κ)
    (hY : ∀ u, u ∈ Y.Convex ↔ IsConvex u) (ez : F.z = L.z) (lifts : L.Lifts F.toFibre x) (flat : L.Flat F.H x) {s} {u v : P → ℝ} (unit : v ∈ units P)
    (value : Around A x fun p _ => ∃ κ y, L.At κ p y ∧ u p = L.z p * level s y + v p) : A.Reads x u (k s) := by
  obtain ⟨σ, eσ⟩ : ∃ σ : P → ℝ, ∀ p κ y, L.At κ p y → σ p = level s y := by
    refine ⟨fun p => level s (Classical.epsilon fun y => ∃ κ, L.At κ p y), fun p κ y a => ?_⟩
    obtain ⟨ν, b⟩ := Classical.epsilon_spec (p := fun y => ∃ κ, L.At κ p y) ⟨y, κ, a⟩
    have key κ : L.key 1 κ = 0 := by simpa using L.key_lt.choose_spec 1 one_ne_zero κ
    obtain ⟨γ, unit, c, d, c1, d1, e⟩ := L.unique a b one_ne_zero (by rw [key, key])
    simp only [e, level_move (isUnit_complex unit) (show ‖c * d‖ = 1 by simp [c1, d1]) (L.tame a).2.p_ne, c1, log_one, mul_zero, add_zero]
  obtain ⟨i, ne, chart⟩ := c s
  have sm : ContDiffAt ℝ 2 (fun y => log ‖Exact.entry i y‖) x := ((Exact.entry i).contDiff.contDiffAt.norm ℝ ne).log (norm_ne_zero_iff.2 ne)
  suffices ∀ t : ℝ, ∀ ε > 0, F.Over A.At x ε fun p y => t * (u p - F.z p * (k s).1 y) from
    fun ε p => ⟨by simpa only [one_mul] using this 1 ε p, by simpa only [neg_one_mul] using this (-1) ε p⟩
  intro t ε pos
  have eq : (fun y => t * level s y + -t * (k s).1 y) =ᶠ[𝓝 x] fun y => t * wt s * log ‖Exact.entry i y‖ := chart.mono fun y e => by simp [e, Exact.entry]; ring
  obtain ⟨M, z, O, o, loc⟩ := (flat _ _ (Polar.weight_comb (weight_level s) (Polar.weight_zero (k s).2.2) t (-t)) ((contDiffAt_const.mul sm).congr_of_eventuallyEq eq) (by
    rw [Unit.jet_congr eq, Unit.jet_const_mul]
    · exact (Unit.flatJets x).smul_mem _ (Unit.flat_log (x := x) (Exact.entry i) ne (fun _ => rfl) (fun _ => rfl) fun c d => ⟨c, .inl rfl, fun _ => rfl⟩)
    all_goals exact sm) ε pos).add (.of_convex (.of_unit (Submodule.smul_mem _ t unit)))
  refine over_congr (u := fun p y => t * (L.z p * σ p + v p - F.z p * (k s).1 y)) ?_ (value.mono fun _ h p a => let ⟨κ, y, a, e⟩ := h p a; by rw [e, eσ p κ y a])
  rw [e]
  refine Labels.Loc.cover hY lifts h.1 h.2.1 h.2.2 (fun p c d e y => by simp only [(k s).2.2 c d e y]) ⟨M, z, O, o, fun κ => ?_⟩
  obtain ⟨v, c, e⟩ := loc κ
  exact ⟨v, c, fun p y on m => by simp only [e p y on m, eσ p _ y on.choose_spec.1, ez, Pi.smul_apply, smul_eq_mul]; ring⟩

end

end FormsAsCovers.Infinity.True.Tubes
