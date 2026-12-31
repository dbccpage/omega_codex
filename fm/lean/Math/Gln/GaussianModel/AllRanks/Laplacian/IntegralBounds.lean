import Mathlib
import Gln.GaussianModel.AllRanks.Weight.AbstractWeights

noncomputable section
namespace Grand.CappedLatticeSystems
open MeasureTheory Set Filter Topology
open scoped NNReal

variable {X : Type} [TopologicalSpace X] {W : CappedLatticeSystems X} {f g h : C(X, ℝ)} {U V : C(X, ℝ) → ℝ} {c d e m s t M : ℝ} {Z Z' : Set X}

variable (W) in
def Respects (γ : C(X, X)) : Prop := ∀ σ, ∃ τ, W.degree τ = W.degree σ ∧
  ∀ u : W.Weight, u.sys = σ → ∃ v : W.Weight, v.sys = τ ∧ v.fn = u.fn.comp γ ∧ ∀ Z, u.trap Z ≤ v.trap (γ ⁻¹' Z)

variable [CompactSpace X]

theorem _root_.ContinuousMap.abs_le_norm (g : C(X, ℝ)) (x) : |g x| ≤ ‖g‖ := g.norm_coe_le_norm x

theorem _root_.ContinuousMap.norm_le_of_abs [Nonempty X] (l : ∀ x, |g x| ≤ M) : ‖g‖ ≤ M := g.norm_le_of_nonempty.2 l

@[fun_prop] theorem continuous_sup_fn [T2Space X] {T : Type*} [TopologicalSpace T] {g : T → C(X, ℝ)} (c : Continuous g) (h) : Continuous (g · ⊔ h) :=
  ContinuousMap.continuous_of_continuous_uncurry _ ((continuous_eval.comp (c.prodMap continuous_id)).max (h.continuous.comp continuous_snd))

@[fun_prop] theorem continuous_inf_fn [T2Space X] {T : Type*} [TopologicalSpace T] {g : T → C(X, ℝ)} (c : Continuous g) (h) : Continuous (g · ⊓ h) :=
  ContinuousMap.continuous_of_continuous_uncurry _ ((continuous_eval.comp (c.prodMap continuous_id)).min (h.continuous.comp continuous_snd))

theorem le_top (g : C(X, ℝ)) (x) : g x ≤ ⨆ x, g x := le_ciSup (isCompact_range g.continuous).bddAbove x

namespace Weight
variable (u w : W.Weight)

def upper (g : C(X, ℝ)) : ℝ := (⨆ x, g x) * u.deg - ∫ t in 0..2 * ‖g‖, u.trap {x | t ≤ (⨆ x, g x) - g x}

omit [CompactSpace X] in
theorem intervalIntegrable_innerMass (f : X → ℝ) (a b) : IntervalIntegrable (fun t => u.trap {x | t ≤ f x}) volume a b :=
  Antitone.intervalIntegrable fun _ _ l => u.capturedWeight_mono fun _ => l.trans

@[simp] theorem add_upper (g) : (u + w).upper g = u.upper g + w.upper g := by
  simp only [upper, add_deg, trap_add, Pi.add_apply]
  rw [intervalIntegral.integral_add (u.intervalIntegrable_innerMass ..) (w.intervalIntegrable_innerMass ..)]; ring

@[simp] theorem smul_upper (c : ℝ≥0) (g) : (c • u).upper g = c * u.upper g := by
  simp only [upper, smul_deg, trap_smul, Pi.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul]; ring

theorem upper_le [Nonempty X] (l : ∀ x, g x ≤ M) : u.upper g ≤ M * u.deg :=
  (sub_le_self _ (intervalIntegral.integral_nonneg (by positivity) fun _ _ => u.capturedWeight_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (ciSup_le l) u.deg_nonneg)

theorem upper_le_norm [Nonempty X] (l : u.deg ≤ d) (g) : u.upper g ≤ d * ‖g‖ :=
  (u.upper_le g.apply_le_norm).trans (by rw [mul_comm]; gcongr)

theorem upper_comp [Nonempty X] {γ : C(X, X)} (o : Function.Surjective γ) (e : w.deg = u.deg) (l : ∀ Z, u.trap Z ≤ w.trap (γ ⁻¹' Z)) :
    w.upper (g.comp γ) ≤ u.upper g := by
  have a : ⨆ x, g.comp γ x = ⨆ x, g x := o.iSup_comp g
  have b : ‖g.comp γ‖ = ‖g‖ := by simp only [ContinuousMap.norm_eq_iSup_norm]; exact o.iSup_comp (‖g ·‖)
  rw [upper, upper, a, b, e]
  refine sub_le_sub_left ?_ _
  exact intervalIntegral.integral_mono (by positivity) (u.intervalIntegrable_innerMass ..) (w.intervalIntegrable_innerMass ..) fun t => l _

variable [MeasurableSpace X] [BorelSpace X]

theorem _root_.ContinuousMap.integrable_compact (g : C(X, ℝ)) (μ : Measure X) [IsFiniteMeasure μ] : Integrable g μ :=
  (BoundedContinuousFunction.mkOfCompact g).integrable μ

variable {u} in
theorem Fits.le_upper [Nonempty X] {μ} (F : u.Fits μ) (g : C(X, ℝ)) : ∫ x, g x ∂μ ≤ u.upper g := by
  have := F.finite
  have i : Integrable (fun x => (⨆ x, g x) - g x) μ := (integrable_const _).sub (g.integrable_compact μ)
  have e := i.integral_eq_integral_Ioc_meas_le (M := 2 * ‖g‖) (.of_forall fun x => sub_nonneg.2 (le_top g x))
    (.of_forall fun x => by dsimp only; linarith [ciSup_le g.apply_le_norm, g.neg_norm_le_apply x])
  rw [integral_sub (integrable_const _) (g.integrable_compact μ), integral_const, F.total, smul_eq_mul,
    ← intervalIntegral.integral_of_le (by positivity)] at e
  have : ∫ t in 0..2 * ‖g‖, u.trap {x | t ≤ (⨆ x, g x) - g x} ≤ ∫ t in 0..2 * ‖g‖, μ.real {x | t ≤ (⨆ x, g x) - g x} :=
    intervalIntegral.integral_mono (by positivity) (u.intervalIntegrable_innerMass ..)
      (Antitone.intervalIntegrable fun _ _ l => measureReal_mono fun _ => l.trans) fun t => F.trap _
  rw [upper]; linarith

variable [W.ClosedPaths]

omit [CompactSpace X] [BorelSpace X] in
theorem innerMass_add_le_deg (m : MeasurableSet Z) (j : Disjoint Z Z') : u.trap Z + u.trap Z' ≤ u.deg := by
  obtain ⟨vol, H⟩ := ClosedPaths.out (W := W)
  obtain ⟨μ, F, -⟩ := H u u rfl
  have := F.finite
  have a := F.trap Z
  have b := (F.trap Z').trans (measureReal_mono j.subset_compl_left)
  have c := (measureReal_add_measureReal_compl (μ := μ) m).trans F.total
  simp only [trap_add, Pi.add_apply, add_deg] at a b c
  linarith

omit [CompactSpace X] [BorelSpace X] in
theorem innerMass_le_deg (Z) : u.trap Z ≤ u.deg := by linarith [u.innerMass_add_le_deg .empty (empty_disjoint Z), u.capturedWeight_nonneg ∅]

omit [CompactSpace X] [BorelSpace X] in
theorem innerMass_empty_nonpos : u.trap ∅ ≤ 0 := by
  obtain ⟨vol, H⟩ := ClosedPaths.out (W := W)
  obtain ⟨μ, F, -⟩ := H u u rfl
  simpa using F.trap ∅

variable [Nonempty X]

theorem upper_add_neg (g) : 0 ≤ u.upper g + u.upper (-g) := by
  obtain ⟨vol, H⟩ := ClosedPaths.out (W := W)
  obtain ⟨μ, F, -⟩ := H u u rfl
  have a := F.le_upper g
  have b := F.le_upper (-g)
  simp only [add_upper, ContinuousMap.neg_apply, integral_neg] at a b
  linarith

theorem upper_le_of_le_innerMass (l : ∀ x, g x ≤ M) (sM : s ≤ M) (tr : m ≤ u.trap {x | g x ≤ s}) (D : u.deg ≤ d) (p : 0 ≤ M) :
    u.upper g ≤ M * (d - m) + s * m := by
  have a := tr.trans (u.innerMass_le_deg _)
  have b := ciSup_le l
  obtain c | c := le_total (⨆ x, g x) s
  · nlinarith [u.upper_le fun x => (le_top g x).trans c]
  have k (r) (r0 : 0 ≤ r) (r1 : r ≤ 2 * ‖g‖) (r2 : r ≤ (⨆ x, g x) - s) : r * m ≤ ∫ t in 0..2 * ‖g‖, u.trap {x | t ≤ (⨆ x, g x) - g x} := by
    refine le_trans ?_ (intervalIntegral.integral_mono_interval le_rfl r0 r1 (.of_forall fun _ => u.capturedWeight_nonneg _) (u.intervalIntegrable_innerMass ..))
    refine le_trans (by simp) (intervalIntegral.integral_mono_on r0 (intervalIntegrable_const (c := m)) (u.intervalIntegrable_innerMass ..) fun t i => ?_)
    exact tr.trans (u.capturedWeight_mono fun x (h : g x ≤ s) => show t ≤ _ by linarith [i.2])
  obtain q | q := le_or_gt (-‖g‖) s
  · have := k _ (sub_nonneg.2 c) (by linarith [ciSup_le g.apply_le_norm]) le_rfl
    rw [upper]; nlinarith
  have z := u.innerMass_empty_nonpos
  have : m ≤ 0 := (tr.trans (u.capturedWeight_mono fun x (h : g x ≤ s) => by linarith [g.neg_norm_le_apply x])).trans z
  nlinarith [u.upper_le l]

theorem upper_min (e : u.sys = w.sys) (p : 0 ≤ g) (z : ∀ x, w x ≤ u x → g x = 0) : (min u w).upper g ≤ u.upper g := by
  rw [upper, upper, u.min_deg w e.ge]
  refine sub_le_sub_left (intervalIntegral.integral_mono (by positivity) (u.intervalIntegrable_innerMass ..) (intervalIntegrable_innerMass ..) fun t => ?_) _
  obtain c | c := le_or_gt t (⨆ x, g x)
  · exact u.trap_le_trap_min_left w fun x h => by simpa [z x h]
  have z := u.innerMass_empty_nonpos
  exact ((u.capturedWeight_mono fun x (h : t ≤ _) => by linarith [show 0 ≤ g x from p x]).trans z).trans (capturedWeight_nonneg ..)

end Weight

variable (W)

def pairs : Set (ℝ × C(X, ℝ) × (C(X, ℝ) → ℝ)) :=
  {p | ∃ u w : W.Weight, u.sys = w.sys ∧ u.deg ≤ p.1 ∧ u.fn - w.fn = p.2.1 ∧ ∀ g, u.upper g + w.upper (-g) ≤ p.2.2 g}

def Bound (d : ℝ) (h : C(X, ℝ)) (U : C(X, ℝ) → ℝ) : Prop := (d, h, U) ∈ closure W.pairs

def Deg (h : C(X, ℝ)) (d : ℝ) : Prop := W.Bound d h fun g => 2 * d * ‖g‖

variable {W} {u w : W.Weight}

omit [CompactSpace X] in
theorem deg_congr (e : u.sys = w.sys) : w.deg = u.deg := by rw [Weight.deg, Weight.deg, e]

theorem bound_sub (e : u.sys = w.sys) (D : u.deg ≤ d) (l : ∀ g, u.upper g + w.upper (-g) ≤ U g) : W.Bound d (u.fn - w.fn) U :=
  subset_closure ⟨u, w, e, D, rfl, l⟩

theorem isClosed_bound {T : Type*} [TopologicalSpace T] {d : T → ℝ} {h : T → C(X, ℝ)} {U : T → C(X, ℝ) → ℝ} (a : Continuous d := by fun_prop)
    (b : Continuous h := by fun_prop) (c : ∀ g, Continuous (U · g) := by intro; fun_prop) : IsClosed {p | W.Bound (d p) (h p) (U p)} :=
  isClosed_closure.preimage (a.prodMk (b.prodMk (continuous_pi c)))

theorem isClosed_deg {T : Type*} [TopologicalSpace T] {d : T → ℝ} {h : T → C(X, ℝ)} (a : Continuous d := by fun_prop)
    (b : Continuous h := by fun_prop) : IsClosed {p | W.Deg (h p) (d p)} := isClosed_bound

theorem Bound.induction {P : ℝ → C(X, ℝ) → (C(X, ℝ) → ℝ) → Prop} (B : W.Bound d h U)
    (c : IsClosed {p : ℝ × C(X, ℝ) × (C(X, ℝ) → ℝ) | P p.1 p.2.1 p.2.2})
    (H : ∀ (u w : W.Weight) d U, u.sys = w.sys → u.deg ≤ d → (∀ g, u.upper g + w.upper (-g) ≤ U g) → P d (u.fn - w.fn) U) : P d h U :=
  closure_minimal (s := W.pairs) (t := {p | P p.1 p.2.1 p.2.2}) (fun _ ⟨u, w, a, b, e, l⟩ => by rw [mem_ofPred, ← e]; exact H u w _ _ a b l) c B

namespace Bound

theorem nonneg (B : W.Bound d h U) : 0 ≤ d :=
  B.induction (P := fun d _ _ => 0 ≤ d) (isClosed_le (by fun_prop) (by fun_prop)) fun u _ _ _ _ l _ => u.deg_nonneg.trans l

theorem add (A : W.Bound d g U) (B : W.Bound e h V) : W.Bound (d + e) (g + h) fun f => U f + V f :=
  map_mem_closure₂ (f := (· + ·)) continuous_add A B fun p ⟨u, w, a, b, c, l⟩ q ⟨u', w', a', b', c', l'⟩ =>
    ⟨u + u', w + w', by simp [a, a'], by simpa using add_le_add b b', by simp [← c, ← c']; abel, fun g => by simp; linarith [l g, l' g]⟩

theorem smul (B : W.Bound d h U) (n : 0 ≤ c) : W.Bound (c * d) (c • h) fun f => c * U f := by
  lift c to ℝ≥0 using n
  exact map_mem_closure (f := ((c : ℝ) • ·)) (by fun_prop) B fun p ⟨u, w, a, b, e, l⟩ =>
    ⟨c • u, c • w, by simp [a], by simp; gcongr, by simp [← e, smul_sub], fun g => by simp [← mul_add]; gcongr; exact l g⟩

theorem neg (B : W.Bound d h U) : W.Bound d (-h) fun f => U (-f) :=
  B.induction (P := fun d h U => W.Bound d (-h) fun f => U (-f)) isClosed_bound fun u w d U e D l => by
    rw [neg_sub]; exact bound_sub e.symm (deg_congr e ▸ D) fun g => by simpa [add_comm] using l (-g)

theorem mono (B : W.Bound d h U) (a : d ≤ e) (b : ∀ g, U g ≤ V g) : W.Bound e h V := by
  simpa using B.add (bound_sub (u := 0) (w := 0) (d := e - d) (U := V - U) rfl (by simpa) fun g => by simpa [Weight.upper] using b g)

variable [Nonempty X]

theorem deg (B : W.Bound d h U) : W.Deg h d :=
  B.induction (P := fun d h _ => W.Deg h d) isClosed_deg fun u w d _ e D _ => bound_sub e D fun g => by
    linarith [u.upper_le_norm D g, norm_neg g ▸ w.upper_le_norm ((deg_congr e).trans_le D) (-g)]

theorem comp {γ γ' : C(X, X)} (B : W.Bound d h U) (r : W.Respects γ) (i : ∀ x, γ (γ' x) = x) (j : ∀ x, γ' (γ x) = x) :
    W.Bound d (h.comp γ) fun g => U (g.comp γ') := by
  refine B.induction (P := fun d h U => W.Bound d (h.comp γ) fun g => U (g.comp γ'))
    (isClosed_bound (b := (ContinuousMap.continuous_precomp γ).comp (by fun_prop))) fun u w d U e D l => ?_
  obtain ⟨τ, q, H⟩ := r u.sys
  obtain ⟨u', a, b, c⟩ := H u rfl
  obtain ⟨w', a', b', c'⟩ := H w e.symm
  have k : u'.deg = u.deg := by rwa [Weight.deg, a]
  rw [ContinuousMap.sub_comp, ← b, ← b']
  refine bound_sub (a.trans a'.symm) (k ▸ D) fun g => le_trans (add_le_add ?_ ?_) (l _)
  · convert u.upper_comp u' (fun x => ⟨_, i x⟩) k c; ext; simp [j]
  · convert w.upper_comp w' (fun x => ⟨_, i x⟩) (by rw [Weight.deg, a', q, e]; rfl) c'; ext; simp [j]

end Bound

variable [Nonempty X]

theorem deg_sub (e : u.sys = w.sys) (D : u.deg ≤ d) : W.Deg (u.fn - w.fn) d := (bound_sub e D fun _ => le_rfl).deg

theorem deg_fn (D : u.deg ≤ d) : W.Deg u.fn d := by simpa using deg_sub (u := u) (w := W.plain u.sys 0) rfl D

theorem deg_const (c : ℝ) : W.Deg (.const X c) 0 := deg_fn (u := W.plain 0 c) (by simp)

namespace Deg

theorem add (A : W.Deg g d) (B : W.Deg h e) : W.Deg (g + h) (d + e) := (Bound.add A B).deg

theorem neg (B : W.Deg h d) : W.Deg (-h) d := (Bound.neg B).deg

theorem sub (A : W.Deg g d) (B : W.Deg h e) : W.Deg (g - h) (d + e) := sub_eq_add_neg g h ▸ A.add B.neg

theorem mono (B : W.Deg h d) (l : d ≤ e) : W.Deg h e := (Bound.mono B l fun _ => le_rfl).deg

theorem smul (B : W.Deg h d) (c : ℝ) : W.Deg (c • h) (|c| * d) := by
  obtain p | p := le_total 0 c
  · rw [abs_of_nonneg p]; exact (Bound.smul B p).deg
  · simpa [abs_of_nonpos p] using (Bound.smul B.neg (neg_nonneg.2 p)).deg

theorem inf [T2Space X] (B : W.Deg h d) (c : ℝ) : W.Deg (h ⊓ .const X c) d :=
  Bound.induction B (P := fun d h _ => W.Deg (h ⊓ .const X c) d) isClosed_deg fun u w d _ e D _ => by
    convert deg_sub (u := min u (w + W.plain 0 c)) (w := w) (by simp [e]) ((u.min_deg _ (by simp [e])).trans_le D)
    ext; simp [← min_sub_sub_right]

theorem sup [T2Space X] (B : W.Deg h d) (c : ℝ) : W.Deg (h ⊔ .const X c) d := by
  convert (B.neg.inf (-c)).neg; ext; simp [min_neg_neg]

theorem sub_const (B : W.Deg h d) (c : ℝ) : W.Deg (h - .const X c) d := by simpa using B.sub (deg_const c)

end Deg

variable [MeasurableSpace X] [BorelSpace X] [W.ClosedPaths]

theorem Bound.path (A : W.Bound d g U) (B : W.Bound e h V) (p : 0 ≤ c) :
    0 ≤ 2 * c * (U h + V (-g)) + (U g + U (-g)) + c ^ 2 * (V h + V (-h)) := by
  let Φ (d : ℝ) (g' : C(X, ℝ)) (U : C(X, ℝ) → ℝ) (e : ℝ) (h' : C(X, ℝ)) (V : C(X, ℝ) → ℝ) : ℝ :=
    2 * c * (U h + V (-g)) + (U g + U (-g)) + c ^ 2 * (V h + V (-h)) + 4 * (d + c * e) * (‖g' - g‖ + c * ‖h' - h‖)
  suffices 0 ≤ Φ d g U e h V by simpa [Φ]
  refine A.induction (P := fun d g U => 0 ≤ Φ d g U e h V) (isClosed_le (by fun_prop) (by fun_prop)) fun u u' d U a D l => ?_
  refine B.induction (P := fun e h V => 0 ≤ Φ d _ U e h V) (isClosed_le (by fun_prop) (by fun_prop)) fun w w' e V b E k => ?_
  obtain ⟨vol, H⟩ := ClosedPaths.out (W := W)
  have side (v v' : W.Weight) (r : ℝ) (f f' : C(X, ℝ)) (n : 0 ≤ r) (s : v.sys = v'.sys) (q : v.fn - v'.fn = r • f') (D : v.deg ≤ d + c * e) :
      vol v - vol v' ≤ r * (v.upper f + v'.upper f + 2 * (d + c * e) * ‖f' - f‖) := by
    obtain ⟨μ, F, i⟩ := H v v' s
    have := F.finite
    have j : ∫ x, f' x ∂μ ≤ ∫ x, (f x + ‖f' - f‖) ∂μ := integral_mono (f'.integrable_compact μ)
      ((f.integrable_compact μ).add (integrable_const _)) fun x => sub_le_iff_le_add'.1 ((f' - f).apply_le_norm x)
    rw [integral_add (f.integrable_compact μ) (integrable_const _), integral_const, F.total, Weight.add_deg, deg_congr s, smul_eq_mul] at j
    simp only [i, show ∀ x, v x - v' x = r * f' x from DFunLike.congr_fun q, integral_const_mul]
    gcongr
    nlinarith [v.add_upper v' f ▸ F.le_upper f, norm_nonneg (f' - f)]
  have n : u.deg + c * w.deg ≤ d + c * e := by gcongr
  lift c to ℝ≥0 using p
  have s1 := side (u' + c • w) (u + c • w) 1 (-g) (-(u.fn - u'.fn)) zero_le_one (by simp [a]) (by simp) (by simpa [deg_congr a])
  have s2 := side (u' + c • w') (u' + c • w) c (-h) (-(w.fn - w'.fn)) c.2 (by simp [b]) (by simp [smul_sub]) (by simpa [deg_congr a, deg_congr b])
  have s3 := side (u + c • w') (u' + c • w') 1 g (u.fn - u'.fn) zero_le_one (by simp [a]) (by simp) (by simpa [deg_congr b])
  have s4 := side (u + c • w) (u + c • w') c h (w.fn - w'.fn) c.2 (by simp [b]) (by simp [smul_sub]) (by simpa)
  simp only [← neg_sub' (_ - _ : C(X, ℝ)), norm_neg, Weight.add_upper, Weight.smul_upper] at s1 s2 s3 s4
  simp only [Φ]
  linarith [l g, l (-g), mul_le_mul_of_nonneg_left (add_le_add (l h) (by simpa using k (-g) : w.upper (-g) + w'.upper g ≤ V (-g))) c.coe_nonneg,
    mul_le_mul_of_nonneg_left (add_le_add (k h) (by simpa using k (-h) : w.upper (-h) + w'.upper h ≤ V (-h))) (sq_nonneg (c : ℝ)),
    congrArg u'.upper (neg_neg g)]

variable [T2Space X]

theorem Deg.gap (B : W.Deg h d) (e : u.sys = w.sys) (D : u.deg ≤ 5 / 4 * m) (a : m ≤ u.trap {x | h x ≤ s}) (b : m ≤ w.trap {x | t ≤ h x})
    (l : ‖u.fn - w.fn‖ ≤ M) : m * (t - s) ≤ 44 * M * d := by
  have M0 := (norm_nonneg _).trans l
  have d0 := Bound.nonneg B
  suffices ∀ r > d, m * (t - s) ≤ 44 * M * r from
    ge_of_tendsto (x := 𝓝[>] d) (((continuous_const_mul _).tendsto d).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall this)
  intro r dr
  have r0 := d0.trans_lt dr
  obtain rfl | m0 := (show 0 ≤ m by linarith [u.deg_nonneg]).eq_or_lt
  · rw [zero_mul]; positivity
  obtain st | st := le_total (t - s) 0
  · nlinarith [mul_nonneg M0 r0.le]
  set k := ((h - .const X s) ⊔ .const X 0) ⊓ .const X (t - s)
  have K : W.Deg k r := (((B.mono dr.le).sub_const s).sup 0).inf _
  have k0 (x) : 0 ≤ k x := le_min (le_max_right ..) st
  have k1 (x) : k x ≤ t - s := min_le_right ..
  have kn : ‖k‖ ≤ t - s := k.norm_le_of_abs fun x => (abs_of_nonneg (k0 x)).trans_le (k1 x)
  have D' := (deg_congr e).trans_le D
  have P := (bound_sub e D fun _ => le_rfl).path K (c := m / (8 * r)) (by positivity)
  have p1 := u.upper_le_of_le_innerMass k1 st (a.trans (u.capturedWeight_mono fun x (i : h x ≤ s) => by simp [k, i])) D st
  have p2 := w.upper_le_of_le_innerMass (g := -k) (M := 0) (s := -(t - s)) (fun x => by simpa using k0 x) (by linarith)
    (b.trans (w.capturedWeight_mono fun x (i : t ≤ h x) => neg_le_neg (show _ ≤ k x by simp [k, i]))) D' le_rfl
  set f := u.fn - w.fn
  have n (v : W.Weight) (D : v.deg ≤ 5 / 4 * m) : v.upper f + v.upper (-f) ≤ 5 / 2 * m * M := by
    nlinarith [v.upper_le_norm D f, norm_neg f ▸ v.upper_le_norm D (-f)]
  simp only [neg_neg, norm_neg] at P
  have : 0 ≤ 2 * (m / (8 * r)) * (-3 / 4 * m * (t - s) + 2 * r * M) + 5 * m * M + (m / (8 * r)) ^ 2 * (2 * r * (t - s) + 2 * r * (t - s)) := by
    refine P.trans ?_; gcongr ?_ * (?_ + _ * ?_) + ?_ + _ * (_ * ?_ + _ * ?_) <;> linarith [n u D, n w D']
  have : 0 ≤ m / (8 * r) * (44 * M * r - m * (t - s)) := by convert this using 1; field_simp; ring
  linarith [nonneg_of_mul_nonneg_right this (by positivity)]

theorem Bound.pos (B : W.Bound d h U) (p : 0 ≤ g) (c0 : 0 < c) (z : ∀ x, -c ≤ h x → g x = 0) :
    ∃ V, W.Bound d (h ⊔ 0) V ∧ V (-g) = U g + U (-g) := by
  classical
  refine ⟨fun f => if f = -g then U g + U (-g) else 2 * d * ‖f‖, ?_, by simp⟩
  refine B.induction (P := fun d h' U => ‖h' - h‖ < c → W.Bound d (h' ⊔ 0) fun f => if f = -g then U g + U (-g) else 2 * d * ‖f‖)
    (isClosed_imp (isOpen_lt (by fun_prop) (by fun_prop)) (isClosed_bound (c := fun f => by split_ifs <;> fun_prop))) (fun u w d U e D l n => ?_) (by simpa)
  convert bound_sub (u := u) (w := min u w) (by simp [e]) D fun f => ?_
  · ext; simp [← max_sub_sub_left, max_comm]
  split_ifs with q
  · have := u.upper_min w e p fun x i => z x (by have := (ContinuousMap.apply_le_norm _ x).trans n.le; simp at this; linarith)
    have k := l (-g)
    rw [neg_neg] at k
    rw [q, neg_neg]; linarith [l g, w.upper_add_neg g]
  · linarith [u.upper_le_norm D f, norm_neg f ▸ (min u w).upper_le_norm ((u.min_deg w e.ge).trans_le D) (-f)]

end Grand.CappedLatticeSystems
