import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FineSheaves.HodgeBound

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Fibres.Polytope.Broad

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Slicing FormsAsCovers.Language Real Finset Filter Topology ZeroObject FormsAsCovers.Summit.Transport FormsAsCovers.Summit.Transport.Frame FormsAsCovers.Summit.Far
open FormsAsCovers.Shear (tw twAdd twZero)
open Grand.Limit (Divisors IsConvex)
open Long (HasModulus₂ Caps IsUnder Traces)
open scoped ENNReal

abbrev Root := FormsAsCovers.Summit.Fibres.Polytope.Concave.Modulus

theorem root_nonneg (r : Root) {x : ℝ} (z : 0 ≤ x) : 0 ≤ r.f x := (r.le le_rfl zero_le_one).trans (r.mono le_rfl z)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}

variable (H) in
structure Modulus where
  r : Root
  v : Deg H
  k : ℝ
  one : 1 ≤ k

structure IsSlim (h : Deg H) (κ : Modulus H) (m : ℝ) (E : Y.Cx H) : Prop where
  under : IsUnder X h κ.v
  size : size h E ≤ m
  thin ⦃x : ℝ⦄ : x ∈ Set.Ioc 0 1 → thin (injective Y H) h (x • κ.v) E ≤ m * (κ.k * κ.r.f x)

variable (X) in
structure Tamed (t : Test H) (D : Set (P → ℝ)) (h : Deg H) (κ : Modulus H) (B ε : ℝ) : Prop where
  nonneg : 0 ≤ B ∧ 0 ≤ ε
  le ⦃Y : X.Over⦄ ⦃E : Y.Cx H⦄ ⦃m⦄ : IsFine D h E → IsSlim h κ m E → |value t E| ≤ B * size h E + ε * m

section
variable {h g : Deg H} {E F : Y.Cx H} {t : Test H} {D : Set (P → ℝ)} {κ : Modulus H} {a m n c x K B ε : ℝ}

theorem Modulus.le (κ : Modulus H) (i : x ∈ Set.Ioc 0 1) : x ≤ κ.k * κ.r.f x :=
  (κ.r.le i.1.le i.2).trans (le_mul_of_one_le_left (root_nonneg _ i.1.le) κ.one)

namespace IsSlim

variable (s : IsSlim h κ m E)
include s

theorem nonneg : 0 ≤ m := (size_nonneg ..).trans s.size

theorem mono (l : m ≤ c) : IsSlim h κ c E := ⟨s.1, s.2.trans l, fun _ i => (s.3 i).trans (mul_le_mul_of_nonneg_right l (i.1.le.trans (κ.le i)))⟩

theorem gauge (i : x ∈ Set.Ioc 0 1) : Transport.thin (injective Y H) h (x • κ.v) E + x * Transport.size h E ≤ 2 * m * (κ.k * κ.r.f x) := by
  linarith [s.thin i, mul_le_mul s.size (κ.le i) i.1.le s.nonneg]

theorem thinAt_le (c0 : c ∈ Set.Ioc 0 1) (l : IsConvex (κ.v - c • h).1) (i : x ∈ Set.Ioc 0 1) : thinAt h x E ≤ m * ((1 + cost d 1) * (κ.k * κ.r.f (x / c))) := by
  have am : IsAmple (Y.all.rich H) h := s.1.top
  have := cost_twist_constant_pos d 1; have := s.nonneg; have p := div_pos i.1 c0.1
  rw [mul_left_comm]
  obtain le | le := le_total (x / c) 1
  · have e : (x / c) • κ.v - x • h = (x / c) • (κ.v - c • h) := by rw [smul_sub, smul_smul, div_mul_cancel₀ _ c0.1.ne']
    grw [← s.thin ⟨p, le⟩]
    exact Long.thin_le_thin am.nef (e ▸ Divisors.smul_mem p.le l) (e ▸ ((Dom.of_nef (A := Y.all.rich H) (by exact l)
      (sub_add h κ.v (c • h) ▸ add_mem (show _ ∈ (Y.all.rich H).nef from s.1.2) (am.smul c0.1).nef)).smul p.le).of_le am.nef le)
  grw [Long.thinAt_le_size (by exact am) ⟨i.1.le, i.2⟩, s.size, ← one_le_mul_of_one_le_of_one_le κ.one (κ.r.one.ge.trans (κ.r.mono zero_le_one le)), mul_one]

theorem thick (am : IsAmple (Y.all.rich H) h) : IsThick E := (isThick_iff (Y := Y) (h := κ.v) s.1.1).2 <| squeeze_zero' (.of_forall fun _ => thin_nonneg ..)
  (eventually_of_mem (Ioc_mem_nhdsGT one_pos) fun _ i => (thin_le (K := 1) am.nef (show Dom (Y.all.rich H) ((1 : ℝ) • h) κ.v from (s.1.dom zero_le_one).congr) ..).trans
    (mul_le_mul_of_nonneg_left (s.thin i) (cost_twist_constant_pos d 1).le)) (by simpa using ((κ.r.lim.const_mul κ.k).const_mul m).const_mul (cost d 1))

theorem below (_ : h ∈ (Y.all.rich H).nef) (b : Below (Y.all.rich H) h c 1 F E) : IsSlim h κ (2 * c * m) F := by
  have z := b.nonneg; have := s.nonneg; have := κ.one
  refine ⟨s.1, by grw [← one_mul (Transport.size h F), b.size, s.size]; nlinarith, fun x l => thin_le_of (by have := root_nonneg κ.r l.1.le; positivity) fun y u mem => ?_⟩
  grw [← one_mul (loss ..), b.loss y l.1.le l.2 (s.1.dom l.1.le), loss_le_thin u mem, s.gauge l]; linarith

theorem change (u : IsUnder X g κ.v) (dom : Dom (Y.all.rich H) (K • h) g) : IsSlim g κ (cost d K * m) E :=
  have nef := (s.1.top (Y := Y)).nef; have := cost_twist_constant_pos d K
  ⟨u, by grw [size_le nef dom, s.size], fun _ i => by grw [thin_le nef dom, s.thin i, mul_assoc]⟩

theorem within {F} (z : 0 ≤ c) (w : Traces h c F E) : IsSlim h κ ((2 + cost d 1) * 2 * (c * m)) F := by
  have := s.nonneg; have := κ.one; have := cost_twist_constant_pos d 1
  have small : Transport.size h F ≤ c * m := by grw [w.small, s.size]
  refine ⟨s.1, small.trans (le_mul_of_one_le_left (by positivity) (by linarith)), fun x ⟨p, q⟩ => ?_⟩
  have root := κ.r.mul p.le one_le_two; have := root_nonneg κ.r p.le
  obtain l | l := le_total (2 * x) 1
  · grw [w.thin_le s.1.top s.1 ⟨p, by linarith⟩, s.gauge ⟨by positivity, l⟩, root, ← sub_nonneg]; ring_nf; positivity
  grw [Long.thin_le_size s.1.top s.1 ⟨p.le, q⟩, small, ← κ.le ⟨p, q⟩, ← show 2⁻¹ ≤ x by linarith, ← sub_nonneg]; ring_nf; positivity

theorem hasModulus_concave_of_size_le (p : 0 < n) (size : Transport.size h E ≤ n) (l : m * κ.k ≤ n * K) : HasModulus₂ h κ.v (K * κ.r.f ·) n E :=
  ⟨p, size, fun _ i => by have := root_nonneg κ.r i.1.le; grw [s.thin i, ← mul_assoc, l, mul_assoc]⟩

end IsSlim

theorem Tamed.mono (b : Tamed X t D h κ B ε) (l : B ≤ K) (e : ε ≤ c) : Tamed X t D h κ K c := ⟨⟨b.nonneg.1.trans l, b.nonneg.2.trans e⟩, fun _ E _ f s => by
  have := s.nonneg; have := size_nonneg h E
  grw [b.le f s, l, e]⟩

theorem _root_.FormsAsCovers.Summit.Far.Long.HasModulus₂.broad {v} {r : Root} (f : HasModulus₂ h v (K * r.f ·) m E) (u : IsUnder X h v) (one : 1 ≤ K) : IsSlim h ⟨r, v, K, one⟩ m E := ⟨u, f.2, f.3⟩

theorem _root_.FormsAsCovers.Summit.Far.Long.Caps.broad (k : Caps X t D h κ.v (K * κ.r.f ·) a) (a0 : 0 ≤ a) (p : 0 < ε) (l : κ.k ≤ ε * K) : Tamed X t D h κ a (a * ε) :=
  ⟨⟨a0, by positivity⟩, fun _ E m fine s => by
    have := s.nonneg; have := size_nonneg h E; have K0 : 0 < K := pos_of_mul_pos_right (by linarith [κ.one]) p.le
    refine ge_of_tendsto (f := fun x => a * (size h E + ε * m + x)) (x := 𝓝[>] 0) (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by ring)))
      (eventually_nhdsWithin_of_forall fun x (z : 0 < x) => k fine (s.hasModulus_concave_of_size_le (by positivity) (by nlinarith) ?_) trivial)
    grw [l, ← sub_nonneg]; ring_nf; positivity⟩

end

def Passes (h k : Deg H) (σ : Stability (Y.Cx H)) (θ c : ℝ) : Prop := ∀ ⦃t D κ B ε E ω⦄, Tamed X t D h κ B ε → D.Finite → (∀ Z ∈ D, 0 ≤ Z) →
  (∀ δ ∈ defects Y H D, EventuallyRemovesDefect (Y.all.rich H) σ θ k δ E) → σ.Between (θ - π / 3) (θ + π / 3) E → IsSlim h κ ω E → |value t E| ≤ c * (B * size h E + ε * ω)

set_option maxHeartbeats 800000 in
theorem eventually_passes (d : ℕ) [NeZero d] (C : ℝ) {z : Fin (d + 1) → ℂ} (sum : ∑ n, z n = 1) : ∀ᶠ m : ℕ in atTop, ∀ θ, cos θ ≠ 0 → ∀ᶠ c in atTop,
    ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {h} {σ : Stability (Y.Cx H)}, X.IsBig H → IsAmple (Y.all.rich H) h →
      IsSharp (Y.all.rich H) ((m : ℝ) • h) C z σ → ∀ ξ > (0 : ℝ), Passes h (ξ • (m : ℝ) • h) σ θ c := by
  obtain ⟨k, long⟩ := exists_nat_ge (d + 1 : ℝ)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ), tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * (C * ((d + 5) * (26 * k + (26 * k + 1 + d)))))]
    with m m1 coarse θ angle
  obtain ⟨u, deg, v, inv⟩ := exists_quot d (p := .X ^ (26 * k + 1) * turned z m θ) (by simpa [eval_turned sum] using angle) 1
  obtain ⟨a, ha⟩ : ∃ a, a = (d + 1) * (3 + cost d 1) * (2 * (cost d 1 * (lensCostConstant d C * cost d m)) * cost d (26 * k + 1 + d)) := ⟨_, rfl⟩
  filter_upwards [eventually_ge_atTop ((∑ i : Fin (d + 1), |u.coeff i|) * ((2 + cost d 1) * 2 * a))] with c large P _ X Y H h σ big am f ξ p t D κ B ε E ω bound fin pos cures b slim
  have C1 := f.one_le; have c₁ := cost_twist_constant_pos d 1
  have a0 : 0 ≤ a := by have := cost_twist_constant_pos d d; have := cost_twist_constant_pos d m; have := cost_twist_constant_pos d (26 * k + 1 + d); have := Frame.slope_pos d; rw [ha, lensCostConstant]; positivity
  have defect : ∀ δ ∈ defects Y H D, IsDefect .univ δ := Set.forall_mem_insert.2 ⟨isDefect_field trivial, Set.forall_mem_image.2 fun _ _ => isDefect_support (Set.mem_univ _) _⟩
  choose F fine chi within using fun i : Fin (d + 1) => have l := i.is_le
    Long.IsLimit.exists_fine (γ := 1) ((Along.isLimit_of (K := 26 * k) (U := 26 * k + 1 + d) (s := 26 * k + 1 + i) f am (moves Y H) m1 (((fin.preimage Subtype.val_injective.injOn).image _).insert _) defect p cures b angle
      (by positivity) (by norm_cast; omega) (by norm_cast; omega) (by push_cast; grw [l, ← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith)).imp
        fun _ => .imp fun _ => .imp fun _ => .imp_left fun k n => (k n).imp_right (.imp_left Along.neat_translatedDefects_one)) big am (slim.thick am) (T := .univ)
        (Set.forall_mem_insert.2 ⟨Long.isDefect_turn (defect _ (.inl rfl)), fun _ m => defect _ (.inr m)⟩) pos long
  have same : E.obj.chi = ∑ i : Fin (d + 1), u.coeff i • op h (.X ^ (26 * k + 1 + i) * turned z m θ) E.obj.chi := by
    have : op h (u * (.X ^ (26 * k + 1) * turned z m θ)) E.obj.chi = op h 1 E.obj.chi :=
      sub_eq_zero.1 (by rw [← _root_.sub_apply, ← map_sub, inv, mul_comm, map_mul]; exact (congrArg (op h v) (op_chi am.nef E)).trans (map_zero _))
    rw [map_one, u.as_sum_range' _ deg, sum_mul, map_sum, _root_.sum_apply, sum_range] at this
    exact this.symm.trans (sum_congr rfl fun n _ => by rw [← Polynomial.smul_X_eq_monomial, smul_mul_assoc, map_smul, ← mul_assoc, ← pow_add, add_comm n.1]; rfl)
  have k1 : (1 : ℝ) ≤ k := by linarith only [long, d.cast_nonneg (α := ℝ)]
  obtain ⟨B0, ε0⟩ := bound.nonneg
  have ω0 := slim.nonneg; have s0 := size_nonneg h E
  rw [value, chi_eq_of_range (F := F) (u := (u.coeff ·)) (E := E) (am.smul (one_pos.trans_le k1)) fun g i => by
    rw [congrFun same g, Finset.sum_apply]; exact sum_congr rfl fun j _ => by rw [chi j g i]; rfl, map_sum]
  grw [abs_sum_le_sum_abs, ← large, mul_assoc, sum_mul]
  refine sum_le_sum fun i _ => ?_
  have w := ha ▸ within i
  rw [map_smul, smul_eq_mul, abs_mul]
  refine mul_le_mul_of_nonneg_left ((bound.le ((fine i).of_subset fun _ e => Dom.of_le (x := 1) e.nef e.congr k1) (slim.within a0 w)).trans ?_) (abs_nonneg _)
  grw [w.small]; linarith only [show 0 ≤ (3 + 2 * cost d 1) * a * B * size h E by positivity]

end FormsAsCovers.Summit.Fibres.Polytope.Broad
