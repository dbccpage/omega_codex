import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Layers.Thickening
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.EnlargedPolarisation.RegularCombination

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Layers
open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Transport Transport.Frame Transport.Seeds
open Summit.Model (dim reach)
open Summit.Model.Over hiding IsOver loss thin ground
open RamanujanBound (elen)

variable {P P' : Type} [Divisors P] [Divisors P'] {d d' n : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'} {π : (P → ℝ) → P' → ℝ} {Y : X'.Over} {A : P → ℝ}
  {H : (convex P').Convex} {M : Y.Mod H} {a b v V : Deg H} {m r c : ℝ}

open Finset RamanujanBound Ram Language.Thick in
theorem thin_rounding {h K θ} (L : Rounding (Y.all.axes H) {a | Dom (Y.all.rich H) ((K : ℝ) • h) a} M) (am : IsAmple (Y.all.rich H) h) (l : d' + 1 ≤ K)
    (e : Dom (Y.all.rich H) ((θ : ℝ) • h) v) (p : 0 ≤ θ) (q : θ ≤ 1) (r0 : 0 ≤ r) (k : ∀ n ∈ range (d' + 1), Kernels M (n • h) v r) :
    thin (injective Y H) h v L.cx ≤ (d' + 1) * (2 * r + slope d' * (θ * size h L.cx)) := by
  have := slope_pos d'; have := size_nonneg h L.cx
  refine thin_le_units (by positivity) fun s i u => ?_
  refine (sum_le_card_nsmul _ _ _ fun n m => ?_).trans_eq (by rw [card_range, nsmul_eq_mul, Nat.cast_succ])
  obtain ⟨a, b⟩ := dom_row am.nef m l (e.of_le am.nef q)
  have near := le_of_abs_le (abs_tw_le am (GenericFibreTheory.Test.additive_chi (n • h)) zero_le_one (fun F : Y.Cx H => by
    have := abs_chi_le F (n • h); have := len_nonneg ((coh 0 F).obj (n • h))
    grw [one_mul, size_eq_sum, ← single_le_sum (fun _ _ => Tests.Mods.row_nonneg) m]; unfold irreg at *; grind) p q e L.cx)
  have k := k n m s i u
  rw [chi_shift, L.chi_eq a, L.chi_eq b] at near
  rw [Model.reach, add_sub_cancel_left, ← gauge_eq, ← erank_eq, dim] at k
  rw [L.lossAt_eq a b]; linarith

theorem exists_spread_two (d' l : ℕ) [NeZero d'] [NeZero l] : ∃ K ≥ (1 : ℝ), ∀ ⦃P P' : Type⦄ [Divisors P] [Divisors P'] ⦃d⦄ ⦃X : Summit.Model P d⦄ ⦃X' : Summit.Model P' d'⦄ ⦃π A B⦄
    ⦃f : Under X X' π⦄, Spreads f l A B →
    ∀ ⦃Y : X'.Over⦄ ⦃H⦄ ⦃h v : Deg H⦄ ⦃D⦄ ⦃E : Y.Cx H⦄, X'.IsBig H → IsAmple (Y.all.rich H) h → (∀ Z ∈ D, 0 ≤ Z) → IsFine D (K • h) E → Dom (Y.all.rich H) h v → B ≤ v.1 →
    ∃ (Y' : X'.Over) (F : Y'.Cx H), IsFine D h F ∧ F.obj.chi = E.obj.chi ∧ size h F = size h E ∧ ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ r ≥ 0,
      (∀ s ∈ (f.under Y).all.sec (x • A), IsUnit s → loss h (x • v) (Y.all.of (x • v) s) E ≤ r) → ∀ R ≥ (1 : ℝ), v.1 ≤ R • B → ∀ n > (0 : ℕ), ∀ y ≥ 0,
        y * R * (10 * n) ^ l ≤ x → thin (injective Y' H) h (y • v) F ≤ K * (r + size h E / n) := by
  have d0 := d'.cast_nonneg (α := ℝ); have := cost_twist_constant_pos d' (d' + 1); have := slope_pos d'
  obtain ⟨C, C1, hC⟩ : ∃ C : ℝ, 1 ≤ C ∧ 676 ^ 2 ^ l = C := ⟨_, one_le_pow₀ (by simp), rfl⟩
  have more := le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ 2 * (d' + 1)) C1
  obtain ⟨K, range, steep⟩ := exists_ge_ge (13 * (C * (2 * (d' + 1))) : ℝ) ((d' + 1) * (4 * 2 ^ l * cost d' (d' + 1) + slope d'))
  refine ⟨K, by linarith, fun P P' _ _ d X X' π A B f spreads Y H h v D E big am pos fine under low => ?_⟩
  have part {x : ℝ} (p : 0 ≤ x) : Dom (Y.all.rich H) (x • h) (x • v) := ⟨smul_add x h v ▸ (Y.all.rich H).nef.smul_mem p under.1, smul_sub x h v ▸ (Y.all.rich H).nef.smul_mem p under.2⟩
  have B0 := spreads.le.1.trans spreads.le.2
  obtain ⟨M, scales, lat, o, thick, -⟩ := IsFine.exists_module (h := (K / 13) • h) (D := D) (E := E) (by convert fine using 1; module) (am.smul (by linarith))
  replace o a (i : Dom (Y.all.rich H) (K • h) a) := o a i.congr
  obtain ⟨Y', M', keeps, main⟩ := spreads.out big lat (thick _)
  rw [hC] at keeps
  have wide := (am.smul (x := d' + 1) (by positivity)).smul two_pos
  have up {a} (i : Dom (Y.all.rich H) ((13 : ℝ) • C • (2 : ℝ) • (d' + 1 : ℝ) • h) a) : Dom (Y.all.rich H) (K • h) a :=
    .of_le (x := 13 * (C * (2 * (d' + 1)))) am.nef i.congr range
  obtain ⟨L⟩ := (keeps.exact wide (fun a i => o a (.of_le (x := C * (2 * (d' + 1))) am.nef i.congr (by linarith)))
    (ready scales (wide.smul (x := C) (by linarith)) (fine.of_subset @up) fun a i => o a (up i)).2).rounding (am.smul (by positivity))
      fun a _ => have := keeps.space a; Rk_ne_top Module.Finite.fg_top _
  obtain ⟨good, chi, same, -⟩ := keeps.fine scales am fine pos o L le_rfl (by linarith)
  refine ⟨Y', L.cx, good, funext chi, same, fun x ⟨x0, x1⟩ r r0 units R R1 high n n0 y y0 small => ?_⟩
  have n1 : (1 : ℝ) ≤ n := mod_cast n0
  have E0 := size_nonneg h E
  have tiny {z : ℝ} (i : z ≤ (10 * n) ^ l) : y * z ≤ x := small.trans' (by grw [i]; gcongr; exact le_mul_of_one_le_right y0 R1)
  have yn := tiny (z := n) (.trans (by linarith) (le_self_pow₀ (by linarith) (NeZero.ne l)))
  have y3 : 0 ≤ (3 ^ l)⁻¹ * x - y := sub_nonneg.2 ((le_inv_mul_iff₀' (by positivity)).2 (tiny (by gcongr; linarith)))
  refine (thin_rounding L (r := 2 ^ l * (cost d' (d' + 1) * r + 2 * (cost d' (d' + 1) * size h E) / n)) am le_rfl (part y0) y0 (by nlinarith only [yn, x1, n1, y0]) (by positivity) fun k i s mem unit => ?_).trans ?_
  · have k1 : (k : ℝ) ≤ d' := mod_cast Finset.mem_range_succ_iff.1 i
    have loses := main (a := k • h) (V := x • v) (r := cost d' (d' + 1) * r) (m := cost d' (d' + 1) * size h E) x0 n0 (smul_le_smul_of_nonneg_left low x0.le)
      fun t ⟨t0, t1⟩ => by
        have dom : Dom (Y.all.rich H) ((d' + 1 : ℝ) • h) (k • h + t • x • v) :=
          .of_le (x := k + t * x) am.nef ((Dom.refl ((Y.all.rich H).nef.smul_mem (k.cast_nonneg (α := ℝ)) am.nef)).add (part (mul_nonneg t0 x0.le))).congr (by nlinarith)
        exact ⟨o _ (dom.of_le am.nef (by linarith)), dim_le_size scales am dom, fun s m u => (le_reach (by grw [loss_le_loss scales am dom, units s m u])).1⟩
    obtain ⟨o, -, loses⟩ := loses 0 (by simp)
    rw [zero_smul, add_zero] at o loses
    grw [loses s (Y'.sec_le (by grw [Submodule.coe_smul, high, smul_smul]; exact smul_le_smul_of_nonneg_right ((le_div_iff₀ (by positivity)).2 small) B0) mem) unit,
      ← Model.reach_mul_le (b := k • h + y • v) (c := k • h + (3 ^ l : ℝ)⁻¹ • x • v) o.finite (by rwa [add_sub_cancel_left])
        (Y'.all.one ((smul_nonneg y3 (B0.trans low)).trans_eq (by push_cast; module))), one_mul, sub_le_self _ (by positivity)]
  grw [same, ← steep, show y ≤ 1 / n from (le_div_iff₀ (by positivity)).2 (yn.trans x1), mul_assoc _ (_ + _)]
  gcongr _ * ?_
  simp only [div_eq_mul_inv]; linarith only [show 0 ≤ (2 * 2 ^ l * cost d' (d' + 1) + slope d') * r by positivity]

end FormsAsCovers.Summit.Layers

namespace FormsAsCovers.Summit.Far.Long
open Filter Topology Set Transport Layers Wider
open Grand.Limit (Divisors IsConvex)

theorem loss_wider {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H} {h u G : Deg H} {s} {E : Y.Cx H} (nef : h ∈ (Y.all.rich H).nef)
    (dom : Dom (Y.all.rich H) ((1 : ℝ) • h) u) (m : s ∈ Y.all.sec u) (G0 : 0 ≤ G.1) :
    loss h (u + G) (Y.all.of (u + G) s) E ≤ (1 + (d + 1) * cost d (d + 1)) * (loss h u (Y.all.of u s) E + along h G E) := by
  have := cost_twist_constant_pos d (d + 1); have := loss_nonneg h u (Y.all.of u s) E; have := loss_nonneg h G (Y.all.of G 1) E
  nth_rw 1 [← one_mul s]
  grw [Tests.Filtration.of_mul (Y.all.one G0) m (add_comm G u), loss_eq_sum, Finset.sum_le_sum (g := fun n => lossAt (n • h) (n • h + u) (Y.all.of u s) E + cost d (d + 1) * along h G E) fun n i => ?_]
  · rw [Finset.sum_add_distrib, ← loss_eq_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, along]; push_cast
    linarith [show 0 ≤ (d + 1) * cost d (d + 1) * loss h u (Y.all.of u s) E by positivity]
  rw [← add_assoc]
  exact (lossAt_mul (b := n • h + u) (by simpa using Tests.Filtration.of_mem u s) ..).trans (add_le_add le_rfl (cost_lossAt_le_const_mul_loss nef (Frame.dom_row nef i le_rfl dom).2 ..))

theorem Caps.spread (d l : ℕ) [NeZero d] [NeZero l] : ∃ c ≥ (1 : ℝ), ∀ ⦃ω⦄, Tendsto ω (𝓝[>] 0) (𝓝 0) → ∀ R ≥ (1 : ℝ), ∃ ϖ, Tendsto ϖ (𝓝[>] 0) (𝓝 0) ∧
    ∀ ⦃P₀ P : Type⦄ [Divisors P₀] [Divisors P] ⦃d₀⦄ ⦃X₀ : Summit.Model P₀ d₀⦄ ⦃X : Summit.Model P d⦄ ⦃π A B⦄ ⦃f : Under X₀ X π⦄ ⦃H⦄ ⦃h u G : Deg H⦄ ⦃t D a⦄, Spreads f l A B →
      X.IsBig H → IsAmple (X.self.all.rich H) h → AreSmall X.self D (c⁻¹ • h) → IsUnder X h u → Dom (X.self.all.rich H) h G → Dom (X.self.all.rich H) h (u + G) → 0 ≤ G.1 →
      π A ≤ u.1 → (u + G).1 ∈ Icc B (R • B) → 0 ≤ a → Caps X t D h (u + G) ϖ a →
        Caps X t D h u ω (c * (a * c)) fun (_ : X.Over) E m => ∀ θ ∈ Ioc (0 : ℝ) 1, along h (θ • G) E ≤ m * ω θ := by
  obtain ⟨K, K1, spread⟩ := exists_spread_two d l
  obtain ⟨c, longer, c1⟩ := ((exists_longer d K).and (eventually_ge_atTop 1)).exists
  have := cost_twist_constant_pos d 1; have := cost_twist_constant_pos d (d + 1)
  refine ⟨c, c1, fun ω lim R R1 => ?_⟩
  let e (n : ℕ) : ℝ := K * ((1 + (d + 1) * cost d (d + 1)) * (|next d ω (n + 1)⁻¹| + (|ω (n + 1)⁻¹| + (n + 1 : ℝ)⁻¹)) + (n + 1 : ℝ)⁻¹)
  let g (y : ℝ) (n : ℕ) := e n + (1 + cost d 1) * (|y| * R * (10 * (n + 1)) ^ l * (n + 1))
  have pos y n : 0 ≤ g y n := by positivity
  have low y : BddBelow (range (g y)) := ⟨0, forall_mem_range.2 (pos y)⟩
  have inv : Tendsto (fun n : ℕ => (n + 1 : ℝ)⁻¹) atTop (𝓝[>] 0) := tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have zero : Tendsto e atTop (𝓝 0) := have i := inv.mono_right nhdsWithin_le_nhds
    (((((tendsto_next lim).comp inv).abs.add ((lim.comp inv).abs.add i)).const_mul _).add i |>.const_mul K).trans_eq (by simp)
  refine ⟨(⨅ n, g · n), tendsto_order.2 ⟨fun _ k => .of_forall fun y => k.trans_le (le_ciInf (pos y)), fun ε k => ?_⟩,
    fun P₀ P _ _ d₀ X₀ X π A B f H h u G t D a spreads big am small under dG dom G0 le box a0 caps Y E m fine firm ends => ?_⟩
  · obtain ⟨n, k⟩ := (zero.eventually_lt_const k).exists
    exact nhdsWithin_le_nhds ((((show Continuous (g · n) by fun_prop).tendsto' 0 (e n) (by simp [g])).eventually_lt_const k).mono fun y => (ciInf_le (low y) n).trans_lt)
  have m0 := firm.pos
  refine (longer (E := E) (h := h) (r := a * (c * m)) big am small fine (by positivity) fun F fine traces => ?_).trans_eq (by ring)
  have new := HasModulus₂.traces (b := 1) am firm traces under (by positivity) one_pos (by simp) (by simp)
  rw [mul_one] at new
  obtain ⟨Y', Q, good, chi, same, main⟩ := spread spreads (E := F) (h := h) (v := u + G) big am (small · · |>.1) fine dom box.1
  rw [value, ← chi]
  refine caps good ⟨new.pos, same ▸ new.small, fun y ⟨y0, y1⟩ => (div_le_iff₀' new.pos).1 (le_ciInf fun n => (div_le_iff₀' new.pos).2 ?_)⟩ trivial
  have part {x : ℝ} {v} (p : 0 ≤ x) (k : Dom (X.self.all.rich H) h v) : Robustness.Covers.In x h (x • v) :=
    ⟨(Robustness.Covers.Cvx.smul (a := h + v) k.1 p).congr, (Robustness.Covers.Cvx.smul (a := h - v) k.2 p).congr⟩
  obtain near | far := le_total (y * R * (10 * (n + 1)) ^ l) (n + 1 : ℝ)⁻¹
  swap
  · grw [Transport.thin_le_size (A := Y'.all.rich H) (K := 1) am.nef ((part y0.le dom).mono am.nef y1), same, new.small, mul_comm]
    refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le (by positivity) ?_) new.pos.le
    grw [abs_of_pos y0, ← far, inv_mul_cancel₀ (by positivity), mul_one]
  have i : (n + 1 : ℝ)⁻¹ ∈ Ioc 0 1 := ⟨by positivity, inv_le_one_of_one_le₀ (by simp)⟩
  refine (main _ i ((1 + (d + 1) * cost d (d + 1)) * (c * m * |next d ω (n + 1)⁻¹| + c * (m * |ω (n + 1)⁻¹| + (n + 1 : ℝ)⁻¹ * m))) (by positivity) (fun s ms us => ?_) R R1 box.2 (n + 1) n.succ_pos y y0.le
    (mod_cast near)).trans (le_of_le_of_eq (b := c * m * e n) (by grw [new.small]; unfold e; push_cast; apply le_of_eq; ring) rfl |>.trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) new.pos.le))
  generalize (n + 1 : ℝ)⁻¹ = x at i ms
  have x0 := i.1; have G0 : 0 ≤ (x • G).1 := smul_nonneg x0.le G0
  replace ms : s ∈ Y.flat.all.sec ↑(x • u) := Y.flat.sec_le ((f.isPull.linear.map_smul ..).trans_le (smul_le_smul_of_nonneg_left le x0.le)) (f.mem ms)
  have first := (loss_le_thin (U := injective Y.flat H) ⟨_, s, ms, us, rfl⟩ (Tests.Filtration.of_mem ..)).trans (new.thin x i)
  have second := traces.terms ⟨x0.le, i.2⟩ (part x0.le dG) (.one G0) fun _ => ends x i
  grw [firm.small] at second
  grw [← le_abs_self, ← le_abs_self, ← first, ← second, smul_add]
  exact loss_wider am.nef ((part x0.le (Dom.of_nef under.1.nef under.2)).mono am.nef i.2) ms G0

end FormsAsCovers.Summit.Far.Long
