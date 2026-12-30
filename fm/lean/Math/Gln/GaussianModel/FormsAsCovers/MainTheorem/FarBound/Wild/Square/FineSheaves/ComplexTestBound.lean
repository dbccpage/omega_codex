import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FineSheaves.ModulusApproximation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FineSheaves.ComplexThickness

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Far.Fine

open Grand.Limit (Divisors IsConvex)
open RamanujanBound Filter Topology Robustness.Values Transport Transport.Frame
open Long (Caps IsUnder)
open Summit.Near (EvenSiteBaseChange)
open FormsAsCovers.Shear (tw twAdd)
open Fibres.Polytope.Along (IsSlim Tamed)
open Products.Rough (IsTame)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {h v : Deg H}

theorem caps_change {t D w} {a k θ : ℝ} (caps : Caps X t D h v ((1 + cost d 1) * k / √θ * √·) a) (u : IsUnder X h v) (top : IsUnder X h w) (one : 1 ≤ k) (θ0 : 0 < θ)
    (dom : IsConvex (w - θ • v).1) : Caps X t D h w (k * √·) a := fun Y E m fine firm _ => caps fine ⟨firm.1, firm.2, fun y i => by
  have am : IsAmple (Y.all.rich H) h := u.top
  have := firm.1; have := cost_twist_constant_pos d 1; have p := div_pos i.1 θ0
  rw [div_mul_eq_mul_div, mul_div_assoc, ← Real.sqrt_div i.1.le, mul_assoc, mul_left_comm]
  obtain l | l := le_total (y / θ) 1
  · have e : (y / θ) • w - y • v = (y / θ) • (w - θ • v) := by rw [smul_sub, smul_smul, div_mul_cancel₀ _ θ0.ne']
    exact (Long.thin_le_thin am.nef (e ▸ Divisors.smul_mem p.le dom) (e ▸ ((Dom.of_nef (A := Y.all.rich H) (by exact dom)
      (sub_add h w (θ • v) ▸ add_mem (show _ ∈ (Y.all.rich H).nef from top.2) (u.1.smul θ0).nef)).smul p.le).of_le am.nef l)).trans
      (mul_le_mul_of_nonneg_left (firm.3 _ ⟨p, l⟩) (by positivity))
  grw [Long.thin_le_size u.top u ⟨i.1.le, i.2⟩, firm.2, ← one_le_mul_of_one_le_of_one_le one (Real.one_le_sqrt.2 l), mul_one]⟩ trivial

theorem tamed_of_deep {l : Filter ι} {H : ι → _} {h : ∀ i, Deg (H i)} {t D} {ε : ℝ} (deep : Deep X l t D h 1) (p : ε ∈ Set.Ioc 0 1) :
    ∀ᶠ i in l, Tamed X (t i) (D i) (h i) ⟨h i, 1, le_rfl⟩ 2 ε := by
  obtain ⟨J, _, b, y, w, sum, bound⟩ := deep (ω := (2 * √·)) (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) _ p.1
  refine bound.mono fun i bound => ⟨⟨zero_le_two, p.1.le⟩, fun Y E m fine s => (bound fine).trans (add_le_add
    (mul_le_mul_of_nonneg_right (by linarith only [p.2]) (size_nonneg ..)) (le_trans ?_ (mul_le_mul_of_nonneg_right sum s.nonneg)))⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => (mul_le_mul_of_nonneg_left (s.gauge ⟨w.pos j, (w.le j).trans p.2⟩) (w.nonneg j)).trans_eq (by ring)

def Rounds (D : Set (P → ℝ)) (h : Deg H) (K c : ℝ) (Q : Y.Cx H) : Prop := ∀ (t : Test H) ⦃r⦄, 0 ≤ r → (∀ F : Y.flat.Cx H, IsFine D (K • h) F → size h F ≤ c * size h Q →
  (∀ ⦃v y⦄, IsUnder X h v → y ∈ Set.Ioc (0 : ℝ) 2⁻¹ → thin (injective _ H) h (y • v) F ≤ c * (thin (injective Y H) h ((2 * y) • v) Q + 2 * y * size h Q)) → |value t F| ≤ r) →
    |value t Q| ≤ c * r

variable [NeZero d]

theorem exists_rounds {C : ℝ} {z : Fin (d + 1) → ℂ} (one : 1 ≤ C) (sum : ∑ n, z n = 1)
    (all : ∀ (i : Case d) (h : i.G), IsAmple i.A h → ∃ σ : Stability (i.𝔸.Mod i.c.R), IsSharp i.A h C z σ) (o k : ℕ) (K : ℝ) : ∀ᶠ c in atTop,
    ∀ ⦃P : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄ ⦃Y : X.Over⦄ ⦃H⦄ ⦃h : Deg H⦄ ⦃σ D⦄ ⦃Q : Y.Cx H⦄, X.IsBig H → IsSharp (Y.all.rich H) h C z σ → AreSmall Y D (tiny d C • h) →
      IsThick Q → (kind Y H D).Has h Q → IsTestObject C h σ ((tw _ _ (o • h)).obj Q) → Rounds D h K c ((tw _ _ (-(k • h))).obj Q) := by
  obtain ⟨c₀, I, _, u, traces⟩ := Long.exists_traces d (K + (o + k : ℕ)) one sum all
  have c₁ := cost_twist_constant_pos d (o + k : ℕ)
  filter_upwards [eventually_ge_atTop (∑ i, |u i|), eventually_ge_atTop (cost d (o + k : ℕ) * (|c₀| * cost d (o + k : ℕ)))] with c l₁ l₂ P _ X Y H h σ D Q big f small thick has probe t r r0 bound
  have nef := f.ample.nef
  obtain ⟨up, down⟩ := dom_nsmul nef (o + k)
  obtain ⟨F, fine, chi⟩ := traces (γ := 1) big f small (by
    have key f (e : f = RingHom.id Y.Cᵐᵒᵖ) : (fun M : Y.Mod H => offField (M.map (ModuleCat.restrictScalars f))) = offField := by subst e; rfl
    have := probe.2.seen f probe.1 small fun g m => (sec_twist _).2 (sec_of_has has m)
    rwa [defects, ← key (MulSemiringAction.toRingHom (Equiv.Perm GaussianFoundations.Site) Y.C 1).op (by ext; simp)] at this) probe.1 (thick.twist _)
  have e : (o + k) • h + -(k • h) = o • h := by module
  rw [value, show ((tw _ _ (-(k • h))).obj Q).obj.chi = ∑ i, u i • ((tw _ _ (-((o + k) • h))).obj (F i)).obj.chi from funext fun a => by
    have := congrFun chi (a + -((o + k) • h))
    simp only [chi_shift, Finset.sum_apply, Pi.smul_apply] at this ⊢
    exact (congrArg _ (by module)).trans this, map_sum]
  grw [Finset.abs_sum_le_sum_abs, ← l₁, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have w := (fine i).2.mono (le_abs_self c₀); have := size_nonneg h ((tw _ _ (-(k • h))).obj Q)
  rw [map_smul, smul_eq_mul, abs_mul]
  refine mul_le_mul_of_nonneg_left (bound _ (IsFine.twisted (add_smul K _ h ▸ (fine i).1) down) ?_ fun v y under m => ?_) (abs_nonneg _)
  · grw [size_tw (A := Y.flat.all.rich H) nef down, w.small, size_twists nef up e, ← l₂]; linarith only
  have := thin_nonneg (injective Y H) h ((2 * y) • v) ((tw _ _ (-(k • h))).obj Q); have := m.1
  have back : thin (injective Y H) h ((2 * y) • v) ((tw _ _ (o • h)).obj Q) ≤ cost d (o + k : ℕ) * thin (injective Y H) h ((2 * y) • v) ((tw _ _ (-(k • h))).obj Q) :=
    thin_le_of (by positivity) fun s a b => by grw [← (isSize_loss ..).iso (twAdd ((add_comm ..).trans e) Q), loss_tw nef up, loss_le_thin a b]
  grw [thin_tw (A := Y.flat.all.rich H) nef down, w.thin_le under.top under m, back, size_twists nef up e, ← l₂]; linarith only

variable (d) in
set_option maxHeartbeats 800000 in
theorem exists_value : ∃ (K : ℕ) (L : ℝ), ∃ δ₀ > (0 : ℝ), ∀ b > 0, ∃ c > 0, ∀ ⦃P : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄ ⦃Y : X.Over⦄ ⦃H : (convex P).Convex⦄ [Fact (X.IsBig H)]
    ⦃𝕋 : EvenSiteBaseChange Y⦄ ⦃Γ : Bed H 𝕋⦄ ⦃h v t D M Q⦄ ⦃η δ m a ε x : ℝ⦄, IsAmple (Y.all.rich H) h → IsSlight X h v → AreSmall Y D (δ₀ • h) → δ ∈ Set.Ioc 0 δ₀ → 0 ≤ a →
    Caps X t D h v ((δ ^ 2 / 2)⁻¹ * √·) a → Tamed X t D h ⟨h, 1, le_rfl⟩ 2 ε → Γ.IsFree → IsConverted Γ h D K η M Q → Rounds D h L b Q → IsTame h 1 x Q → 0 < η →
    m ∈ Set.Ioc 0 x → size h Q ≤ m → (∀ n ∈ Set.Icc 1 (K + (d + 2)), FillsRow ((rowModuleFunctor _ _).obj M) v (n • h - v) (n • h) (.ofReal η) ∧ len (M.obj (n • h)) + η ≤ m) →
      |value t Q| ≤ c * ((a + δ) * m + η + ε * x) := by
  obtain ⟨L, -, δ₀, p, c, c0, floor⟩ := exists_floor d
  obtain ⟨K, C, C0, main⟩ := exists_thin d
  have c₁ := cost_twist_constant_pos d 1
  refine ⟨K, L, min δ₀ 2⁻¹, by positivity, fun b b0 => ⟨b * (c * (b * (2 * C + 3 + 2 * cost d 1))), by positivity,
    fun P _ X Y H big 𝕋 Γ h v t D M Q η δ m a ε x am slight small ⟨δ0, δ1⟩ a0 caps prior free conv rounds tame η0 ⟨m0, mx⟩ le fills => ?_⟩⟩
  obtain ⟨δ1, half⟩ := le_min_iff.1 δ1
  have x0 := m0.trans_le mx; have ε0 := prior.nonneg.2
  have sq : δ ^ 2 ≤ δ := by nlinarith only [δ0, half]
  have under : IsUnder X h v := ⟨slight.ample, slight.dom⟩
  replace main := main am slight free conv η0 ⟨δ0, half⟩ le fills
  refine (rounds t (r := c * (a * (b * m) + 2 * (b * (C * (η + δ * m) + δ * m) + δ / 2 * (b * m)) + ε * (2 * (1 + cost d 1) * (b * x)))) (by positivity) fun F fine size thins =>
    (floor (θ := δ ^ 2 / 2) (m := b * m) (M := 2 * (1 + cost d 1) * (b * x)) (ρ := b * (C * (η + δ * m) + δ * m)) big.out under (small_of_le small am.nef (min_le_left ..))
      ⟨by positivity, by linarith only [sq, δ0, δ1]⟩ a0 caps prior fine ⟨by positivity, (mul_le_mul_of_nonneg_left mx b0.le).trans
        (le_mul_of_one_le_left (by positivity) (by linarith only [c₁]))⟩ (size.trans (by gcongr)) (fun y ⟨y0, y1⟩ => ?_) ?_).trans (by gcongr)).trans ?_
  · obtain l | l := le_total y 2⁻¹
    · refine (thins (Long.isUnder_self under.top) ⟨y0, l⟩).trans ((mul_le_mul_of_nonneg_left (tame (2 * y) ⟨by positivity, by linarith only [l]⟩) b0.le).trans ?_)
      rw [Real.rpow_one]; linarith only [show 0 ≤ y * cost d 1 * b * x by positivity]
    grw [Long.thinAt_le_size under.top ⟨y0.le, y1⟩, size, le, mx, ← l]; linarith only
  · grw [thins under ⟨by positivity, by linarith only [sq, δ0, half]⟩, mul_div_cancel₀ _ two_ne_zero, main, le, sq]
  rw [← sub_nonneg]; ring_nf; positivity

end FormsAsCovers.Summit.Far.Fine
