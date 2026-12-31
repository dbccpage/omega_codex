import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FineSheaves.Splitting
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FineSheaves.PolytopeNormBounds

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Far.Fine

open CategoryTheory RamanujanBound RamanujanBound.Axes Grand.GradedComplexes Transport Filter Topology Robustness Robustness.Hodge Set
open Long (HasModulus₂ Caps IsUnder)
open Grand.Limit (Divisors IsConvex)
open Fibres.Polytope (smallRankExponent IsFaint isFaint_of)
open Fibres.Polytope.Along (IsSlim Tamed Holds)
open FormsAsCovers.Tests.Filtration (of_mem)
open RamanujanBound RamanujanBound.Axes Transport Filter Topology Robustness.Hodge Robustness.InteriorAlongRays Polytopes
open Grand.Limit (Divisors IsConvex)
open Fibres.Polytope (smallRankExponent)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}

theorem along_le_thin {h g v : Deg H} {K : ℝ} (n : h ∈ (Y.all.rich H).nef) (pos : 0 ≤ g.1) (dom : Dom (Y.all.rich H) (K • h) g) (c : IsConvex v.1)
    (l : Dom (Y.all.rich H) ((1 : ℝ) • h) v) (eff : X.Effective (v.1 - g.1)) (E : Y.Cx H) : loss h g (Y.all.of g 1) E ≤ (1 + cost d (K + 1)) * Transport.thin (injective Y H) h v E := by
  obtain ⟨t, unit, k⟩ := eff Y
  have m : t ∈ Y.all.sec v := one_mul t ▸ k.mem (D := v.1) c (by simpa) (Y.all.one le_rfl)
  have := cost_twist_constant_pos d (K + 1)
  grw [← loss_le_thin (U := injective Y H) ⟨_, _, m, unit, rfl⟩ (of_mem ..)]
  exact loss_le_of_broad n pos (dom.sub l).congr m k E

theorem exists_root (c : ℝ) : ∃ θ ∈ Ioc (0 : ℝ) 1, c * √θ ≤ 1 := (Eventually.and (Ioc_mem_nhdsGT one_pos)
  (nhdsWithin_le_nhds (((Real.continuous_sqrt.tendsto 0).const_mul c).eventually_le_const (by simp)))).exists

theorem caps_of_deep {l : Filter ι} {H : ι → _} {h v : ∀ i, Deg (H i)} {t D} {a₀ a x k : ℝ} (deep : Transport.Deep X l t D h a₀) (z : 0 ≤ a₀) (lt : a₀ < a) (x0 : x ∈ Ioc 0 1)
    (one : 1 ≤ k) (u : ∀ᶠ i in l, IsUnder X (h i) (v i) ∧ IsConvex (v i - x • h i).1) : ∀ᶠ i in l, Caps X (t i) (D i) (h i) (v i) (k * √·) a := by
  have p := half_pos (sub_pos.2 lt)
  obtain ⟨J, _, b, y, w, sum, bound⟩ := deep (ω := fun y => (1 + cost d 1) * (k * √(y / x)) + y)
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) _ (lt_min p one_pos)
  filter_upwards [bound, u] with i bound u Y E m fine firm _
  have m0 := firm.pos
  have : gauges (h i) b y E ≤ min ((a - a₀) / 2) 1 * m := by
    grw [← sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have := w.nonneg j; have := w.pos j
    grw [Transport.gauge, (firm.isSlim_of_hasModulus_sqrt u.1 one).thinAt_le x0 u.2 ⟨this, (w.le j).trans (min_le_right ..)⟩, firm.small]; linarith only
  grw [bound fine]; dsimp only
  grw [this, firm.small, min_le_left]; linarith only

variable (X) [NeZero d]

set_option maxHeartbeats 1600000 in
theorem exists_caps_le {K G : ℝ} (K0 : 0 ≤ K) (wide : smallRankExponent d + 1 ≤ G) : ∃ C > 0, ∀ K₁ ≥ (0 : ℝ), ∀ k ≥ 1, ∃ θ > (0 : ℝ), ∀ K' ≥ (0 : ℝ), ∃ η > (0 : ℝ), ∃ k' ≥ 1,
    ∀ {H} {q Ω w w' v : Deg H} {t D a Δ}, letI R := X.self.all.rich H; X.IsBig H → IsUnder X q v → IsConvex Ω.1 → 0 ≤ Ω.1 → Dom R (K₁ • q) Ω → D.Finite →
    AreSmall X.self D ((Hecke.supportFrameCostConst d)⁻¹ • q) → IsConvex w.1 → w'.1 = w.1 ⊔ 0 → Dom R (K • q) w → Dom R (K' • q) w' → X.Effective (θ • v.1 - ((reach d : ℝ) • Ω.1 - w.1)⁺) →
    X.Effective (η • v.1 - (G • 0 - G • w.1)⁺) → 0 ≤ a → 0 ≤ Δ → Caps X t D (q + Ω) v (k' * √·) a → Caps X t (insert w'.1 D) (q + Ω + G • w') v (k' * √·) Δ →
      Caps X t D q v (k * √·) (C * (a + cost d (G * K + 1 + K₁) * Δ)) := by
  obtain ⟨C, C0, split⟩ := Fibres.Polytope.Along.exists_split_le d
  obtain ⟨B, B0, split⟩ := split 1
  have G0 : 0 < G := lt_of_lt_of_le (by positivity) wide
  have M1 : 1 ≤ G * K + 1 := le_add_of_nonneg_left (by positivity)
  generalize hM : G * K + 1 = M at M1
  have c₁ := cost_twist_constant_pos d 1; have c₂ := cost_twist_constant_pos d (reach d + 2); have c₃ := cost_twist_constant_pos d M; have c₄ := hypersurfaceConstantCost_pos (r := d)
  refine ⟨C * cost d 1 * (cost d (reach d + 2) * (cost d M + 3 + cost d 1)) + 4 * B * cost d 1 + 1, by positivity, fun K₁ z₁ k k1 => ?_⟩
  have c₅ := cost_one_le_constant d (M + K₁)
  obtain ⟨θ, mθ, small₁⟩ := exists_root (cost d (M + K₁) * k)
  refine ⟨θ, mθ.1, fun K' z' => ?_⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = M + K₁ + G * (K' + K) := ⟨_, rfl⟩
  have rest : 0 ≤ G * (K' + K) := by positivity
  have c₆ := cost_one_le_constant d L; have c₇ := cost_twist_constant_pos d (L + 1)
  obtain ⟨η, mη, small₂⟩ := exists_root (hypersurfaceConstantCost d * (cost d L * (1 + cost d (L + 1))) * k)
  have one := one_le_mul_of_one_le_of_one_le c₆ k1
  refine ⟨η, mη.1, _, one_le_mul_of_one_le_of_one_le c₅ one, fun {H q Ω w w' v t D a Δ} big under cΩ pos dΩ fin tiny cw ew' dw dw' eff eff' a0 Δ0 inner edge Y E m fine firm _ => ?_⟩
  obtain ⟨V, hV⟩ : ∃ V, V = G • (w' - w) := ⟨_, rfl⟩
  have am : IsAmple (Y.all.rich H) q := under.top
  have n := am.nef; have m0 := firm.pos
  have nΩ : Ω ∈ (Y.all.rich H).nef := cΩ
  have nw : w' ∈ (Y.all.rich H).nef := show IsConvex w'.1 from ew' ▸ Divisors.sup_mem cw (convex P).Convex.zero_mem
  have u : M • q + V - (q + G • w') ∈ (Y.all.rich H).nef := by convert (Y.all.rich H).nef.smul_mem G0.le dw.2 using 1; rw [← hM, hV]; module
  have more : M • q + V - q ∈ (Y.all.rich H).nef := by convert add_mem u ((Y.all.rich H).nef.smul_mem G0.le nw) using 1; module
  have most : M • q + V + Ω - q ∈ (Y.all.rich H).nef := by convert add_mem more nΩ using 1; module
  have am' := add_sub_cancel q (M • q + V) ▸ am.add more
  have dV : Dom (Y.all.rich H) ((G * (K' + K)) • q) V := hV ▸ ((dw'.sub dw).smul G0.le).congr
  have dM : Dom (Y.all.rich H) (M • q) (M • q) := .refl (am.smul (by positivity)).nef
  have d₁ : Dom (Y.all.rich H) ((M + K₁) • q) (M • q + Ω) := (dM.add dΩ).congr
  have small : Dom (Y.all.rich H) ((smallRankExponent d + 1 : ℝ)⁻¹ • (M • q + V)) w' := .of_le (x := G⁻¹) am'.nef (.of_nef nw (by
    convert (Y.all.rich H).nef.smul_mem (inv_pos.2 G0).le (add_mem u n) using 1; match_scalars <;> field_simp <;> ring)) (inv_anti₀ (by positivity) wide)
  have dθ : Dom (Y.all.rich H) ((1 : ℝ) • q) (θ • v) := .of_le n (under.dom mθ.1.le) mθ.2
  have slim := (firm.isSlim_of_hasModulus_sqrt under k1).change (under.more most) ((d₁.add dV).congr (a := L • q) (by rw [hL]; module))
  replace dV := dV.of_le (y := L) n (by linarith only [hL, M1, z₁])
  have dL := d₁.of_le (y := L) n (by linarith only [hL, rest])
  have val : V.1 = (G • 0 - G • w.1)⁺ := by
    ext x; simp only [hV, Submodule.coe_smul, Submodule.coe_sub, ew', sup_sub, posPart_def]; simp [mul_max_of_nonneg _ _ G0.le, max_comm]
  have slight : hypersurfaceConstantCost d * loss (L • q) V (Y.all.of V 1) E ≤ m := by
    grw [loss_le n (.refl dV.nef), along_le_thin (v := η • v) n (val ▸ posPart_nonneg _) dV (under.1.smul mη.1).nef (.of_le n (under.dom mη.1.le) mη.2) (val ▸ eff'), firm.thin η mη]
    linarith only [mul_le_mul_of_nonneg_left small₂ m0.le]
  have sizes {g} (dom : Dom (Y.all.rich H) (L • q) g) : size (g + V) E ≤ size g E + m :=
    sub_le_iff_le_add'.1 ((le_of_abs_le (abs_size_sub_le (e := .of (Y.all.cen V 1) (of_mem V 1)) dV dom E)).trans slight)
  have thins : Transport.thin (injective Y H) (M • q + Ω + V) (θ • v) E ≤ m + (1 + cost d 1) * m := by
    refine thin_le_of (by positivity) fun s u mem => (loss_add_le (y := .of (Y.all.cen V 1) (of_mem V 1)) dV dL
      (dθ.of_le n (by linarith only [hL, M1, z₁, rest])) s _).trans (add_le_add ?_ (mul_le_mul_of_nonneg_left slight (by positivity)))
    grw [loss_le n d₁, loss_le_thin u mem, firm.thin θ mθ]; linarith only [mul_le_mul_of_nonneg_left small₁ m0.le]
  have first := (inner.more (g := M • q + V + Ω) (am.add nΩ).nef (by rw [add_sub_add_right_eq_sub]; exact more)).tamed (κ := ⟨v, _, one⟩) (ε := (cost d (M + K₁))⁻¹)
    (by positivity) (by positivity) (inv_mul_cancel_left₀ (by positivity) _).ge
  have second := (edge.more (g := M • q + V + Ω) ((am.add nΩ).add ((Y.all.rich H).nef.smul_mem G0.le nw)).nef
    (by rw [add_right_comm q, add_sub_add_right_eq_sub]; exact u)).tamed (κ := ⟨v, _, one⟩) (by positivity) one_pos (by rw [one_mul]; exact le_mul_of_one_le_left (by positivity) c₅)
  refine (split (κ := ⟨v, _, one⟩) (ω := 2 * cost d (M + K₁) * m) (ε := cost d 1 * a * (cost d (M + K₁))⁻¹ + 2 * cost d 1 * Δ) big (am'.add nΩ) am (ew' ▸ le_sup_right)
    (by rw [one_mul]; exact (small.add (.zero ((Y.all.rich H).nef.smul_mem (show 0 ≤ (smallRankExponent d + 1 : ℝ)⁻¹ by positivity) nΩ))).congr)
    (first.mono le_rfl (le_add_of_nonneg_right (by positivity))) ⟨⟨le_rfl, by positivity⟩, fun _ F m f s => by
      have := s.nonneg; grw [second.le f s, s.size, ← sub_nonneg]; ring_nf; positivity⟩ ⟨fine.1, fine.2, fine.3.1, nofun⟩
    ⟨slim.1, by grw [add_right_comm, sizes dL, size_le n d₁, firm.small]; nlinarith only [c₅, m0], fun x i => (slim.3 i).trans (by
      grw [← c₅, ← sub_nonneg]; ring_nf; positivity)⟩
    ⟨fin, (tiny · · |>.1), fun g m => by
      obtain ⟨z, g', e, dom⟩ := tiny _ m
      cases Subtype.ext e
      replace dom : Dom (Y.all.rich H) ((Hecke.supportFrameCostConst d)⁻¹ • q) g := dom
      refine ⟨(dom.of_le n (inv_le_one_of_one_le₀ (Hecke.one_le_supportFrameCostConst d))).mono (by rwa [one_smul]), ?_⟩
      rw [Hecke.supportFrameCostConst] at dom
      exact (Hecke.exists_supportFrameCostConst d).choose_spec.2 am z dom ⟨fine.1, fine.2, fine.3.1, fun _ e => fine.3.2 _ (e ▸ m)⟩⟩
    ((pow_one ((Y.all.cox H).form w')).symm ▸ isFaint_of nΩ pos (ew' ▸ le_sup_right) small (g := θ • v) (under.1.smul mθ.1).nef ((Dom.of_nef n more).trans dθ.congr)
      (eff.mono (sub_le_sub_left (posPart_mono (ew' ▸ sub_le_sub_left le_sup_left _)) _)) E)).trans ?_
  grw [add_right_comm _ V, thins, sizes (dM.of_le n (by linarith only [hL, z₁, rest])), size_le n dM, firm.small]
  have : B * cost d 1 * a * m * ((cost d (M + K₁))⁻¹ * cost d (M + K₁)) = B * cost d 1 * a * m := by rw [inv_mul_cancel₀ (by positivity), mul_one]
  linarith only [this, show 0 ≤ (2 * B * cost d 1 + 1) * a * m + (C * cost d 1 * (cost d (reach d + 2) * (cost d M + 3 + cost d 1)) + 1) * cost d (M + K₁) * Δ * m by positivity]

variable {X} {P₀ : Type} {n d₀ : ℕ} [Grand.HasField n] [NeZero n] [Graph.Meets d₀ P₀] {X₀ : Summit.Model P₀ (d₀ + 1)} {χ : P₀ → Grand.Chain n} {π : (P₀ → ℝ) → P → ℝ}

set_option maxHeartbeats 800000 in
theorem exists_hodge (h : IsShtukas X₀ χ) (Θ : Thetas n) (f : X₀.Hom X π) {M b G : ℝ} (M0 : 0 < M) (b0 : 0 < b) (wide : smallRankExponent d + 1 ≤ G) :
    ∃ B > 0, ∃ y > (0 : ℝ), ∃ B' : ℝ → ℝ, ∀ᶠ j in atTop, ∀ ⦃Q'⦄, IsConvex Q' → (∀ k ≥ 1, X₀.AtMost (legs χ) |Q' - Θ.Q χ j| ((1 / 2 : ℝ) • Θ.div χ j k)) →
    letI W k := y • π (Θ.div χ j (k + 1) + (Q' - Θ.Q χ j))
    ∀ ⦃A U⦄, IsConvex A → 0 ≤ A → Low χ M A → X₀.IsBig U → ∀ c > (0 : ℝ), ∀ K : ℕ → NNReal, ∀ k ≥ 1, ∃ k' ≥ 1,
    ∀ {ι : Type} {l : Filter ι} {H : ι → _} {q Ω v : ∀ i, Deg (H i)} {t} {D : ι → Set (P → ℝ)} {Z} {Δ₀ a Δ x : ℝ}, IsScale (fun _ => X.self) l v Z → 0 ≤ Z →
    X.Negligible Z (π (legs χ)) → x ∈ Ioc 0 1 → (∀ k, ∀ᶠ i in l, IsConvex ((K k : ℝ) • (q i).1 - (W k ⊔ 0))) →
    (∀ᶠ i in l, X.IsBig (H i) ∧ (Ω i).1 = π A ∧ IsConvex ((q i).1 - c • π A) ∧ IsConvex ((q i).1 - b • π Q') ∧ (D i).Finite ∧
      AreSmall X.self (D i) ((Hecke.supportFrameCostConst d)⁻¹ • q i)) → (∀ᶠ i in l, IsUnder X (q i) (v i) ∧ IsConvex (v i - x • q i).1 ∧ π U ≤ (v i).1) → 0 ≤ a → Δ₀ ∈ Ico 0 Δ →
    (∀ k (V : ∀ i, Deg (H i)), (∀ᶠ i in l, (V i).1 = W k ⊔ 0) → Transport.Deep X l t (fun i => insert (V i).1 (D i)) (q + Ω + G • V) Δ₀) →
    (∀ᶠ i in l, Caps X (t i) (D i) (q i + Ω i) (v i) (k' * √·) a) → ∀ᶠ i in l, Caps X (t i) (D i) (q i) (v i) (k * √·) (B * (a + B' c * Δ)) := by
  obtain ⟨A₀, z, late⟩ := h.low_le Θ
  obtain ⟨y, e⟩ : ∃ y, (reach d + 1) * M * A₀ = y / 2 := ⟨_, (mul_div_cancel_right₀ _ two_ne_zero).symm⟩
  have y0 : 0 < y := (div_pos_iff_of_pos_right two_pos).1 (by rw [← e]; positivity)
  have G0 : 0 < G := lt_of_lt_of_le (by positivity) wide
  obtain ⟨B, B0, key⟩ := exists_caps_le X (div_pos y0 b0).le wide
  refine ⟨B, B0, y, y0, fun c => cost d (G * (y / b) + 1 + c⁻¹), late.mono fun j late Q' cQ near A U cA A0 low big c c0 K k k1 => ?_⟩
  obtain ⟨θ, θ0, key⟩ := key _ (inv_pos.2 c0).le k k1
  have smul (x : ℝ) (u) : π (x • u) = x • π u := map_smul f.isPull.linear ..
  have zero : π 0 = 0 := map_zero f.isPull.linear
  have unit (k) := h.units.unit (Θ.γ (k + 1) - Θ.γ 0)
  replace near (k) := (near (k + 1) (by simp)).smul y0.le
  replace late := e ▸ late ((reach d + 1) * M) (by positivity) ((reach d : ℝ) • A) (cA.const_mul (by simp)).isDivisor (low.mono fun x l =>
    (mul_le_mul (lt_add_one _).le l (A0 x) (by positivity)).trans (mul_assoc ..).ge)
  replace late : X₀.ExcessTendstoZero _ atTop (fun _ => (reach d : ℝ) • A) fun k => y • (Θ.div χ j (k + 1) + (Q' - Θ.Q χ j)) :=
    ((late.comp (tendsto_add_atTop_nat 1)).add (.of_eventually (.of_forall near))).mono (.of_forall fun k x => le_max_of_le_left (by
      dsimp; linarith only [mul_le_mul_of_nonneg_left (neg_abs_le (Q' x - Θ.Q χ j x)) y0.le]))
  obtain ⟨θ, rfl⟩ : ∃ x, θ = 2 * x := ⟨θ / 2, by ring⟩
  replace θ0 : 0 < θ := pos_of_mul_pos_right θ0 zero_le_two
  obtain ⟨m, eff⟩ := (late (big.smul θ0)).exists
  obtain ⟨N, eff⟩ := eff.exists
  obtain ⟨η, η0, k', one, key⟩ := key _ (K m).2
  refine ⟨k', one, fun {ι l H q Ω v t D Z Δ₀ a Δ x} s Z0 base x0 dom good under a0 lΔ edge inner => ?_⟩
  have poles : X₀.AtMost _ 0 (y • (Θ.div χ j (m + 1) + (Q' - Θ.Q χ j))) := fun U big => (((near m).add (near m)) big).mono fun _ e => e.mono (sub_le_sub_left (posPart_mono fun x => by
    dsimp; linarith only [mul_le_mul_of_nonneg_left (neg_abs_le (Q' x - Θ.Q χ j x)) y0.le, mul_nonneg y0.le (abs_nonneg (Q' x - Θ.Q χ j x))]) _)
  replace poles := (poles.pull f).base base (zero.ge.trans (f.isPull.monotone (legs_nonneg χ))) Z0
  rw [smul, zero] at poles
  have cW : IsConvex (y • π (Θ.div χ j (m + 1) + (Q' - Θ.Q χ j))) :=
    (f.isPull.convex ((cQ.add (.of_unit (unit m))).congr fun _ => by rw [Θ.div_eq χ j (m + 1)]; dsimp; ring)).const_mul y0.le
  have cW' := Divisors.sup_mem cW (convex P).Convex.zero_mem
  obtain ⟨V, hV⟩ := skolem.1 ((dom m).mono fun i => exists_deg X.self (q := (K m : ℝ) • q i) cW')
  have dΩ : ∀ᶠ i in l, IsConvex (Ω i).1 ∧ Dom (X.self.all.rich (H i)) (c⁻¹ • q i) (Ω i) := good.mono fun i k =>
    have : IsConvex (Ω i).1 := k.2.1 ▸ f.isPull.convex cA
    ⟨this, .of_nef this ((k.2.2.1.const_mul (inv_pos.2 c0).le).congr fun x => by change _ = c⁻¹ * (q i).1 x - (Ω i).1 x; rw [k.2.1]; dsimp; field_simp)⟩
  have large : 1 ≤ 1 + c⁻¹ + G * K m := by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)
  have p := div_pos x0.1 (one_pos.trans_le large)
  filter_upwards [good, under, inner, hV, dΩ, s.effective (poles.smul G0.le) η0, s.effective (base.smul Z0 (zero.ge.trans (f.isPull.monotone (legs_nonneg χ))) N) θ0,
    caps_of_deep (v := v) (edge m V (hV.mono fun _ => And.left)) lΔ.1 lΔ.2 ⟨p, (div_le_self x0.1.le large).trans x0.2⟩ one (by
      filter_upwards [under, hV, dΩ] with i u e o
      refine ⟨u.1.more ((o.1.add (IsConvex.const_mul (e.1 ▸ cW' : IsConvex (V i).1) G0.le)).congr fun _ => by dsimp; ring),
        (u.2.1.add (IsConvex.const_mul (((Dom.refl (u.1.top (Y := X.self)).nef).add o.2).add (e.2.smul G0.le)).2 p.le)).congr fun _ => ?_⟩
      dsimp; field_simp; ring)] with i ⟨big, eΩ, _, dQ, fin, tiny⟩ u inner e o poles rest edge
  obtain ⟨w, ew, dw⟩ := exists_deg X.self (q := (y / b) • q i) cW <|
    ((dQ.const_mul (div_pos y0 b0).le).add (f.isPull.convex (.of_unit (Submodule.smul_mem _ (-y) (unit m))))).congr fun x => by
      rw [Θ.div_eq χ j (m + 1)]
      obtain ⟨_, e⟩ | e := f.isPull.apply x <;> simp only [e, Submodule.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> field_simp <;> ring
  refine key big u.1 o.1 (eΩ ▸ zero.ge.trans (f.isPull.monotone A0)) o.2 fin tiny (ew ▸ cW) (ew ▸ e.1) dw e.2 (((eff.pull f).add rest).mono fun x => ?_) (ew ▸ poles) a0
    (lΔ.1.trans lΔ.2.le) inner edge
  have := mul_le_mul_of_nonneg_left (u.2.2 x) θ0.le
  obtain ⟨_, e⟩ | e := f.isPull.apply x <;> simp only [e, ew, eΩ, posPart_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.sup_apply, Pi.zero_apply, smul_eq_mul, mul_zero,
    sub_zero, max_self] at this ⊢ <;> linarith only [this]

end FormsAsCovers.Summit.Far.Fine
