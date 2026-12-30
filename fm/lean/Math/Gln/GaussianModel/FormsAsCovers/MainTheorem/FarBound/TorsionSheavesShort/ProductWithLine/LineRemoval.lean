import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.ProductWithLine.Bounds
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.ProductWithLine.Descent
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Moduli.SmallSlopeNorms
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.DirectImageClass

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Spare
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Filter Topology Transport Tests.Filtration Robustness
open GenericFibreTheory.Rational hiding pre
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Shear (tw)
open Language.Thick (coh)
open Transport.Frame (irreg)
open Robustness.RegularPairs (IsNearThickComplex₂ IsFirm sp spMap)
open Robustness.Covers (In Cvx)
open Summit.Model (dim)
open Summit.Model.Over (Flat IsSteady Kernels IsPlain spread)
open Products.Rough (HasLengths ex dm)
open Fibres (polars)
open Grand.Limit (majorant)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}

theorem isLong_floor {q : P × ℝ → ℝ} {T δ : ℝ} (small : δ ∈ Set.Ioc 0 1) (large : 8 ≤ δ * T) (near : ∀ x, |q x - q (x.1, 0) - (T * |x.2|)| ≤ δ * T / 4 * |x.2|)
    (middle : IsConvex fun x => 2 * q x - q (x.1, 0)) (ends : IsConvex fun x => 2 * q x - T * |x.2|) : ∃ n : ℕ, n ≤ T ∧ IsLong q n δ := by
  have T0 : 0 < T := pos_of_mul_pos_left (by linarith) small.1.le
  have less : δ * T ≤ T := mul_le_of_le_one_left T0.le small.2
  obtain ⟨n, low, high⟩ : ∃ n : ℕ, n ≤ T - δ * T / 4 ∧ T - δ * T / 4 < n + 1 := ⟨_, Nat.floor_le (by linarith), Nat.lt_floor_add_one _⟩
  refine ⟨n, by linarith, (Nat.cast_pos (α := ℝ)).1 (by linarith), ⟨small.1.le, small.2⟩, fun x => ?_, middle,
    (ends.add (convex_abs.const_mul (c := T - n) (by linarith))).congr fun _ => by ring⟩
  have more : T + δ * T / 4 ≤ (1 + δ) * n := by nlinarith only [high, large, less, small.1, small.2]
  have := abs_le.1 (near x)
  exact ⟨by linarith only [this, mul_le_mul_of_nonneg_right low (abs_nonneg x.2)], by linarith only [this, mul_le_mul_of_nonneg_right more (abs_nonneg x.2)]⟩

theorem isBig_of_le {U : P → ℝ} [NeZero d] (c : IsConvex U) (le : majorant ≤ U) : X.IsBig U :=
  ⟨c, (Summit.Near.isBig_majorant (X := X)).nonneg.trans le, (Summit.Near.isBig_majorant (X := X)).pos.trans_le ((Model.Effective.of_nonneg (X := X) (sub_nonneg.2 le)).vol_le Divisors.majorant_mem c)⟩

theorem exists_rings {p : (convex P).Convex → Prop} {q : (convex (P × ℝ)).Convex → Prop} (h : ∀ᶠ H in polars P, p H) (k : ∀ᶠ H in polars (P × ℝ), q H) :
    ∃ H H', p H ∧ q H' ∧ (H'.1 ⟨·, 0⟩) = H.1 ∧ majorant ≤ H'.1 ∧ IsConvex fun x => 2 * H'.1 x - H.1 x.1 := by
  obtain ⟨⟨A, a, h⟩, B, b, k⟩ := And.intro (Fibres.exists_polar h) (Fibres.exists_polar k)
  have cA : IsConvex (A ∘ Prod.fst : P × ℝ → ℝ) := Exact.Pulls.fst a
  obtain ⟨V, cV, V0, large, above, -⟩ := exists_large (cA.add b) one_pos
  have low : IsConvex (V ⟨·, 0⟩) := Summit.Line.isConvex_middle cV
  have up : IsConvex fun x : P × ℝ => V (x.1, 0) := Exact.Pulls.fst low
  have mem {P : Type} [Divisors P] {A} {H : (convex P).Convex} (a : IsConvex A) (c : IsConvex (H.1 - A)) : A ∈ Deg H := ⟨1, (one_smul ℝ H.1).symm ▸ ⟨add_mem H.2 a, c⟩⟩
  exact ⟨⟨_, low.add low⟩, ⟨_, cV.add up⟩, h _ (mem a ((low.add (Summit.Line.isConvex_middle (above.add b))).congr fun _ => by dsimp; ring)),
    k _ (mem b ((up.add (above.add cA)).congr fun _ => by dsimp; ring)), rfl, fun x => le_add_of_le_of_nonneg (large x) (V0 _), (cV.add cV).congr fun _ => by ring⟩

theorem exists_thick [NeZero d] {H'} (dom : H.1 ∘ Prod.fst ∈ Deg H') {E : Y.line.Cx H'} (thick : IsThick E) (v) :
    ∃ F : Y.Cx H, IsThick F ∧ IsThick ((tw _ _ v).obj E) ∧ ((tw _ _ v).obj E).obj.chi = (E.obj.chi <| · + v) ∧ F.obj.chi = ((tw _ _ v).obj E).obj.chi ∘ (old Y dom).deg := by
  let e : Link.Proper Y Y.line Prod.fst := ⟨X.toLine.isPull, (Link.raise Y).ring, (Link.raise Y).mem_sec, (Link.raise Y).isProper⟩
  have am : IsAmple (Y.line.all.rich H') ((convex _).polar H') := .polar
  obtain ⟨k, shift⟩ := (am.eventually v).exists
  have lim : Tendsto (thinAt ((convex _).polar H') · ((tw _ _ v).obj E)) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero (fun _ => thin_nonneg ..) (fun _ => thin_tw am.nef shift _ _ E) (by simpa only [mul_zero] using ((isThick_iff am).1 thick).const_mul (cost (d + 1) k))
  exact ⟨e.cx dom ((tw _ _ v).obj E), (isThick_iff .polar).2 (squeeze_zero (fun _ => thin_nonneg ..) (fun _ => e.thinOf_directImage_le (h := (convex P).polar H) dom _ H.2) (by
    simpa only [mul_zero] using (ExactTestTheory.tendsto_thin (g := e.deg dom ((convex P).polar H)) (h' := e.deg dom ((convex P).polar H)) am (Exact.Pulls.fst H.2) lim).const_mul
      ((d + 1) * cost (d + 1) d))), (isThick_iff am).2 lim, funext fun _ => by simp [Large.chi], funext (e.eulerChar_directImage dom _)⟩

variable (X) in
def IsSlope (τ : ∀ H : (convex P).Convex, ℝ → Test H) (τ' : ∀ H : (convex (P × ℝ)).Convex, ℝ → Test H) (e : ℝ) : Prop := ∃ S ∈ polars P, ∀ᶠ H' in polars (P × ℝ), ∀ H ∈ S, X.IsBig H.1 →
  ∀ (dom : H.1 ∘ Prod.fst ∈ Deg H') (n : ℝ) (v : Deg H'), v.1 = n • (Prod.snd ⊔ 0) → ∀ N > 0, ∀ ⦃Y : X.Over⦄ ⦃F : Y.line.Cx H'⦄, IsThick F →
    τ H N (fun a => F.obj.chi ((old Y dom).deg a + v)) - τ H N (fun a => F.obj.chi ((old Y dom).deg a)) = n / (N * e) * value (τ' H' N) F

variable (X) in
set_option maxHeartbeats 3200000 in
theorem exists_light [NeZero d] {τ τ' U₀ U₁ U₂ Z b δ e} (test : IsTest X τ U₀ Z b) (test' : IsTest X.line τ' U₁ (fun x => Z x.1 + e * |x.2|) b) {e₀} (slope : IsSlope X τ τ' e₀)
    (c₂ : IsConvex U₂) (δ0 : 0 < δ) (e0 : 0 < e) (p₀ : 0 < e₀) : ∃ U, IsConvex U ∧ ∃ R ≥ (1 : ℝ), ∃ A > 0, ∀ ⦃G a⦄, 0 < a → X.IsLow Z G → IsConvex (-G) →
      HasBound X.line τ' δ U₂ (fun x => Z x.1 + e * |x.2|) (fun x => G x.1 - e₀ * max x.2 0) a → IsLight X τ U (R • Z) G (A * a) := by
  obtain ⟨K, K1, W, A, A0, descent⟩ := exists_descent X
  obtain ⟨J, J1, C, C0, unit⟩ := exists_unit X W
  have K0 := one_pos.trans_le K1; have J0 := one_pos.trans_le J1; have := cost_twist_constant_pos d d
  obtain ⟨κ, κ0, κ1, κδ, κK⟩ := ((eventually_le_nhds one_pos).and ((eventually_le_nhds δ0).and (eventually_le_nhds (inv_pos.2 K0)))).exists_gt
  obtain ⟨R, R1, Rδ, Re⟩ := ((eventually_ge_atTop 1).and (((tendsto_id.const_mul_atTop δ0).eventually_ge_atTop 1).and (eventually_ge_atTop (e₀ / e)))).exists
  have R0 := one_pos.trans_le R1
  have up {u : P → ℝ} (c : IsConvex u) : IsConvex fun x : P × ℝ => u x.1 := Exact.Pulls.fst c
  have mid {u : P × ℝ → ℝ} (c : IsConvex u) : IsConvex (u ⟨·, 0⟩) := Summit.Line.isConvex_middle c
  have maj (q : P) : majorant (q, (0 : ℝ)) = majorant q := (congrArg (majorant q + ·) abs_zero).trans (add_zero _)
  obtain ⟨V, cV, V0, large, above, small⟩ := exists_large (((up test.convex.1).add test'.convex.1).add (c₂.const_mul (inv_pos.2 δ0).le)) κ0
  obtain ⟨g, eg⟩ : ∃ g, g = R * e / e₀ := ⟨_, rfl⟩
  have g1 : 1 ≤ g := eg ▸ (one_le_div p₀).2 ((div_le_iff₀ e0).1 Re)
  have g0 := one_pos.trans_le g1
  refine ⟨_, (mid cV).const_mul (c := 2 * J) (by positivity), J * R, one_le_mul_of_one_le_of_one_le J1 R1, (d + 1) * cost d d * C * A * g, by positivity, fun G a a0 low cG bound => ?_⟩
  obtain ⟨ε, descent, mε⟩ := (((descent (g * a) (by positivity) (g * b)).filter_mono nhdsWithin_le_nhds).and (Ioc_mem_nhdsGT one_pos)).exists
  have ε0 := mε.1
  have pt : IsConvex fun x : P × ℝ => e₀ * max x.2 0 := IsConvex.const_mul (IsConvex.congr (Divisors.sup_mem (Summit.Line.isConvex_snd 1) (Summit.Line.isConvex_snd 0)) fun _ => by simp) p₀.le
  obtain ⟨E, cE, E0, lE, dom⟩ : ∃ E, IsConvex E ∧ 0 ≤ E ∧ X.IsLow Z (E ⟨·, 0⟩) ∧ (convex _).Dominates E (fun x : P × ℝ => G x.1 - e₀ * max x.2 0)⁺ := by
    obtain ⟨B, m, dom⟩ := low.dominated
    have c : IsConvex fun x : P × ℝ => max (-G x.1 + e₀ * max x.2 0) 0 := Divisors.sup_mem ((up cG).add pt) IsConvex.zero
    exact ⟨_, (c.add (up m.1)).add pt, fun x => add_nonneg (add_nonneg (le_max_right ..) (m.2.1 _)) (by positivity), by simpa using! low.neg.posPart.add (.of_mem m),
      ((c.add c).add (up dom.1)).congr fun _ => by dsimp [posPart]; clear * -; grind, ((pt.add pt).add (up dom.2)).congr fun _ => by dsimp [posPart]; clear * -; grind⟩
  obtain ⟨⟨B, ⟨cB, B0, y, y0, pseudo⟩, -, under⟩, S, mS, slope⟩ := And.intro lE.dominated slope
  obtain ⟨L, H', ⟨mL, full, same⟩, ⟨bound, full', slope, mV, mV', mE, mE', mZ⟩, eL, wide, half⟩ := exists_rings (Eventually.and mS (test.full.and test.same)) <|
    have deg {u : P × ℝ → ℝ} (c : IsConvex u) := Fibres.polars_mem (Tests.Space.mem_div (Y := convex _) c)
    Eventually.and bound (test'.full.and (slope.and ((deg cV).and ((deg (up (mid cV))).and ((deg cE).and ((deg (up (mid cE))).and (deg test'.convex.2)))))))
  have big' : X.line.IsBig H'.1 := isBig_of_le H'.2 wide
  have bigL : X.IsBig L.1 := isBig_of_le L.2 fun q => eL ▸ (maj q).ge.trans (wide _)
  obtain ⟨⟨_, domL⟩, rfl, -⟩ := exists_deg ((convex _).polar H') (up L.2) half
  refine ⟨B, ⟨cB, B0, y / (J * R), by positivity, by rwa [smul_smul, div_mul_cancel₀ _ (by positivity)]⟩,
    (Fibres.polars_mem (Tests.Space.mem_div (Y := convex P) L.2)).mono fun H mH big I l _ N pos lim c c0 ν ν0 h more => ?_⟩
  obtain ⟨t, -, round⟩ := id mH
  obtain ⟨r, r0, light⟩ := (Short.eventually_mul_le (J * t) c0).exists_gt
  obtain ⟨⟨s, s0, first⟩, s', -, second⟩ := And.intro (ExactTestTheory.eventually_sloped (cV.add (IsConvex.const_mul H'.2 r0.le))).exists (ExactTestTheory.eventually_sloped cE).exists
  obtain ⟨μ, μ0, μ₁, μ₂⟩ := ((Short.eventually_mul_le (2 * J) ν0).and (Short.eventually_mul_le s' (show 0 < ε * (R * e) / 8 by positivity))).exists_gt
  obtain ⟨u, eu⟩ : ∃ u : Deg H', ∀ x, u.1 x = V x + V (x.1, 0) + r * H'.1 x := ⟨⟨_, mV⟩ + ⟨_, mV'⟩ + r • (convex _).polar H', fun _ => rfl⟩
  obtain ⟨z, ez⟩ : ∃ z : Deg H', ∀ x, z.1 x = R * (Z x.1 + e * |x.2|) + μ * (E x + E (x.1, 0)) := ⟨R • ⟨_, mZ⟩ + μ • (⟨_, mE⟩ + ⟨_, mE'⟩), fun _ => rfl⟩
  have restU : IsConvex (u.1 - V) := ((up (mid cV)).add (IsConvex.const_mul H'.2 r0.le)).congr fun _ => by dsimp; rw [eu]; ring
  have restZ : IsConvex (z.1 - μ • E) := ((test'.convex.2.const_mul R0.le).add ((up (mid cE)).const_mul μ0.le)).congr fun _ => by dsimp; rw [ez]; ring
  have both := (cE.add (up (mid cE))).const_mul μ0.le
  have cu : IsConvex u.1 := (restU.add cV).congr fun _ => sub_add_cancel ..
  have cz : IsConvex z.1 := (restZ.add (cE.const_mul μ0.le)).congr fun _ => sub_add_cancel ..
  have u0 : V ≤ u.1 := fun x => by rw [eu, add_assoc]; exact le_add_of_nonneg_right (add_nonneg (V0 _) (mul_nonneg r0.le (big'.nonneg x)))
  have z0 : 0 ≤ z.1 := fun x => (ez x).symm ▸ add_nonneg (mul_nonneg R0.le (test'.nonneg x)) (mul_nonneg μ0.le (add_nonneg (E0 _) (E0 _)))
  have am : IsAmple (X.line.self.all.rich H') u := ⟨r, r0, show IsConvex (u.1 - r • H'.1) from (cV.add (up (mid cV))).congr fun _ => by dsimp; rw [eu]; ring⟩
  have dW {x} (le : κ ≤ x) : (convex _).Dominates (x • u.1) majorant := small.mono (((restU.const_mul κ0.le).add (cu.const_mul (sub_nonneg.2 le))).congr fun _ => by dsimp; ring)
  have dK {x} (le : κ ≤ x) := (dom.smul (abs_of_pos (mul_pos κ0 μ0)).le).mono (H' := x • z.1) (((restZ.const_mul κ0.le).add (cz.const_mul (sub_nonneg.2 le))).congr fun _ => by dsimp; ring)
  have k0 := smul_nonneg (mul_pos κ0 μ0).le (posPart_nonneg fun x : P × ℝ => G x.1 - e₀ * max x.2 0)
  replace bound := bound big' pos lim am (V0.trans u0) z0 ((((restU.add above).add ((up test.convex.1).add test'.convex.1)).const_mul δ0.le).congr fun _ => by dsimp; field_simp; ring)
    (((both.const_mul δ0.le).add (test'.convex.2.const_mul (sub_nonneg.2 Rδ))).congr fun _ => by dsimp; rw [ez]; ring) (Divisors.majorant_pos · |>.le) (dW κδ) ⟨k0, le_rfl⟩ (dK κδ)
  let π : Deg H' →ₗ[ℝ] Deg L := Summit.IsPull.deg (pull := fun u p => u (p, 0)) ⟨fun _ => .inl ⟨_, fun _ => rfl⟩, mid⟩ (Set.mem_of_eq_of_mem eL ((convex P).polar L).2)
  have amq (i) : IsAmple (X.line.self.all.rich H') (u + N i • z) := Covers.ample_of am one_pos (Cvx.smul cz (pos i).le).congr _
  have amp (i) : IsAmple (X.self.all.rich L) (π (u + N i • z)) := (amq i).imp fun c => .imp_right fun k =>
    (mid k).congr fun x => congrArg ((u + N i • z).1 (x, 0) - c * ·) (congrFun eL x)
  have deep := unit (l := l) (H := fun _ => L) (t := (τ L <| N ·)) (D := fun i => {N i • (κ * μ) • G⁺, majorant}) (a := A * (g * a)) (.of_forall fun i => ⟨bigL, amp i,
    Set.forall_mem_insert.2 ⟨smul_nonneg (pos i).le (by positivity), forall_eq.2 (Divisors.majorant_pos · |>.le)⟩⟩) (by positivity) fun ω slow ε ε0 => by
    filter_upwards [descent domL eL bigL big' (deep_smul bound g0) slow, lim.eventually_ge_atTop 1,
      ((lim.atTop_mul_const (mul_pos R0 e0)).const_mul_atTop mε.1).eventually_ge_atTop (8 + 8 * s)] with i descent N1 far Y F fine mod
    have N0 := pos i
    have le : majorant ≤ (u + N i • z).1 := le_add_of_le_of_nonneg (large.trans u0) (smul_nonneg N0.le z0)
    have top : IsConvex fun x => (u + N i • z).1 x - (U₀ x.1 + U₁ x + N i * (Z x.1 + e * |x.2|)) := (((restU.add above).add (c₂.const_mul (inv_pos.2 δ0).le)).add
      ((both.add (test'.convex.2.const_mul (sub_nonneg.2 R1))).const_mul N0.le)).congr fun _ => by dsimp; rw [ez]; ring
    obtain ⟨n, short, long⟩ := isLong_floor (q := (u + N i • z).1) (T := N i * (R * e)) mε (by linarith only [far, s0]) (fun x => by
        have a := abs_le.1 (first x); have b := (abs_le.1 (second x)).imp (mul_le_mul_of_nonneg_left · (mul_pos N0 μ0).le) (mul_le_mul_of_nonneg_left · (mul_pos N0 μ0).le)
        have c := mul_le_mul_of_nonneg_right (add_le_add far (mul_le_mul_of_nonneg_left μ₂ (show 0 ≤ 8 * N i by positivity))) (abs_nonneg x.2)
        dsimp; simp only [eu, ez, abs_zero]
        exact abs_le.2 ⟨by linarith only [a, b, c, abs_nonneg x.2], by linarith only [a, b, c, abs_nonneg x.2]⟩)
      ((((cV.add cV).add (half.const_mul r0.le)).add ((((test'.convex.2.add (convex_abs.const_mul e0.le)).const_mul R0.le).add ((cE.add cE).const_mul μ0.le)).const_mul N0.le)).congr
        fun _ => by dsimp; simp only [eu, ez, ← eL, abs_zero]; ring)
      (((cu.add cu).add (((cz.add both).add ((up test.convex.2).const_mul R0.le)).const_mul N0.le)).congr fun _ => by dsimp; rw [ez]; ring)
    replace full := full bigL _ N1 (amp i) ((mid (top.add test'.convex.1)).congr fun q => show _ = (u + N i • z).1 (q, 0) - _ by simp; ring) fun q => (maj q).ge.trans (le _)
    replace full' := full' big' _ N1 (amq i) ((top.add (up test.convex.1)).congr fun _ => by dsimp; ring) le
    have b0 := full.pos
    refine le_add_of_le_of_nonneg (descent (p := π (u + N i • z)) rfl long ⟨full.1, full.2, by positivity, fun _ _ _ _ _ E k =>
      (full.le k).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left b0.le g1) (size_nonneg ..))⟩ ⟨full'.1, full'.2, by positivity, fun _ _ _ _ _ E k => by
        grw [LinearMap.smul_apply, smul_eq_mul, abs_mul, abs_of_pos g0, full'.le k, mul_assoc]⟩
      (Set.forall_mem_insert.2 ⟨small_single (smul_nonneg N0.le k0) (((dK κK).smul (abs_of_pos N0).le).mono ((cu.const_mul (inv_pos.2 K0).le).congr fun _ => by dsimp; ring)) _ rfl,
        small_single (Divisors.majorant_pos · |>.le) ((dW κK).mono ((cz.const_mul (c := K⁻¹ * N i) (by positivity)).congr fun _ => by dsimp; ring))⟩)
      (Set.forall_mem_insert.2 ⟨.inl (funext fun _ => by simp [posPart]), forall_eq.2 (.inr (funext maj))⟩) (fun v ev Y F thick => ?_) fine mod) ε0.le
    rw [slope L mL bigL domL n v ev _ N0 thick]
    change _ ≤ |g * value _ F|
    rw [abs_mul, abs_mul g, abs_of_pos g0, abs_of_nonneg (by positivity)]
    grw [short]; exact le_of_eq (by rw [eg]; field_simp)
  refine ⟨κ * μ, by positivity, ?_⟩
  rw [show (d + 1) * cost d d * C * A * g * a = (d + 1) * cost d d * (C * (A * (g * a))) by ring]
  refine deep_ring deep (by positivity) mH (fun i => (amp i).smul J0) (fun i => same bigL mH big _ (pos i)) fun i => ?_
  exact ((more i).add (((IsConvex.const_mul round (mul_pos J0 r0).le).add (IsConvex.const_mul H.2 (sub_nonneg.2 light))).add
    (((IsConvex.const_mul under (c := 2 * J * μ) (by positivity)).add (cB.const_mul (sub_nonneg.2 μ₁))).const_mul (pos i).le))).congr fun q =>
      show _ = (h i).1 q - J * (u.1 (q, 0) + N i * z.1 (q, 0)) by dsimp; simp only [eu, ez, ← eL, abs_zero]; ring

end FormsAsCovers.Summit.Far.Spare
