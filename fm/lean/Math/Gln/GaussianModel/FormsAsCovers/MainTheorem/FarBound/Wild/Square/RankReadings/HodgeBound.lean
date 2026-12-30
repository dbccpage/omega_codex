import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankReadings.ExactSections
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FineSheaves.GoodFactorHypotheses

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Whole.SquareSetting

open GaussianFoundations GaussianFoundations.Galois Grand Grand.Limit Filter Topology Set Polytopes
open FormsAsCovers.Cover.Model (Special)
open FormsAsCovers.Summit.Transport (cost cost_twist_constant_pos AreSmall IsAmple)
open Robustness.Hodge (IsScale)
open scoped Pointwise

variable {P : Type} [Divisors P] {d n : ℕ} [NeZero d] {X : Summit.Model P d} [HasField n] [NeZero n] {M m b : ℝ} {R : P → ℝ}

def hodgeZeros {P₀ : Type} (χ : P₀ → Chain n) (Θ : Thetas n) (pr : P → P₀) (R : P → ℝ) (y : ℝ × ℝ) (j : ℕ) (Q' : P₀ → ℝ) (k : ℕ) : P → ℝ :=
  y.1 • (Θ.div χ j (k + 1) + (Q' - Θ.Q χ j)) ∘ pr + y.2 • R

theorem exists_hodge_deep {P₀ : Type} {d₀} [Graph.Meets d₀ P₀] {X₀ : Summit.Model P₀ (d₀ + 1)} {χ : P₀ → Chain n} {pr : P → P₀} (h : IsShtukas X₀ χ) (Θ : Thetas n) (f : X₀.Hom X (· ∘ pr))
    (F : Robustness.Factor X) (all : ∀ W, IsConvex W → 0 ≤ W → W ∈ F.𝓦) (cR : IsConvex R) (R0 : 0 ≤ R) (M0 : 0 < M) (m0 : 0 ≤ m) (b0 : 0 < b) :
    ∃ B > 0, ∃ (B' : ℝ → ℝ) (y : _), ∀ᶠ j in atTop, ∀ ⦃Q'⦄, IsConvex Q' → (∀ k ≥ 1, X₀.AtMost (legs χ) |Q' - Θ.Q χ j| ((1 / 2 : ℝ) • Θ.div χ j k)) →
      (∀ k, IsConvex (hodgeZeros χ Θ pr R y j Q' k)) ∧ ∀ ⦃A⦄, IsConvex A → 0 ≤ A → Low χ M A → ∀ c > (0 : ℝ), ∀ {I : Type} {H} {S : Robustness.Scale I H} {U Z u : Deg H} {t D} {a₀ a Δ : ℝ},
        letI q i := u + S.N i • Z; F.IsBounded S U Z t a₀ Δ → 0 < a → 0 < Δ → (∀ k, hodgeZeros χ Θ pr R y j Q' k ⊔ 0 ∈ Deg H) → X.IsBig H → IsAmple (X.self.all.rich H) U → 0 ≤ U.1 →
        X.AtMost Z U (A ∘ pr + m • R) → IsConvex Z.1 → 0 ≤ Z.1 → X.Negligible Z (legs χ ∘ pr) → IsConvex (u.1 - c • U.1) → IsConvex (u.1 - b • Q' ∘ pr) → IsConvex (u.1 - b • R) →
        IsScale (fun _ => X.self) S.l q Z → (∀ i, S.𝒵 i ⊆ D i) → (∀ᶠ i in S.l, (D i).Finite ∧ AreSmall X.self (D i) ((Hecke.supportFrameCostConst d)⁻¹ • q i)) →
        Transport.Deep X S.l t D (fun i => U + u + S.N i • Z) a → Transport.Deep X S.l t D q (B * (2 * a + B' c * (2 * Δ))) := by
  obtain ⟨⟨G, wide, slack⟩, A₀, z, late⟩ := And.intro (exists_ge_ge (Summit.Fibres.Polytope.smallRankExponent d + 1 : ℝ) F.slack) (h.low_le Θ)
  obtain ⟨y, e⟩ : ∃ y, (Hodge.reach d + 1) * M * A₀ = y / 2 := ⟨_, (mul_div_cancel_right₀ _ two_ne_zero).symm⟩
  have y0 : 0 < y := (div_pos_iff_of_pos_right two_pos).1 (by rw [← e]; positivity)
  have x0 : 0 ≤ Hodge.reach d * m := by positivity
  obtain ⟨B, B0, key⟩ := Fine.exists_fine_le X (K := y / b + Hodge.reach d * m / b) (by positivity) wide
  refine ⟨B, B0, fun c => cost d (G * (y / b + Hodge.reach d * m / b) + 1 + c⁻¹), (y, Hodge.reach d * m), late.mono fun j late Q' cQ near => ?_⟩
  have unit (k) := h.units.unit (Θ.γ (k + 1) - Θ.γ 0)
  have cW (k) : IsConvex (hodgeZeros χ Θ pr R (y, Hodge.reach d * m) j Q' k) :=
    ((f.isPull.convex (show IsConvex (Θ.div χ j (k + 1) + (Q' - Θ.Q χ j)) from
      (cQ.add (.of_unit (unit k))).congr fun _ => by rw [Θ.div_eq χ j (k + 1)]; dsimp; ring)).const_mul y0.le).add (cR.const_mul x0)
  refine ⟨cW, fun A cA A0 low c c0 I H S U Z u t D a₀ a Δ good a0 Δ0 deg big am U0 below cZ Z0 base x₁ x₂ x₃ scale sub small deep => ?_⟩
  replace near (k) := (near (k + 1) (by simp)).smul y0.le
  have ample : IsAmple (X.self.all.rich H) u := add_sub_cancel (c • U) u ▸ (am.smul c0).add x₁
  have cu : IsConvex u.1 := ample.nef
  have more := (S.top.eventually_ge_atTop 0).mono fun _ z => cZ.const_mul z
  have legs : 0 ≤ legs χ ∘ pr := fun _ => legs_nonneg χ _
  refine key (W := hodgeZeros χ Θ pr R (y, Hodge.reach d * m) j Q') (Ω := fun _ => U) scale am.nef U0 (inv_pos.2 c0).le
    ((more.and small).mono fun i k => ⟨big, rfl, .of_nef am.nef (((x₁.add k.1).const_mul (inv_pos.2 c0).le).congr fun x => by
      change _ = c⁻¹ * (u.1 x + S.N i * Z.1 x) - U.1 x; dsimp; field_simp; ring), k.2⟩) ?_ (fun k => ⟨cW k, ?_, ?_⟩)
    (by positivity) (by positivity) (lt_two_mul_self a0) (lt_two_mul_self Δ0) (by convert deep using 2; rw [Pi.add_apply]; abel) fun k V e ω lim ε ε0 => ?_
  · replace late := e ▸ late ((Hodge.reach d + 1) * M) (by positivity) ((Hodge.reach d : ℝ) • A) (cA.const_mul (by simp)).isDivisor (low.mono fun x l =>
      (mul_le_mul (lt_add_one _).le l (A0 x) (by positivity)).trans (mul_assoc ..).ge)
    have k : X₀.ExcessTendstoZero _ atTop (fun _ => (Hodge.reach d : ℝ) • A) fun k => y • (Θ.div χ j (k + 1) + (Q' - Θ.Q χ j)) :=
      ((late.comp (tendsto_add_atTop_nat 1)).add (.of_eventually (.of_forall near))).mono (.of_forall fun k x => le_max_of_le_left (by
        dsimp; linarith only [mul_le_mul_of_nonneg_left (neg_abs_le (Q' x - Θ.Q χ j x)) y0.le]))
    exact (((k.pull f).base base legs Z0).add (.of_eventually (.of_forall fun _ => below.smul (Hodge.reach d).cast_nonneg))).mono
      (.of_forall fun _ _ => le_max_of_le_left (le_of_eq (by dsimp [hodgeZeros]; ring)))
  · exact fun V big => (((((near k).add (near k)).pull f).base base legs Z0) big).mono fun _ e => e.mono (sub_le_sub_left (posPart_mono fun x => by
      have := mul_nonneg x0 (R0 x); dsimp [hodgeZeros]; generalize pr x = x
      linarith only [this, mul_le_mul_of_nonneg_left (neg_abs_le (Q' x - Θ.Q χ j x)) y0.le, mul_nonneg y0.le (abs_nonneg (Q' x - Θ.Q χ j x))]) _)
  · obtain ⟨K, pos, dom⟩ := ((eventually_ge_atTop (0 : ℝ)).and (ample.eventually ⟨_, deg k⟩)).exists
    refine ⟨K, pos, more.mono fun i cv => ⟨?_, (IsConvex.add (show IsConvex (K • u.1 - (hodgeZeros χ Θ pr R (y, Hodge.reach d * m) j Q' k ⊔ 0)) from dom.2) (cv.const_mul pos)).congr
      fun _ => by dsimp; ring⟩⟩
    exact ((((x₂.add cv).const_mul (div_pos y0 b0).le).add ((x₃.add cv).const_mul (div_nonneg x0 b0.le))).add
      (f.isPull.convex (.of_unit (Submodule.smul_mem _ (-y) (unit k))))).congr fun x => by rw [hodgeZeros, Θ.div_eq χ j (k + 1)]; dsimp; field_simp; ring
  let W : Deg H := ⟨_, deg k⟩
  replace cW : IsConvex W.1 := (cW k).max .zero
  obtain ⟨J, _, w, θ, x, z, k⟩ := good.boundary _ (all W cW le_sup_right) 1 one_pos (u + G • W) (cu.add (cW.const_mul (le_trans (by positivity) wide)))
    ((cu.add (cW.const_mul (sub_nonneg.2 slack))).congr fun _ => by dsimp; ring) lim ε ε0
  refine ⟨J, _, w, θ, x, z, (k.and e).mono fun i ⟨k, e⟩ => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, show V i = W from Subtype.ext e, show u + S.N i • Z + U + G • W = U + (u + G • W) + S.N i • Z by abel, one_smul] at k ⊢
  exact fun _ _ f => k ⟨f.1, f.2, f.3.1, fun _ m => f.3.2 _ (insert_subset_insert (sub i) m)⟩

namespace Data
variable {L : Lin} [World L] [Arith L] [NeZero (2 * frank n - 2)] {c : Polytopes.Ready L n} (D : Data X c) {H : (convex P).Convex}

structure Leans (j : ℕ) (g : Special n) (b y : ℝ) (h u : Deg H) : Prop where
  nonneg : 0 ≤ u.1
  round : IsConvex (u.1 - y • h.1)
  polytope : IsConvex (u.1 - b • hull D.χ (c.Θ.γ 0) (resGL n g.toGL • c.Θ.Φ j) ∘ D.pr)
  rest : IsConvex (u.1 - b • D.rest)

structure Has (X' : Summit.Model P d) (slack : ℝ) {I : Type} (S : Robustness.Scale I H) (Z u : Deg H) (t : I → Transport.Test H) (a Δ : ℝ) : Prop where
  deep : Transport.Deep X' S.l t S.𝒵 (fun i => u + S.N i • Z) a
  boundary ⦃W : P → ℝ⦄ : IsConvex W → 0 ≤ W → ∀ y > (0 : ℝ), IsConvex (u.1 - slack • y • W) → (∀ᶠ i in S.l, AreSmall X'.self {y • W} ((Hecke.supportFrameCostConst d)⁻¹ • (u + S.N i • Z))) →
    Transport.Deep X' S.l t (fun i => insert (y • W) (S.𝒵 i)) (fun i => u + S.N i • Z) Δ

theorem exists_has {X' : Summit.Model P d} (f : D.total.Hom X' D.π) (F : Factor X') (all : ∀ W, IsConvex W → 0 ≤ W → W ∈ F.𝓦)
    (m0 : 0 < m) (b0 : 0 < b) : ∃ B > 0, ∃ B' : ℝ → ℝ, ∃ β ∈ D.small, ∀ᶠ j in atTop, ∀ᶠ H in Summit.Fibres.polars P, ∀ g ∈ β, ∀ g' ∈ β, ∀ y > (0 : ℝ),
    ∀ {I : Type} {S : Robustness.Scale I H} {h Z u : Deg H} {t} {a Δ z : ℝ}, F.IsBounded S h Z t a Δ → 0 < a → 0 < Δ → X'.IsBig H → IsAmple (X'.self.all.rich H) h → 0 ≤ z →
    h.1 ∈ Icc 0 (m • (majorant + majorant ∘ D.turn g') + z • Z.1) → Z.1 ∈ D.bases → D.Leans j g b y h u →
    (∀ᶠ i in S.l, (S.𝒵 i).Finite ∧ AreSmall X'.self (S.𝒵 i) ((Hecke.supportFrameCostConst d)⁻¹ • (u + S.N i • Z))) →
      Has X' F.slack S Z u t (B * (2 * (cost d 1 * a) + |B' y| * (2 * Δ))) (B * (2 * Δ + |B' y| * (2 * Δ))) := by
  obtain ⟨M, M0, low⟩ := D.low (A := majorant) (IsConvex.isDivisor Divisors.majorant_mem)
  obtain ⟨T, near, close⟩ := D.shtukas.exists_close c.Θ
  obtain ⟨B, B0, B', _, key⟩ := exists_hodge_deep (pr := D.pr) D.shtukas c.Θ f F all (D.half.convex D.rest_mem) D.rest_nonneg (M := m * M + m * M) (m := 2 * m) (by positivity) (by positivity) b0
  refine ⟨B, B0, B', _, inter_mem_inf (preimage_mem_comap (inter_mem near low)) (mem_principal_self _), ?_⟩
  filter_upwards [key, close _ one_half_pos] with j key close
  refine (eventually_countable_ball ((countable_coe_iff.1 D.countable).mono inter_subset_right)).2 fun g ⟨⟨mg, _⟩, _⟩ => ?_
  obtain ⟨cW, key⟩ := key (isHull_hull D.shtukas.units (Φ := resGL n g.toGL • c.Θ.Φ j) (c.Θ.finite j).smul_set (c.Θ.nonempty j).smul_set _).convex
    fun k l => (close _ mg (Whole.Data.mem_special g) k l j le_rfl).1
  filter_upwards [eventually_countable_forall.2 fun k => Summit.Fibres.polars_mem (Submodule.subset_span (Divisors.sup_mem (cW k) IsConvex.zero))]
    with H deg g' ⟨⟨_, low'⟩, _⟩ y y0 I S h Z u t a Δ z good a0 Δ0 big am z0 mem base leans small
  have cM : IsConvex (majorant : D.P₀ → ℝ) := Divisors.majorant_mem
  have ample : IsAmple (X'.self.all.rich H) u := add_sub_cancel (y • h) u ▸ (am.smul y0).add leans.round
  have more := (S.top.eventually_ge_atTop 0).mono fun _ z => Divisors.smul_mem z base.1.convex
  have main {𝒟 a} (a0 : 0 < a) (sub small deep) := Whole.Data.deep_le (b := B * (2 * a + |B' y| * (2 * Δ))) (key (D := 𝒟)
    (A := m • majorant + m • majorant ∘ (g'⁻¹ • ·)) ((cM.const_mul m0.le).add ((D.convex_smul _ cM).const_mul m0.le))
    (fun _ => (add_pos (mul_pos m0 (majorant_pos _)) (mul_pos m0 (majorant_pos _))).le)
    (Whole.Data.low_add (by simpa [Function.comp_def] using low.self_of_nhds 1 (by simp) m m0.le) (low' _ rfl m m0.le)) y y0 good a0 Δ0 deg big am mem.1
    (fun U large => (eventually_le base D.footed.comes_size).exists.elim fun N e => (eventually_ge_atTop (2 * m * N + z)).mono fun N' l => .of_nonneg fun p => by
      have k₁ := D.majorant_le p; have k₂ := D.majorant_le (D.turn g' p); have k₃ := mem.2 p
      have k₄ := congrFun (D.turns_eq g' ▸ D.footed.comes_size.fixed _) p; have k₅ := congrFun (D.rest_turn g') p
      simp only [Pi.add_apply, Function.comp_apply, D.pr_action, Pi.smul_apply, smul_eq_mul] at k₁ k₂ k₃ k₄ k₅
      refine sub_nonneg.2 (le_add_of_nonneg_of_le (large.nonneg p) (le_trans (max_le ?_ (add_nonneg (mul_nonneg (mul_pos two_pos m0).le (D.footed.size_nonneg p))
        (mul_nonneg z0 (nonneg base p))))
        (by change _ ≤ N' * Z.1 p; linarith only [mul_le_mul_of_nonneg_left (show _ ≤ N * Z.1 p from e p) (mul_pos two_pos m0).le, mul_le_mul_of_nonneg_right l (nonneg base p)])))
      change h.1 p - (m * majorant (D.pr p) + m * majorant (g'⁻¹ • D.pr p) + 2 * m * D.rest p) ≤ 2 * m * D.footed.size p + z * Z.1 p
      grw [k₃, k₁, k₂, k₄, k₅]; linarith only) base.1.convex (nonneg base) (negligible base _ D.comes_legs) leans.round leans.polytope leans.rest
    ⟨more.mono fun i m => ample.add (show S.N i • Z ∈ (X'.self.all.rich H).nef from m), u, ⟨ample.nef, leans.nonneg, let ⟨t, p, l⟩ := ample; lt_of_lt_of_le (by rw [X'.vol_smul H.2 p.le]; exact mul_pos (pow_pos p d) big.pos)
      ((Summit.Model.Effective.of_convex (X := X') l).vol_le (A := t • H.1) (B := u.1) (Divisors.smul_mem p.le H.2) ample.nef)⟩,
      fun N => (S.top.eventually_ge_atTop N).mono fun _ l => add_le_add le_rfl (smul_le_smul_of_nonneg_right l (nonneg base))⟩ sub small deep) (by gcongr; exact le_abs_self _)
  exact ⟨main (mul_pos (cost_twist_constant_pos d 1) a0) (fun _ => subset_rfl) small (by
      simpa only [one_smul] using Fine.deep_more (c := 1) good.deep (more.mono fun i m => ⟨IsConvex.add am.nef m, by simpa using! ample.nef⟩) a0.le one_pos (by rw [one_mul])),
    fun W cv pos x z dom tiny => main Δ0 (fun _ => subset_insert ..) ((small.and tiny).mono fun _ k => ⟨k.1.1.insert _, forall_mem_insert.2 ⟨k.2 _ rfl, k.1.2⟩⟩)
      (good.boundary W (all W cv pos) x z u ample.nef dom)⟩

end Data

end FormsAsCovers.Summit.Robustness.Whole.SquareSetting
