import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.TowerTest
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.SlowDecay
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.CommonWalls

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Close Filter Topology NumberField MeasureTheory
open Grand (HasField Fld frank Arith thetaCode)
open Grand.Limit (Divisors IsConvex majorant)
open FormsAsCovers.Graph (Pair IsGauss)
open FormsAsCovers.Infinity.True (IsFamily)
open GaussianFoundations (Lin World Flow)
open GaussianFoundations.Ideles (Place DegOne)

variable {L : Lin} [World L] [Arith L] {n N : ℕ} [HasField n] [NeZero n] [NeZero N] [IsPrincipalIdealRing (𝓞 (Fld n))]
  [IsGauss (Fld n)] {Z : Flow} {W : GaussianFoundations.Integers.Cover (thetaCode L) Z} {Λ : LanglandsGroupTheory.Labels W (Fld n)} {Fr : DegOne (Fld n) → flow Λ} {S : Finset (Place (Fld n))}
  {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {h : Recurrence (Fld n)}

variable (N Fr S φ h) in
def Solves : Prop := (∀ 𝔭 ∉ S, ↑N ∉ 𝔭.asIdeal) ∧ ∀ (C : LieCover Λ) {P : Type} [Divisors P] {pr : P → Pair n}
  (X : Cover.Bands (n := Graph.base n) C.R C.labels S (C.q ∘ Fr) fun p => (pr p).det) {l : List ((P → Pair n) × ℂ)}, (∀ x ∈ l, Near.IsSquare pr x.1) → l.length ≤ 2 →
    ∀ (d : ℕ) [NeZero d], HasDensities (n := n) N d φ X.base l (h.Holds (C.q ∘ Fr))

theorem eventually_solves {α : Place (Fld n) → Fin (frank n) → ℂ} (abs : LanglandsGroupTheory.IsAbsolute W) (true : Λ.IsTrue (Period.Fast.ordinary L n)) (frob : AreFrobenius Λ Fr) (rank : 2 ≤ frank n)
    (tame : FormsAsCovers.Tests.Cusp.IsTame N φ) (satake : ∀ᶠ v : Place (Fld n) in cofinite, RamanujanBound.Statement.HasSatake v φ (α v)) (ramanujan : ∀ᶠ v in cofinite, ∀ i, ‖α v i‖ = 1) :
    ∀ᶠ S in atTop, Solves N Fr S φ (recurrence ramanujan 2) := by
  filter_upwards [exists_density abs true frob rank tame satake ramanujan] with S ⟨good, all⟩
  refine ⟨good, fun C P _ pr X l sq len d _ => ?_⟩
  have := X.countable.1.to_subtype
  filter_upwards [all C.restricts C.lie X (fun x i => ⟨(sq x i).snd, (sq x i).det⟩) len d, eventually_summands,
    eventually_theories_of_rich (eventually_countable_forall.2 (X.isThick (pr · |>.det_fixed)))] with T dens ⟨_, parts⟩ slack a χ V test along
  obtain ⟨-, g, dens, sol⟩ := dens test (slack · parts along)
  exact ⟨⟨@along, (slack · parts along)⟩, g, dens, (holds_onto _ C.onto.surjective).1 sol.holds⟩

theorem abs_moment_le {Y : Flow} {ψ g : Y → ℝ} {y a : ℝ} (c : Continuous ψ) (k : HasCompactSupport ψ) (near : ∀ z, ψ z ≠ 0 → |Y.pos z| ≤ y)
    (le : ∀ z, |Y.pos z| ≤ y → |g z| ≤ a) : |∫ z, ψ z * g z| ≤ (∫ z, |ψ z|) * a :=
  (norm_integral_le_of_norm_le (f := fun z => ψ z * g z) ((c.integrable_of_hasCompactSupport k).abs.mul_const a) (.of_forall fun z => by
    by_cases e : ψ z = 0
    · simp [e]
    · grw [Real.norm_eq_abs, abs_mul, le z (near z e)])).trans_eq (integral_mul_const ..)

set_option maxHeartbeats 800000 in
theorem exists_hasUniformTameNorm {Q : Type} [Divisors Q] {pr : Q → Pair n} (fam : IsFamily pr) (rank : 2 ≤ frank n) (tame : FormsAsCovers.Tests.Cusp.IsTame N φ) :
    ∃ G : Q → ℝ, IsConvex G ∧ ∀ {S h} {P J : Type} [Divisors P] [Countable J] {d r} [NeZero d] {X : Summit.Model P d} {f U Θ : P → ℝ} {s : Fin r → P → ℝ} {i ρ} {pr' : P → Pair n}
      (B : TowerBands Fr S pr') {K : FactorListData P n} {l : List ((P → Q) × ℂ)} {x : J → _} {y : ℝ} (big : X.IsBig U), Solves N Fr S φ h → K.IsTrue N φ pr' ρ →
      Transport.IsSpare X → X.IsGrid f s → majorant ∈ Deg ⟨U, big.convex⟩ → Polytope.Exceeds X (f + ∑ j, s j) majorant U Θ →
      f = (pr' · |>.det.z) → s i = (pr' · |>.det.mirror.z) → K.forms = l.map (.map (pr ∘ ·) id) → l.length ≤ 2 →
      (∀ π ∈ l, Exact.Pulls π.1 ∧ ‖π.2‖ ≤ 1 ∧ IsConvex (U - G ∘ π.1)) → (∀ υ ∈ K.lines, ∃ j ≠ i, s j = υ ⊔ 0) → 0 ≤ y →
      (∀ j, x j ∈ B.gives N d φ h K ∧ (x j).1 ∈ wallBoundedTests K.lines.length X f U s i ∧ (∀ L, (x j).1 L ∈ finites P d) ∧ ∀ z, (x j).2 z ≠ 0 → |(flow Λ).pos z| ≤ y) →
      ∃ e : Extras X f s i, ∀ᶠ M in slowly, ∀ᶠ H in polars P, X.IsBig H.1 → ∀ a b : ℚ, 0 < a → 0 < b → ∃ A, ∀ (F : Finset J) (c : J → ℝ),
        (∀ g, h.Holds Fr g → (∀ z, |(flow Λ).pos z| ≤ y → |g z| ≤ 1) → |∑ j ∈ F, c j * ∫ z, (x j).2 z * g z| ≤ 1) →
          HasUniformTameNorm K.lines.length X H A (fun m L N => mainPart Θ s i a b L N + (m + 1 : ℝ)⁻¹ • e.rest U (M L) L N) (∑ j ∈ F, c j • (x j).1) := by
  obtain ⟨G, cG, main⟩ := exists_onTame fam rank tame
  refine ⟨G, cG, ?_⟩
  intro S h P J _ _ d r _ X f U Θ s i ρ pr' B K l x y big solves plan spare grid maj exceeds fast slow forms len factors coords py mem
  obtain ⟨C, pC, main⟩ := main d (max 2 K.lines.length) y 1 le_rfl
  let v (q : Σ F : Finset J, F → ℚ) := ∑ j, (q.2 j : ℝ) • x j
  have fst (q) : (v q).1 = ∑ j, (q.2 j : ℝ) • (x j).1 := Prod.fst_sum
  obtain ⟨e, deep⟩ := exists_common (k := K.lines.length) (U := U) grid (t := fun q => (v q).1) fun q => by
    rw [fst]; exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (mem j).2.1
  obtain ⟨K₀, p₀, main⟩ := main e big spare grid maj
  let Γ := {g // h.Holds Fr g ∧ ∀ z, |(flow Λ).pos z| ≤ y → |g z| ≤ 1}
  let μ (j) (g : Γ) := ∫ z, (x j).2 z * g.1 z
  have round (q : Σ F : Finset J, F → ℚ) (le : ∀ g, |∑ j, q.2 j * μ j g| ≤ 1) : ∀ k ≥ K₀, ∀ a ≥ K₀, Polytope.IsTameFor e K.lines.length U a k C (v q).1 := by
    obtain ⟨j, each⟩ := (show v q ∈ B.gives N d φ h K from Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (mem j).1).2.exists
    choose Ψ int same using each
    have := (B.X j).countable.2
    have one : (1 : ℝ) ≤ Grand.fdeg (Graph.base n) := Nat.one_le_cast.2 Module.finrank_pos
    obtain ⟨I⟩ := (B.legs j).to_subtype
    intro k long
    refine main k long (D := (B.X j).base) (S := S) (J := I) (l := l) (Ψ := Ψ)
      ⟨Grand.fdeg (Graph.base n), one, funext fun p => by simp [fast, (B.X j).orders.fast, field]⟩ (by rw [slow]; exact (B.X j).hasDegrees plan.family.dets)
      ((B.X j).good I I.2) (le_max_of_le_left len) (le_max_right ..) (fun π m => ⟨(factors π m).1, ?_, (factors π m).2.1⟩) (by simpa using (factors · · |>.2.2)) coords
      (forms ▸ solves.2 _ (B.X j) (l := K.forms) (List.forall_mem_map.2 (plan.each · · |>.1)) (by simpa [forms]) d) (deep q).choose_spec
      fun L => ⟨forms ▸ int L, ?_, fun g a sol bound => le_of_forall_gt_imp_ge_of_dense fun b lt => ?_⟩
    · have sq := (List.forall_mem_map (P := fun x : _ × ℂ => Near.IsSquare pr' x.1)).2 (plan.each · · |>.1) (pr ∘ π.1, π.2)
        (show _ ∈ K.forms from forms ▸ List.mem_map_of_mem m)
      exact (B.X j).isFactor sq.snd sq.det rank solves.1
    · rw [fst, Finset.sum_apply]; exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ((mem j).2.2.1 L)
    have pos := ((abs_nonneg _).trans (bound 1 (by simpa))).trans_lt lt
    have up := (holds_onto h (B.C j).onto.surjective).2 sol
    have := le ⟨b⁻¹ • (g ∘ (B.C j).q), up.smul _, fun z near => by
      simpa [abs_of_pos pos, inv_mul_le_one₀ pos] using (bound _ (((B.C j).restricts.pos z).symm ▸ near)).trans lt.le⟩
    simp only [μ, Pi.smul_apply, smul_eq_mul, mul_left_comm _ b⁻¹, integral_const_mul, ← Finset.mul_sum, abs_mul, abs_inv, abs_of_pos pos, inv_mul_le_one₀ pos] at this
    refine (congrArg abs ((same L g sol).trans ?_)).trans_le this
    simp only [v, Prod.snd_sum, Finset.sum_apply, Finset.sum_mul, ← integral_const_mul, ← mul_assoc]
    exact integral_finsetSum _ fun j _ => (((mem j).1.1.1.const_mul _).mul up.1).integrable_of_hasCompactSupport (mem j).1.1.2.mul_left.mul_right
  have all (w : {w : ℚ × ℚ // 0 < w.1 ∧ 0 < w.2}) : ∃ A, ∀ q : {q : Σ F : Finset J, F → ℚ // ∀ g, |∑ j, q.2 j * μ j g| ≤ 1}, ∀ᶠ M in slowly, ∀ᶠ H in polars P, X.IsBig H.1 →
      HasUniformTameNorm K.lines.length X H A (fun m L N => mainPart Θ s i w.1.1 w.1.2 L N + (m + 1 : ℝ)⁻¹ • e.rest U (M L) L N) (v q).1 := by
    obtain ⟨pa, pb⟩ : (0 : ℝ) < w.1.1 ∧ (0 : ℝ) < w.1.2 := mod_cast w.2
    obtain ⟨C', -, hodge⟩ := Polytope.exists_hodge (i := i) grid big pb
    have cast := tendsto_natCast_atTop_atTop (R := ℝ)
    refine ⟨_, fun q => eventually_hasUniformTameNorm (A := C' * C) pa pb ?_⟩
    filter_upwards [(cast.atTop_mul_const pb).eventually_ge_atTop K₀, (cast.atTop_mul_const pa).eventually_ge_atTop K₀,
      cast.eventually_gt_atTop 0] with M k one pos
    exact hodge exceeds (deep q).choose_spec (p₀.trans one) (p₀.trans k) pC.le (round q q.2 _ k _ one) _ (inv_pos.2 pos)
  choose A all using all
  refine ⟨e, ?_⟩
  filter_upwards [eventually_countable_forall.2 (eventually_countable_forall.2 <| all ·)] with M all
  filter_upwards [eventually_countable_forall.2 (eventually_countable_forall.2 <| all ·)] with H all big a b pa pb
  exact ⟨_, fun F c le => HasUniformTameNorm.of_rational (t := fun j => (x j).1) (μ := μ) (A := A ⟨(a, b), pa, pb⟩) (fun j => ⟨_, fun g => abs_moment_le (mem j).1.1.1 (mem j).1.1.2 (mem j).2.2.2 g.2.2⟩)
    (fun F q le => fst ⟨F, q⟩ ▸ all ⟨(a, b), pa, pb⟩ ⟨⟨F, q⟩, le⟩ big) F c fun g => le g g.2.1 g.2.2⟩

end FormsAsCovers.Summit.Fibres
