import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.FactorBound

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Close Filter Topology NumberField MeasureTheory
open Real (exp)
open Grand (HasField Fld frank fdeg Arith thetaCode)
open Grand.Limit (Divisors IsConvex units majorant)
open FormsAsCovers.Graph (Pair IsGauss)
open FormsAsCovers.Near.Copy (whole)
open GaussianFoundations (Lin World Flow)
open GaussianFoundations.Ideles (Place DegOne)

variable {P₀ P P' : Type} [Divisors P₀] [Divisors P] [Divisors P'] {d₀ d d' : ℕ} {X₀ : Summit.Model P₀ d₀} {X : Summit.Model P d} {X' : Summit.Model P' d'} {ρ : P' → P}

variable (X) in
theorem exists_large {V : P → ℝ} (c : IsConvex V) : ∃ (U : _) (big : X.IsBig U), majorant ∈ Deg ⟨U, big.convex⟩ ∧ V ∈ Deg ⟨U, big.convex⟩ ∧ IsConvex (U - V) := by
  obtain ⟨C, size⟩ := c.exists_size
  have m : IsConvex (majorant (P := P)) := Divisors.majorant_mem
  have rest := (m.const_mul size.nonneg).add X.isConvex_first
  have all := (c.add m).add rest
  have le (p) : X.first p ≤ V p + majorant p + (C * majorant p + X.first p) := by linarith [abs_le.1 (size p), Grand.Limit.majorant_pos p]
  exact ⟨_, ⟨all, X.first_nonneg.trans le, X.vol_first.trans_le ((Model.Effective.of_nonneg (X := X) (sub_nonneg.2 le)).vol_le X.isConvex_first all)⟩,
    Model.mem_deg_of_dominates (Tests.Space.polar _).2 ⟨all.add m, (c.add rest).congr fun p => show _ = V p + majorant p + (C * majorant p + X.first p) - _ by ring⟩,
    Model.mem_deg_of_dominates (Tests.Space.polar _).2 ⟨all.add c, (m.add rest).congr fun p => show _ = V p + majorant p + (C * majorant p + X.first p) - _ by ring⟩, (m.add rest).congr fun _ => by dsimp; ring⟩

variable (X) in
theorem exists_big_polar {p : (convex P).Convex → Prop} (h : ∀ᶠ H in polars P, p H) : ∃ H, X.IsBig H.1 ∧ p H :=
  let ⟨_, c, h⟩ := exists_polar h; let ⟨_, big, _, m, _⟩ := exists_large X c; ⟨_, big, h _ m⟩

variable {L : Lin} [World L] [Arith L] {n N : ℕ} [HasField n] [NeZero n] [NeZero N] [NeZero d] [NeZero d'] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {Z : Flow}
  {W : GaussianFoundations.Integers.Cover (thetaCode L) Z} {Λ : LanglandsGroupTheory.Labels W (Fld n)} {Fr : DegOne (Fld n) → flow Λ} {S : Finset (Place (Fld n))} {pr : P₀ → Pair n}
  {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {h : Recurrence (Fld n)} {κ : Exact.TheoryConstantsCost}

variable (N d φ h) in
structure Flight (B : TowerBands Fr S pr) (K : FactorListData P₀ n) (y : ℝ) (𝓛 : Set (ℕ → PolarisedTester P₀)) where
  J : Type
  [countable : Countable J]
  x : J → (ℕ → PolarisedTester P₀) × (flow Λ → ℝ)
  c : (flow Λ → ℝ) →ₗ[ℝ] J →₀ ℝ
  mem (j) : x j ∈ B.gives N d φ h K ∧ (x j).1 ∈ 𝓛
  gives {ψ} : B.IsProfile y ψ → ((c ψ).linearCombination ℝ (x · |>.1), ψ) ∈ B.gives N d φ h K

def Flight.test {B : TowerBands Fr S pr} {K y 𝓛} (F : Flight d N φ h B K y 𝓛) : (flow Λ → ℝ) →ₗ[ℝ] ℕ → PolarisedTester P₀ := Finsupp.linearCombination ℝ (F.x · |>.1) ∘ₗ F.c

theorem filtered_in {M : Type} [AddCommGroup M] [Module ℝ M] {V : Submodule ℝ M} {t : ℕ → M} (h : ∀ j, t j ∈ V) (w L) : filtered w t L ∈ V :=
  V.sum_mem fun _ _ => V.smul_mem _ (h _)

namespace FactorWithLines
variable (w : FactorWithLines pr X₀ X) (K : FactorBandData N pr S φ κ) (B : TowerBands Fr S pr) (v : Weights) (y₀ y₁ : ℝ)

def basic {M : Type} [AddCommGroup M] [Module ℝ M] (t : ℝ → (P₀ → ℝ) → M) (o : Option ((ℤ → P₀ → ℝ) × ℝ)) (L : ℕ) : M :=
  filtered v (o.elim (K.plain t <| y₁ + ·) fun x => K.signed y₀ x.1 t x.2) (2 * L)

theorem basic_mem {M : Type} [AddCommGroup M] [Module ℝ M] {V : Submodule ℝ M} {t : ℝ → (P₀ → ℝ) → M} (h : ∀ s, ∀ D ∈ (whole P₀).Div, t s D ∈ V) {o : Option ((ℤ → P₀ → ℝ) × ℝ)}
    (unit : ∀ x ∈ o, ∀ j, x.1 j ∈ units P₀) (L) : basic K v y₀ y₁ t o L ∈ V := by
  have plain (s) : K.plain t s ∈ V := V.smul_mem _ (h _ _ (K.div s).1)
  obtain _ | x := o
  · exact filtered_in (fun _ => plain _) ..
  exact filtered_in (fun j => V.smul_mem _ (V.sub_mem (V.smul_mem _ (h _ _ (blend_div (K.div _).1 (K.div _).2
    (Submodule.smul_mem _ _ (Submodule.smul_mem _ x.2 (unit x rfl j))) (K.le _).1 (K.le _).2))) (plain _))) ..

theorem basic_map {M M' : Type} [AddCommGroup M] [Module ℝ M] [AddCommGroup M'] [Module ℝ M'] (t : _ → _ → M) (t' : _ → _ → M') (o L) :
    basic K v y₀ y₁ (fun s D => (t s D, t' s D)) o L = (basic K v y₀ y₁ t o L, basic K v y₀ y₁ t' o L) := by
  cases o <;> exact Prod.ext Prod.fst_sum Prod.snd_sum

def plainProfile (z : flow Λ) : ℝ := (fdeg n : ℝ)⁻¹ * K.window (w.growth + 1) ((flow Λ).pos z - y₁)

variable {v y₀ y₁}

set_option maxHeartbeats 1600000 in
theorem exists_flight (lift : Lifting X X' ρ) (factors : FactorBandData.AreFactors pr (w.σ ∘ ρ) (w.l.map fun x => (x.1 ∘ ρ, x.2)) (w.spare.map (· ∘ ρ)))
    (costs : Exact.modelConstantsCost d ≤ κ ∧ Exact.modelConstantsCost d' ≤ κ) (deep : w.IsDeep K) (far : K.AreFar X₀ (pr · |>.det.z) (pr · |>.det.mirror.z)) {U Θ} (cU : IsConvex U)
    (exceeds : Polytope.Exceeds X ((fun p => (pr (w.σ p)).det.z) + ∑ j, w.s j) majorant U Θ) (solves : Solves N Fr S φ h) (frob : AreFrobenius Λ Fr)
    (recovers : ∀ f, h.Holds Fr f → v.Recovers f) (rational : ∃ a b : ℚ, y₀ = a ∧ y₁ = b) {y} (near : |y₀| ≤ 1 / 2) (large : |y₁| + 1 ≤ y) {𝓛} :
    letI t := basic K v y₀ y₁ fun s D => (w.plan ρ K).test d' s (D ∘ w.σ ∘ ρ)
    t none ∈ 𝓛 → (∀ i, ∀ x ∈ thetas (B.X i).toGraphs, ∀ᶠ ε in 𝓝[>] 0, t (some (x.2, ε)) ∈ 𝓛) →
    ∃ F : Flight d' N φ h (B.pull factors.pulls (lift.unit _ <| w.lifting.unit · ·)) (w.plan ρ K) y 𝓛, F.test (w.plainProfile K y₁) = t none ∧
      ∀ Z ≥ ((fun p => (pr (w.σ p)).det.z) + ∑ j, w.s j) ∘ ρ, ∃ p : Padding X' Z (w.s w.i ∘ ρ), ∀ᶠ H in polars P', ∀ a b : ℚ, 0 < a → 0 < b → ∃ A, ∀ ⦃ψ⦄, B.IsProfile y ψ →
        p.Bears (w.l.length + w.spare.length) H (Θ ∘ ρ) ((∑ j ∈ {w.i}ᶜ, w.s j) ∘ ρ) (w.s w.i ∘ ρ) a b A (F.test ψ) := by
  intro plain signed
  obtain ⟨y₀, y₁, rfl, rfl⟩ := rational
  have len : (K.plan w.σ w.l w.spare).lines.length = w.l.length + w.spare.length := by simp [FactorListData.lines, FactorBandData.plan]
  have e₁ : (K.plan w.σ w.l w.spare).forms.length = w.l.length := by simp [FactorListData.forms, FactorBandData.plan]
  have e₂ : (w.plan ρ K).forms.length = w.l.length := by simp [FactorListData.forms, FactorBandData.plan]
  let B₁ := B.pull w.factors.pulls w.lifting.unit
  let B₂ := B.pull factors.pulls (lift.unit _ <| w.lifting.unit · ·)
  let t₁ := basic K v y₀ y₁ fun s D => (K.plan w.σ w.l w.spare).test d s (D ∘ w.σ)
  let t₂ := basic K v y₀ y₁ fun s D => (w.plan ρ K).test d' s (D ∘ w.σ ∘ ρ)
  choose m θ spans using B.exists_thetas h K.toNestedBandPair frob near w.growth
  let ψ (o : Option (Σ i, Fin (m i))) : flow Λ → ℝ := o.elim (w.plainProfile K y₁) fun j z => (θ j.1 j.2).1.1 ((B.C j.1).q z) * K.window w.growth ((flow Λ).pos z - y₀)
  have each (j : Σ i, Fin (m i)) : ∃ ε, letI o := some ((θ j.1 j.2).1.2, ε)
      (t₁ o, ψ j) ∈ B₁.gives N d φ h (K.plan w.σ w.l w.spare) ∧ (t₂ o, ψ j) ∈ B₂.gives N d' φ h (w.plan ρ K) ∧ t₂ o ∈ 𝓛 := by
    obtain ⟨early, _, -, unit⟩ := of_thetas (θ j.1 j.2).2
    have a := TowerBands.signed_gives (d := d) (B := B₁) recovers (K.suits_pull w.factors) (i := j.1) (x := (_, ((θ j.1 j.2).1.2 · ∘ w.σ))) early
      (fun t => ⟨w.lifting.unit _ (unit t).1.1, fun _ => (unit t).2 _⟩) y₀
    have b := TowerBands.signed_gives (d := d') (B := B₂) recovers (K.suits_pull factors) (i := j.1) (x := (_, ((θ j.1 j.2).1.2 · ∘ w.σ ∘ ρ))) early
      (fun t => ⟨lift.unit _ (w.lifting.unit _ (unit t).1.1), fun _ => (unit t).2 _⟩) y₀
    rw [e₁] at a; rw [e₂] at b
    exact (a.and (b.and (signed _ _ (θ j.1 j.2).2))).exists
  choose ε each using each
  let o (j : Option (Σ i, Fin (m i))) := j.map fun j => ((θ j.1 j.2).1.2, ε j)
  have unit (j) : ∀ x ∈ o j, ∀ t, x.1 t ∈ units P₀ := Option.forall_mem_map.2 fun j _ t => ((of_thetas (θ j.1 j.2).2).2.choose_spec.2 t).1.1
  replace each : ∀ j, (t₁ (o j), ψ j) ∈ B₁.gives N d φ h (K.plan w.σ w.l w.spare) ∧ (t₂ (o j), ψ j) ∈ B₂.gives N d' φ h (w.plan ρ K) ∧ t₂ (o j) ∈ 𝓛 := by
    have a := TowerBands.plain_gives (d := d) (B := B₁) recovers (K.suits_pull w.factors) y₁
    have b := TowerBands.plain_gives (d := d') (B := B₂) recovers (K.suits_pull factors) y₁
    rw [e₁] at a; rw [e₂] at b
    exact Option.forall.2 ⟨⟨a, b, plain⟩, each⟩
  obtain ⟨c, first, all⟩ := TowerBands.exists_linear (B := B₂) (y := y) (x := fun j => (t₂ (o j), ψ j)) (each · |>.2.1) (o := none)
    (fun e => K.pos.ne' (by simpa [ψ, plainProfile, NestedBandPair.window, Module.finrank_pos.ne'] using congrFun e ((flow Λ).real y₁))) fun k => by
      obtain ⟨i, χ, cont, compact, rfl⟩ := k.level
      obtain ⟨a, e⟩ := spans i cont compact
      exact ⟨∑ l, .single (some ⟨i, l⟩) (a l), fun g s => .trans (by rw [← Finsupp.sum_finsetSum_index] <;> simp [ψ, add_mul]) (e g s)⟩
  refine ⟨⟨_, _, c, (each · |>.2), (all · |>.1)⟩, (congrArg (Finsupp.linearCombination ℝ _) first).trans ((Finsupp.linearCombination_single ..).trans (one_smul ..)), fun Z le => ?_⟩
  obtain ⟨⟨G, cG, endures⟩, U₀, c₀, deep⟩ := And.intro (exists_hasUniformTameNorm (Fr := Fr) K.suits.family (Nat.le_of_succ_le K.suits.rank) K.suits.tame) deep
  have sum {l : List ((P → P₀ × ℝ) × ℂ)} (sub : l ⊆ w.l) : IsConvex (l.map fun x p => G (x.1 p).1).sum :=
    List.sum_induction IsConvex (fun _ _ => .add) .zero (List.forall_mem_map.2 fun x i => (Exact.Pulls.fst.comp (w.factors.each x (sub i)).1 cG :))
  obtain ⟨V, big, maj, -, more⟩ := exists_large X ((c₀.add cU).add (sum (.refl _)))
  replace deep := deep V ((more.add (cU.add (sum (.refl _)))).congr fun _ => by dsimp; ring)
  obtain ⟨e, slow⟩ := endures B₁ (l := w.l.map fun x => ((x.1 · |>.1), x.2)) (x := fun j => (t₁ (o j), ψ j)) (y := y) (i := w.i) big solves (K.suits_pull w.factors).toIsTrue
    w.isSpare w.grid maj (exceeds.more zero_le_one ((more.add (c₀.add (sum (.refl _)))).congr fun _ => by dsimp; ring)) rfl w.slow
    (by simp [FactorListData.forms, FactorBandData.plan, Function.comp_def]) (by simpa using w.few) (List.forall_mem_map.2 fun x i => ⟨Exact.Pulls.fst.comp (w.factors.each x i).1, by
      obtain e | e : x.2 = 1 ∨ x.2 = .I := by simpa using (w.factors.each x i).2.2.2.2
      all_goals simp [e], by
      obtain ⟨a, b, e⟩ := List.append_of_mem i
      exact (more.add ((c₀.add cU).add (sum (l := a ++ b) (by simp [e])))).congr fun _ => by simp [e]; ring⟩)
    (by simpa only [FactorListData.lines, FactorBandData.plan, List.map_map] using! w.coords) (by linarith [abs_nonneg (y₁ : ℝ)]) fun j => ⟨(each j).1, by
      rw [len]
      obtain _ | j := j
      · have k := NestedBandPair.IsDeep.plain (f := fun p => (pr p).det.z) (a := fun p => (pr p).det.mirror.z) (σ := w.σ) (R := K.toNestedBandPair) deep far w.lifting.hom.some w.slow y₁
        exact NestedBandPair.filtered_deep (t := fun j : ℕ => (K.pull w.factors.pulls).plain ((K.plan w.σ w.l w.spare).test d) ((y₁ : ℝ) + j)) k v
      have k := NestedBandPair.IsDeep.signed (f := fun p => (pr p).det.z) (a := fun p => (pr p).det.mirror.z) (σ := w.σ) (R := K.toNestedBandPair) deep far
        w.lifting.hom.some w.slow y₀ (G := (B.X j.1).toGraphs) (x := (θ j.1 j.2).1) (θ j.1 j.2).2 (ε j)
      exact NestedBandPair.filtered_deep (t := (K.pull w.factors.pulls).signed y₀ ((θ j.1 j.2).1.2 · ∘ w.σ) ((K.plan w.σ w.l w.spare).test d) (ε j)) k v,
      basic_mem K v y₀ y₁ (fun _ _ _ => K.test_finite w.factors costs.1 ..) (unit j), fun z ne => by
      cases j <;> linarith [K.window_near (right_ne_zero_of_mul ne), K.small, abs_nonneg (y₁ : ℝ), abs_sub_abs_le_abs_sub ((flow Λ).pos z) y₀, abs_sub_abs_le_abs_sub ((flow Λ).pos z) y₁]⟩
  obtain ⟨M, generic, lim⟩ := (slow.and tendsto_slowly).exists
  obtain ⟨⟨p, same⟩, _, pos, size⟩ := And.intro (e.exists_padding w.grid big lim) lift.pulls.size
  have pair (j L) : (t₁ (o j) L, t₂ (o j) L) ∈ matching X X' ρ := by
    rw [← basic_map]; exact basic_mem K v y₀ y₁ (fun s _ m => w.test_matching K factors costs s (w.factors.pulls.div m)) (unit j) L
  have deg {u : P → ℝ} (c : IsConvex u) : ∀ᶠ H in polars P, u ∈ Deg H := polars_mem (Tests.Space.mem_div c)
  obtain ⟨H, bigH, bounds, pair, mem, mΘ, ms⟩ := exists_big_polar X (generic.and ((eventually_countable_forall.2 fun j => eventually_countable_forall.2 (pair j)).and
    ((eventually_countable_forall.2 fun L => (deg (p.isConvex L).1).and (deg (p.isConvex L).2)).and ((deg exceeds.convex).and (eventually_all.2 (deg <| w.grid.segment · |>.convex))))))
  obtain ⟨C, pull⟩ := exists_hasUniformTameNorm_pull (P := P) (P' := P') d d'
  refine ⟨p.pull lift.hom.some pos size le, ?_⟩
  filter_upwards [eventually_countable_forall.2 fun j => eventually_countable_forall.2 (pair j), polars_mem (Tests.Space.mem_div (lift.pulls H.2))] with H' pair dom a b pa pb
  obtain ⟨A, bounds⟩ := bounds bigH a b pa pb
  have main (L N : ℝ) : mainPart Θ w.s w.i a b L N = (b : ℝ) • (Θ + N • ∑ j ∈ {w.i}ᶜ, w.s j) + (a * exp (L / 9) * N) • w.s w.i := by
    rw [mainPart, Fintype.sum_eq_add_sum_compl w.i, Finset.sum_congr rfl fun j m => by rw [Function.update_of_ne (by simpa using m)], ← Finset.smul_sum, Function.update_self]
    module
  refine ⟨C * |A|, fun χ prof => pull (t := ∑ j ∈ (c χ).support, c χ j • t₁ (o j))
    (b := fun m L N => (b : ℝ) • (Θ + N • ∑ j ∈ {w.i}ᶜ, w.s j) + (a * exp (L / 9) * N) • w.s w.i + (m + 1 : ℝ)⁻¹ • (p.tiny L + N • p.wall L)) lift.hom.some dom
    (fun m κ z δ pos => ((bounds (c χ).support (c χ) (all ⟨prof.1, prof.2, prof.3, prof.4⟩).2 m κ z δ pos).and same).mono fun L k => by simpa only [k.2, main, len] using k.1) (fun m L N z => ⟨?_, ?_⟩)
    fun L π eq Y Y' F E x y z => ?_⟩
  · exact (((exceeds.convex.add (IsConvex.const_mul ((convex P).Convex.sum_mem fun j _ => (w.grid.segment j).convex) z)).const_mul (Rat.cast_nonneg.2 pb.le)).add
      ((w.grid.segment _).convex.const_mul (by positivity))).add (((p.isConvex L).1.add ((p.isConvex L).2.const_mul z)).const_mul (by positivity))
  · have := (Deg H).sum_mem (t := {w.i}ᶜ) fun j _ => ms j
    obtain ⟨x, y⟩ := mem L
    exact add_mem (add_mem ((Deg H).smul_mem _ (add_mem mΘ ((Deg H).smul_mem _ this))) ((Deg H).smul_mem _ (ms _))) ((Deg H).smul_mem _ (add_mem x ((Deg H).smul_mem _ y)))
  simp only [Transport.value, Flight.test, LinearMap.comp_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => congrArg (c χ j * ·) (pair j L π eq F E x y z)

end FactorWithLines
end FormsAsCovers.Summit.Fibres
