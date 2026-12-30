import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Tilts.SequenceLevels
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Tilts.CornerLattices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Kernels.KernelFlow
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Formula.CornerBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Formula.FiniteProduct

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Short
open Filter Topology Main Joint
open GaussianFoundations GaussianFoundations.Laurent
open Grand.Variety (Consts)
open Grand.Limit (Divisors IsConvex majorant)
open Subquotient₃ (Script)
open scoped NNReal

variable {G : Given} {C : Choices G} {P P₀ α ι K Ψ : Type} [Divisors P] [Divisors P₀] [Nonempty P₀] [Fintype α] [Fintype ι] [DecidableEq ι] {d d₀ N' : ℕ} [NeZero d] [NeZero d₀]
  {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {turn : (α → Cover.Model.Special G.n) → P → P} {w : Fibres.FactorWithLines C.pr C.total X}

section
variable [OpField K] [OpField Ψ] [Consts K Ψ] [Grand.Variety.Serves K Ψ] {Λ : Degrees K Ψ} {R : Seeded C.o ι C.𝓖 X X₀ turn fun p => (C.pr (w.σ p)).det}
  (δ : R.along.link.Lowering R.pairing Λ) (const : X₀.k →ₒ K) (n : ℕ) (u : Counts ι d d₀) {H : (convex P).Convex} {Z V : P → ℝ} {D : Set (P → ℝ)} {b : Scales.Band P} {g : Bool → P → ℝ}
  (h : IsApt R.toFooted H.1 Z V D N' b g) (L : Line.Levels R.along.lines (polarisationWithoutLines R H) H) (k : List (Scales.LinePolynomialData d b)) (y : Scales.Point b) (𝒦 : Set (Deg H))

set_option maxHeartbeats 800000 in
def IsWorthy (a A : ℝ) (𝓔 : Finset (Deg (polarisationWithoutLines R H))) (F : P → ℝ) : Prop := ∀ ⦃W⦄ ⦃E : Sequence X _ _ _ _ W⦄ ⦃B b β m η size ω⦄ (S : h.TestCoverData E k B b β m η size ω) ⦃U⦄,
  letI 𝓓 := S.scales.limit S.L; letI c i := (4 ^ E.n i : ℝ) • F; letI top i := (u.o : ℝ) • (S.scales.E i).1 + c i; letI W := S.lattices U
  IsConvex U ∧ 0 ≤ U → (∀ j τ, ∃ m ω, Tendsto ω (𝓝 0) (𝓝 0) ∧ 𝓓.Rows R.map.wide τ m ω (Subquotient₃.family 𝓓 (W j) top)) →
  ∀ ⦃cell⦄ (T : R.Thin cell) ⦃t : ℚ⦄ (p : 0 < t) ⦃J : Type⦄ ⦃N ϑ⦄ (x : J → Subquotient₃.Spot 𝓓 N u.o ϑ) (up v v') ⦃α : Type⦄ [Fintype α] [DecidableEq α] (list : Option α → _) (deg : ℝ),
  ∀ μ > (0 : ℝ), ∀ ε > 0, ∀ᶠ θ in 𝓝[>] 0, ∀ (s : Script list δ n ((t : ℝ) • (convex P₀).polar (polarisationWithoutLines R H)) H.1) ⦃O : ℕ⦄, d₀ < O →
    (s.a = deg ∧ μ ≤ s.b.n * ‖s.b.e‖ ∧ ∀ v, μ ≤ ‖s.b.act v v 1‖) → s.Fits ((t : ℝ) • (O : ℝ) • (polarisationWithoutLines R H).1) → s.IsTied const θ →
    (∀ j ≤ n, ∀ e ∈ 𝓔, Subquotient₃.Spotted (κ := T.kernel) c x up v v' s j e) → ∀ᶠ m in atTop, ∀ᶠ i in atTop, ∀ ⦃r : R.pairing.Rule⦄ ⦃M⦄ ⦃e e' η : ℝ≥0⦄, r.RuleLiesOnSites (.range GaussianFoundations.TestsBoundedBy.odd) →
      Subquotient₃.ContainsRowsAtPoints (T.flowed p) r x i (W · i) M e → s.Finds ((T.flowed p).scene (S.L i).host) r (W true i (top i)) (W true i (top i + (s.a / t) • H.1)) e' →
        Tilted u.z k y L 𝒦 u.W m (M.onCorner (π := R.along.toLined) (up i) (v i) (v' i)).mod η a (ε + A * (e + e' + η))

variable {u L k y 𝒦} in
theorem Tilted.mono {S : Type} [Ring S] [Algebra ℚ S] [RamanujanBound.BigLength S] {M : Line.SecMod S _ _} {m η a ε ε'} (t : Tilted u.z k y L 𝒦 u.W m M η a ε) (l : ε ≤ ε') :
    Tilted u.z k y L 𝒦 u.W m M η a ε' := by
  intro V J _ Q p q r Z f g iso near; exact (t V J Q p q r f g iso near).trans (add_le_add le_rfl l)

end

set_option maxHeartbeats 3200000 in
variable (X₀ turn w) in
theorem exists_tilts (z : Line.Sizes d₀ d (Fintype.card ι)) {W} (far : W ≤ 2 * z.N) (n : ℕ) : ∃ u : Counts ι d d₀, u.z = z ∧ u.W = W ∧ ∀ N, ∀ᶠ K in atTop, ∃ N' ≥ 1, ∃ c ≥ (0 : ℝ),
    ∀ {F Ψ : Type} [OpField F] [OpField Ψ] [Consts F Ψ] [Grand.Variety.Serves F Ψ] {Λ : Degrees F Ψ} {R : Seeded C.o ι C.𝓖 X X₀ turn fun p => (C.pr (w.σ p)).det}
      {δ : R.along.link.Lowering R.pairing Λ} {const H Z V D b} {g : Bool → _} (h : IsApt R.toFooted (Subtype.val H) Z V D N' b g) (deg : Z ∈ Deg H) {L k y a B}
      {𝓔 : Finset (Deg (polarisationWithoutLines R H))} {γ : ℝ},
      letI mid := middle R.along.toProduct; letI 𝒦 : Set (Deg H) := {g | g.1 ∈ D}
      IsConvex ((2 : ℝ) • H.1 - H.1 ∘ mid) → H.1 ∘ mid ≤ (2 : ℝ) • H.1 → D.Subsingleton → 0 ≤ γ → Z - γ • ∑ i, |R.along.υ i| ∈ R.map.base.cone → 0 ≤ B →
      (∀ ⦃cell⦄ (T : R.Thin cell), T.C.EventuallyExchanges X.first 4⁻¹ → T.C.EventuallyExchanges majorant 1 → ∀ O > d₀,
        Subquotient₃.HasScripts R.along.toLined δ T.C R.map.base const n ((convex P₀).polar (polarisationWithoutLines R H)) ((O : ℝ) • (polarisationWithoutLines R H).1) H.1) →
      (∀ j s, IsWorthy δ const n u h L k y 𝒦 a B 𝓔 (cornerDeg R Z γ N j s)) → ∀ size, ∀ ε > 0, ∃ η₁ > 0, ∀ e > 0, ∃ η > 0,
        ∀ ⦃W⦄ ⦃E : Sequence X _ _ _ _ W⦄ ⦃B b δ m ω⦄, δ ∈ Set.Ioc 0 1 → ∀ (S : h.TestCoverData E k B b δ m η size ω), b / B ∈ Set.Ioc 0 1 → ∀ n' : ℕ → ℕ, (∀ i, 4 ^ n' i = γ * 4 ^ E.n i) →
          (∀ i, ∀ x ∈ 𝓔, x.1 ∘ R.along.fst ∈ R.map.base.cone ∧ (4 ^ E.n i : ℝ) • Z - x.1 ∘ R.along.fst ∈ R.map.base.cone) →
            ∀ᶠ n in atTop, ∀ᶠ i in atTop, S.Tilts deg u N K y L 𝒦 e (e + c * (b / B * size)) η₁ a ε n (n' i) i := by
  classical
  obtain ⟨N₀, o, c₀, ⟨c0, late⟩, ripens⟩ := Subquotient₃.exists_ripens d (n + d₀)
  refine ⟨⟨z, W, N₀, o, c₀, far, c0⟩, rfl, rfl, fun N => (eventually_ge_atTop (N₀ + 3 * (o + N + d + n + 1))).mono fun K wide => ?_⟩
  obtain ⟨N', c, c', one, ripens⟩ := ripens (K + d + 1) (by omega)
  refine ⟨N', one, 2 * c, by positivity, fun {F Ψ _ _ _ _ Λ R δ const H Z V D b g} h deg {L k y a B 𝓔 γ} half twice sub γ0 ends B0 scripts worthy size ε ε0 => ?_⟩
  let 𝒦 : Set (Deg H) := {g | g.1 ∈ D}; let I := Fin (d + 1) × (ι → Bool)
  have : Nonempty P := ‹Nonempty P₀›.map R.along.lines.zero
  have : Fintype 𝒦 := (Set.Subsingleton.finite fun _ a _ b => Subtype.ext (sub a b)).fintype
  obtain ⟨ε₁, p₁, small⟩ := (Hall.Angles.Ordinary.small_mul (1 + 3 * B) ε0).exists_gt
  lift ε₁ to ℝ≥0 using p₁.le
  refine ⟨ε₁, p₁, fun e e0 => ?_⟩
  obtain ⟨η, η0, fine, tiny⟩ := ((Hall.Angles.Ordinary.small_mul (Fintype.card (Option (I × Fin (n + 1) × 𝓔) × Option (Bool ⊕ 𝒦)) * c') (lt_min e0 p₁)).and
    (Hall.Angles.Ordinary.small_mul (2 * c) e0)).exists_gt
  lift η to ℝ≥0 using η0.le
  refine ⟨η, η0, fun W E M₁ b₁ β m ω pβ S deep n' broad extra => ?_⟩
  obtain ⟨θ, ⟨ρ, ρ0, ripens⟩, θ0⟩ := ((ripens Bool (X := X) h.nef h.large β pβ m η η0).and (Ioc_mem_nhdsGT one_pos)).exists
  obtain ⟨cell, near, steady⟩ := S.steady ρ ρ0
  have killers := h.small E S.T fun i => ⟨(S.computes i).plain, (S.computes i).γ⟩
  obtain ⟨O, cO, above, ripens⟩ := ripens S.scales R.flow_over_base.spans (.of_forall killers) (fun i j => ⟨(killers i j).1, (killers i j).2.1, (killers i j).2.2.1⟩) steady one_le_two deep
  obtain ⟨bounded, ripens⟩ := ripens S.L fun i => ⟨S.quotient i, fun _ => S.keeps i _ ((Boxes.isFree ..).full _) (S.finite i _)⟩
  obtain ⟨v, less, only⟩ : ∃ v, IsConvex (H.1 - v) ∧ ∀ u ∈ D, u = v := by
    obtain rfl | ⟨v, m⟩ := D.eq_empty_or_nonempty
    exacts [⟨0, (sub_zero H.1).symm ▸ h.nef, nofun⟩, ⟨v, (h.slow v m).2.2, fun _ k => sub k m⟩]
  obtain ⟨𝓣, valid, ripens⟩ := ripens v less
  obtain ⟨T, trades⟩ := R.exists_thin near (insert (X.first, 4⁻¹) (insert (majorant, 1) 𝓣))
    (by simp only [Finset.forall_mem_insert]; exact ⟨⟨X.isConvex_first, by simp⟩, ⟨Divisors.majorant_mem, one_pos⟩, valid⟩)
  simp only [Finset.forall_mem_insert] at trades
  obtain ⟨μ₀, μ0, ripens⟩ := ripens T.kernel (R.ready.isCell cell) trades.2.2
  let base (j : I) := cornerDeg R Z γ N j.1 j.2; let top (j : I) i := (o : ℝ) • (S.scales.E i).1 + (4 ^ E.n i : ℝ) • base j
  have inside (j : I) i := (cornerDeg_mem R γ0 ends (N := N) (j := j.1) (K := K + d) (by omega) j.2).imp
    (R.map.base.cone.smul_mem (show (0 : ℝ) ≤ 4 ^ E.n i by positivity)) (R.map.base.cone.smul_mem (show (0 : ℝ) ≤ 4 ^ E.n i by positivity))
  have rows τ : ∃ m ω, Tendsto ω (𝓝 0) (𝓝 0) ∧ ∀ b j, (S.scales.limit S.L).Rows R.map.wide τ m ω (Subquotient₃.family _ (S.lattices O b) (top j)) := by
    obtain ⟨m, rows⟩ := bounded τ (o + (K + d : ℕ))
    refine ⟨m, _, (continuous_const_mul _).tendsto' _ _ (mul_zero _), fun b j => rows b _ (.of_forall fun i => ?_)⟩
    have mem := add_mem (R.map.base.cone.smul_mem o.cast_nonneg (S.scales.E i).2) (inside j i).1
    exact ⟨R.map.base.convex mem, (R.mem_cone.1 mem).2, sub_nonneg.1 ((R.mem_cone.1 (inside j i).2).2.trans_eq (by dsimp only [top, base]; module))⟩
  choose x first second degrees using fun p : I × Fin (n + 1) × 𝓔 => (isMiddle R h.large half twice).exists_spot (𝓓 := S.scales.limit S.L) (N := K + d + 1) (o := o) _
    h.nef h.large θ0 (j := p.2.1) (b := N + 1 + p.1.1) (by omega) (by omega) (fun i => (4 ^ E.n i : ℝ) • base p.1 + p.2.2.1.1 ∘ R.along.fst) fun i =>
      have rest : ((K + d + 1 : ℕ) : ℝ) • (4 ^ E.n i : ℝ) • Z - ((4 ^ E.n i : ℝ) • base p.1 + p.2.2.1.1 ∘ R.along.fst) ∈ R.map.base.cone := by
        convert add_mem (inside p.1 i).2 (extra i _ p.2.2.2).2 using 1; unfold base; module
      ⟨add_mem (inside p.1 i).1 (extra i _ p.2.2.2).1, rest, sub_nonneg.1 (R.mem_cone.1 rest).2⟩
  have high (j : I) : d₀ < o - n + (N + 1 + j.1) := by omega
  obtain ⟨ζ, ζ0, finds⟩ := Subquotient₃.exists_findsAll (κ := T.kernel) (𝓓 := S.scales.limit S.L) (Z := S.lattices O true) (F := top) (fun j => scripts T trades.1 trades.2.1 _ (high j))
    h.nef h.large (fun i _ _ _ m => (S.L i).lattice_raise m) (fun j τ => (rows τ).imp fun _ => .imp fun _ => .imp_right (· true j)) (mul_pos μ0 p₁)
  obtain ⟨ν, ν0, ripens⟩ := ripens ζ ζ0
  obtain ⟨t, t0, ripens, finds, degrees⟩ := ((eventually_gt_atTop (0 : ℚ)).and ((tendsto_ratCast_atTop_iff.2 tendsto_id).eventually
    (ripens.and ((finds ν ν0).and (eventually_all.2 degrees))))).exists
  obtain ⟨sites, r, count, odd, rules, ripens⟩ := ripens (T.flowed t0) (fun i => Sum.elim (h.killer E i) fun y : 𝒦 => (h.alike E deg i).deg y) (by
    rintro (j | ⟨g, mem⟩)
    · exact .inl ⟨j, fun _ => rfl⟩
    obtain rfl := only _ mem
    exact .inr ⟨_, h.isSlowKiller mem, fun i => ⟨rfl, S.kills mem cO i⟩⟩)
    x fun p i => (second p).symm ▸ (R.mem_cone.1 (add_mem (inside p.1 i).1 (extra i _ p.2.2.2).1)).2
  obtain ⟨_, _, _, list, a₁, μ, pμ, finds⟩ := finds (T.flowed t0) count
  have up i : R.along.lines.Fits (polarisationWithoutLines R H) (E.h i) :=
    have like := h.alike E deg i; ⟨(L.fits.mid ⟨_, like.right⟩).2, like.mem_iff.1 L.fits.fst, (like.mem_iff.1 <| L.fits.mem ·)⟩
  obtain ⟨ϑ, ϑ0, worthy⟩ := (eventually_mem_nhdsWithin.and (eventually_all.2 fun j : I => worthy j.1 j.2 S ⟨cO, (smul_nonneg (by positivity) h.large.nonneg).trans above⟩
    (fun b τ => (rows τ).imp fun _ => .imp fun _ => .imp_right (· b j)) T t0 x up (fun i => Line.Product.back (up i) (Line.vertex (4 ^ n' i / 2) j.2))
    (fun i => (N + 1 + j.1.1) • (convex P).polar (E.h i) + N • (4 ^ n' i : ℝ) • (up i).ends) (list j) (a₁ j) μ pμ (μ₀ * ε₁) (mul_pos μ0 p₁))).exists
  obtain ⟨s, q, aside, slight, finds⟩ := finds (fun _ => ϑ) fun _ => ϑ0
  filter_upwards [eventually_all.2 fun j => worthy j (s j) (high j) (finds j).1 (finds j).2.1 (finds j).2.2.1 fun row le g mem => ⟨(j, ⟨row, by omega⟩, ⟨g, mem⟩), fun i =>
    ⟨congrFun (second _) i, by
      rw [first, second]
      refine (coe_corner R (up i) (E.eq i) (broad i) ..).trans ?_
      change row • (polarisationWithoutLines R H).1 ∘ R.along.fst + g.1 ∘ R.along.fst + _ + _ = _; unfold base; module⟩, fun v eq => by
      obtain ⟨τ, τ0, offset, τ1⟩ := (finds j).2.1.offset 0
      refine Set.mem_of_eq_of_mem (congrArg (R.along.up · 1) ?_) (degrees (j, ⟨row, by omega⟩, ⟨g, mem⟩) τ ⟨τ0, τ1 rfl⟩)
      change (s j).D 0 + v.1 • (t : ℝ) • (polarisationWithoutLines R H).1 + 0 = _
      rw [offset, eq, Nat.cast_add, Nat.cast_sub (by omega), id]; module⟩] with level worthy
  filter_upwards [eventually_all.2 worthy, ripens, eventually_all.2 (finds · |>.2.2.2)] with i worthy ripens finds
  obtain ⟨μ, least, Q, l, v, spots, ripe, scores, score⟩ := ripens aside slight
  rw [lt_min_iff] at fine
  have error {x} (l : (Fintype.card (Option (I × Fin (n + 1) × 𝓔) × Option (Bool ⊕ 𝒦)) * c' * η : ℝ) < x) :
      ↑(Fintype.card (Option (I × Fin (n + 1) × 𝓔) × Option (Bool ⊕ 𝒦)) * (μ * (c' * η))) ≤ (μ * x : ℝ) := by grw [← l.le]; push_cast; exact le_of_eq (by ring)
  refine ⟨_, Q.mod, l, v, μ, μ0.trans_le least, ripe.mono (error fine.1), fun _ _ a b thick x l => scores a b thick x ((error fine.1).trans l),
    score.trans (mul_le_mul_of_nonneg_left (by linarith) μ.2), fun j le σ => ?_⟩
  refine Tilted.mono (worthy (⟨j, by omega⟩, σ) (η := μ * ε₁) ((aside.mono Set.sdiff_subset).mul ((rules i).1.mono odd)) spots (finds _ _ (rules i).1 (rules i).2)) ?_
  grw [error fine.2, ← small.le]
  have := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 least) (show 0 ≤ ε₁ * (1 + B) by positivity)
  push_cast; linarith only [this]

end FormsAsCovers.Summit.Far.Short
