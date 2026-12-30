import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Kernels.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.PolynomialTests
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.LabelLimit
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GroupContinuity.TotalSpace
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.RegularLatticeScales

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Short
open Filter Topology Main Fibres Summit.Boundary Layers Joint
open Real (exp exp_pos)
open Grand (frank)
open Grand.Limit (Divisors IsConvex majorant)

variable {G : Given} {C : Choices G} {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {α : Type} [Fintype α] {turn : (α → Cover.Model.Special G.n) → P → P}

theorem takes_place (g : Cover.Model.Special G.n) (s) (p : C.T.P) : Exact.Takes (C.T.moved C.k) (Grand.resGL G.n g.toGL) (Exact.place C.k (-s) p) (Exact.place C.k (-s) (g • p)) := by
  first
  | simpa [Total.translate] using (C.T.isMoved (k := C.k) s g).takes (p, 0)
  | simpa [Total.translate] using (C.T.isMoved (k := C.k) (-s) g).takes (p, 0)

abbrev small (turn : (α → Cover.Model.Special G.n) → P → P) : Filter (P → P) := map turn (𝓝 1) ⊔ pure id

theorem Rig.settles {w : FactorWithLines C.pr C.total X} {s} (ρ : Rig w s) (sound : IsSound w) {P₀ ι : Type} [Divisors P₀] [Fintype ι] {d₀} {X₀ : Summit.Model P₀ d₀}
    {R : Seeded C.o ι C.𝓖 X X₀ turn fun p => (C.pr (w.σ p)).det} (serves : R.Serves w) (base : R.Comes ρ.b.Z) (c) : ∀ x ∈ ρ.lineTestList c, x.HasPolynomialApproximation (small turn) := by
  intro x m
  obtain m | m := List.mem_append.1 m <;> obtain ⟨y, k, rfl⟩ := List.mem_pmap.1 m
  · obtain ⟨υ, mem, rfl⟩ := List.mem_map.1 k
    obtain ⟨i, rfl⟩ := (serves.lines υ).1 (List.mem_append_right _ mem)
    exact Scales.settles_spare _ _ _ (eventually_sup.2 ⟨eventually_map.2 (.of_forall ((R.lines i).1 _).fixed), rfl⟩)
  have m : y.1 ∈ w.l := c.eq ▸ List.mem_map_of_mem k
  have h := ρ.serves _ m y.2
  obtain ⟨⟨e₁, e₂, e₃⟩, i, moves⟩ := And.intro (ρ.same y.2) (serves.factor _ m).2
  refine h.settles (by rw [e₁, e₂, e₃]; exact (C.classes.far.cauchy _).lower sound.costs) (by rw [e₁, e₂, e₃]; exact (C.classes.calm _).lower sound.costs) fun U u =>
    eventually_sup.2 ⟨?_, fun _ => id, rfl, 1, mem_of_mem_nhds u, one_mem _, fun _ => ⟨⟨(one_smul ..).symm, rfl⟩, rfl⟩⟩
  have lim : Tendsto (fun g : α → Cover.Model.Special G.n => Grand.resGL G.n (g i)⁻¹.toGL) (𝓝 1) (𝓝 1) :=
    Total.tendsto_resGL.comp ((continuous_apply i).inv.tendsto' _ _ (by simp))
  exact (lim.eventually_mem u).mono fun g k => ⟨R.pulls g, base.fixed g, _, k, Grand.restrictScalarsGL_mem _ _, fun p =>
    ⟨by simp only [place, moves]; exact takes_place _ s _, congrArg (exp s * ·.2) (moves g p)⟩⟩

open Diagonal in
theorem exists_steady (R : True.Footed C.𝓖 X turn) {b : Scales.Band P} {k : List (Scales.LinePolynomialData d b)} (base : R.Comes b.Z) (settles : ∀ x ∈ k, x.HasPolynomialApproximation (small turn)) :
    ∃ M ≥ (1 : ℝ), ∀ᶠ G : (convex P).Convex in polars P, ∀ a₀ > 0, ∃ a ∈ Set.Ioc 0 a₀, ∃ π : ℕ → Tests.Poly P, ∃ B ≥ 1, ∀ {I J : Type} {l : Filter I} {H} {h : I → (convex P).Convex} {N : I → ℝ}
      {E : I → R.map.base.cone} (eq : ∀ i, (h i).1 = H + E i) (deep : Tendsto E l R.map.base.deep) (up : ∀ i, 0 ≤ (E i).1) (g : ∀ i, J → Deg (h i)), IsConvex H → 0 ≤ H → Tendsto N l atTop →
      (∀ i, IsLarge (h i).1 ∧ G.1 ∈ Deg (h i) ∧ B ≤ N i ∧ IsConvex ((h i).1 - (2 : ℝ) • b.U) ∧ IsConvex ((h i).1 - N i • b.Z)) →
      ∃ (T : ∀ i, PartialClassEmbedding.Test (X.self.all.axes (h i))) (plain : ∀ i, (T i).IsPlain ∧ (T i).γ = (convex P).polar (h i)),
        (∀ i, Scales.Computes (T i) ((N i ^ k.length / M) • π ⌈N i⌉₊) ∧ Scales.Approximates k π M a B id (h i)) ∧
        ∀ {I' : Type} {l'} (φ : I' → I) (late : Tendsto φ l' l), ∀ ε > 0, ∃ U ∈ 𝓝 1,
          (Diagonal.Scales.mk (E <| φ ·) (h <| φ ·) (eq <| φ ·) (deep.comp late) (up <| φ ·) (T <| φ ·) (plain <| φ ·) (g <| φ ·)).IsSteady (R.cell U) ε 2 (a / M) := by
  obtain ⟨M, one, tests⟩ := Scales.exists_tests_hasDeepNorm k (𝓖 := small turn) le_sup_right
    (eventually_sup.2 ⟨eventually_map.2 (.of_forall fun g => ⟨R.pulls g, base.fixed g⟩), fun _ => id, rfl⟩) settles
  choose π B B1 S mem all using fun n : ℕ => tests _ n.one_div_pos_of_nat
  refine ⟨M, one, (eventually_countable_forall.2 fun n => all n (S n ∩ turn '' R.labels .univ) Set.inter_subset_left
    (((R.countable_labels _).image _).mono Set.inter_subset_right)).mono fun G all a pos => ?_⟩
  obtain ⟨n, lt⟩ := exists_nat_one_div_lt (K := ℝ) pos
  refine ⟨_, ⟨n.one_div_pos_of_nat, lt.le⟩, π n, B n, B1 n, fun {I J l H h N E} eq deep up g cv H0 lim each => ?_⟩
  obtain ⟨T, good, calm⟩ := all n X lim each
  refine ⟨T, fun i => ⟨(good i).1.plain, (good i).1.γ⟩, good, fun φ late ε e => ?_⟩
  obtain ⟨W, near, above, envelope⟩ := R.exists_envelope cv H0 e
  obtain ⟨U, u, inside⟩ := R.exists_cell (((R.eventually_ball cv H0 e).and envelope).and (show ∀ᶠ g in 𝓝 1, turn g ∈ S n from (mem n).1))
  choose! label m same using fun γ (m : γ ∈ R.cell U) => (R.cell_eq U).le m
  refine ⟨U, u, (turn <| label ·), W, near, above, fun γ k =>
    ⟨by simpa only [same γ k] using R.moves (m γ k), fun i => (R.mem_cone.1 (E (φ i)).2).1.fixed _, (inside _ (m γ k)).1⟩, fun γ => ?_⟩
  obtain ⟨D, differs, norm⟩ := calm φ (fun i => turn (label (γ i))) (fun _ => R.pulls _) late fun i =>
    ⟨(inside _ (m _ (γ i).2)).2, _, fun j => ⟨(m _ (γ i).2 j).1, trivial⟩, rfl⟩
  have dom (i) : (h (φ i)).1 ∈ Deg (Scales.mean (h (φ i)) (R.pulls (label (γ i)))) := by
    have x : IsConvex _ := (h (φ i)).2; have y := R.pulls (label (γ i)) x
    exact ⟨2, ((x.add x).add y).congr fun _ => by dsimp [Scales.mean]; ring, y.congr fun _ => by dsimp [Scales.mean]; ring⟩
  exact ⟨_, D, fun i j => (Model.Hom.refl X).isPull.deg (dom i) (g (φ i) j), differs, fun _ _ => rfl, norm _⟩

end FormsAsCovers.Summit.Far.Short
