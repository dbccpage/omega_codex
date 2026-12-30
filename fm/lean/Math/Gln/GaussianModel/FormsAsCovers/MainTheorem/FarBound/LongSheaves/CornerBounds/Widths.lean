import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.CornerBounds.WideWordApproximation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.StableLattices.TopClass.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GlobalPolarisation.LowAndWideClasses

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

noncomputable section
namespace FormsAsCovers.Summit.Far.End
open GaussianFoundations GaussianFoundations.Laurent _root_.FormsAsCovers.Summit.Far.Line
open Grand.Limit (Divisors)
open Wild.Base (surface Fn ConstantUltraPower)
open Far.Steady (Strip Grounded)

variable {P P' P₀ ι E : Type} [Divisors P] [Divisors P'] [Graph.Meets 1 P₀] [Nonempty P] [Fintype ι] [DecidableEq ι] {d d' N dim e e' m m' k n j : ℕ} [NeZero d] [NeZero d'] [AddCommGroup E]
  [Module ℚ E] [Countable E] {X₀ : Summit.Model P₀ 2} {Y : X₀.Over} [Algebra ℚ (Fn Y)] {b : Far.Scales.Band P'} {τ : Far.Torus E X₀} {X : Summit.Model P d} {X' : Summit.Model P' d'}
  {f : Line.Product ι X X'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} {L : Levels f.lines H H'} {Λ : Degrees (ConstantUltraPower Y) (Fn Y)} (μ : Far.Torus E X)
  {F : Λ.Frame fun v w => sectionsOfDegree X H (centred N (L.fits.mid L.h) w - centred N (L.fits.mid L.h) v)} {σ : Scalars f E F.act} {T : Strip σ.Ω} (cuts : T.Cuts σ.ord b.V b.z)
  {ρ : Ray N (centred N (L.fits.mid L.h)) (L.fits.mid L.h) F}

variable (j e m) in
abbrev widths : Wide.Widths (Fn Y) := (μ.widths σ.Ω σ.χ (A := e • b.z ∘ f.lines.zero) (nsmul_nonneg (fun _ => cuts.nonneg _) _)).times
  (μ.widths σ.Ω σ.χ (A := m • (T.core σ.ord j)⁻ ∘ f.lines.zero) (nsmul_nonneg (fun _ => le_max_right ..) _))

theorem widths_mono {j'} (x : e ≤ e') (y : m ≤ m') (z : j ≤ j') : (widths e m j μ cuts).of ≤ (widths e' m' j' μ cuts).of := fun k => Set.mul_subset_mul
  (Set.image_mono fun _ => .imp_right (·.trans (nsmul_le_nsmul_right (nsmul_le_nsmul_left (fun _ => cuts.nonneg _) x) k)))
  (Set.image_mono fun _ => .imp_right (·.trans (nsmul_le_nsmul_right (nsmul_le_nsmul (fun _ => core_mono z _) (fun _ => le_max_right ..) y) k)))

variable {μ} in
theorem letters_eq {lineTestList : List (Far.Scales.LinePolynomialData d' b)} {W : Global.Walls f lineTestList} {w t a R B D₀ Q} {I J : Type} (top : Far.Steady.Top N n w t a R B W σ T L) (h : Grounded σ ρ μ)
    {Z : Cone.Stage (surface Y ⊤) dim D₀} (follows : Far.Steady.Follows b Z T σ.ord (σ.χ · |>.1) (W.depth n)) (tame) (cuts : T.Cuts σ.ord b.V b.z) (p far)
    {low : Words.Letters (Lift.Sym (X'.self.all.rich H')) I J Z.ρ.cross.degrees Q} (keeps : low.KeepRows F) : letI G := top.letters h follows tame cuts p far keeps
    (L.fits.mid top.g).1 ∈ Set.Icc 0 ((⌈a⌉₊ • b.z + top.exists_le.choose • (T.core σ.ord (W.depth n))⁻) ∘ f.lines.zero) ∧
      G.ring = Wide.ring (F.chart tame) Fin.val (widths ⌈a⌉₊ top.exists_le.choose (W.depth n) μ cuts) ∧ ∀ {Λ' : Degrees (ConstantUltraPower Y) (Fn Y)} {deg : Fin (4 * N + 1) → Deg H} {F' : Λ'.Frame _}
        (ray : Ray N deg (L.fits.mid top.support.h) (X := X) F'), F'.act = F.act → ray.row = ρ.row → G.arrow = ray.arrow p top.value := by
  refine ⟨⟨fun _ => top.pos.2 _, (top.isNarrow h follows tame cuts).le⟩, rfl, fun {_ _ F'} ray act row => ?_⟩
  cases F'; cases ray; dsimp only at act row; subst act row; rfl

variable {μ cuts} (h : Grounded σ ρ μ)
include h

theorem ord_zero (φ p) : σ.ord φ (f.lines.zero p) = μ.ord φ p := (congrFun (h.ord φ) _).trans (congrArg _ (f.fst_pair ..))

theorem of_mem_widths {y} : y ∈ (widths e m j μ cuts).of k → ∃ φ : σ.Ω, (σ.χ φ).1 = y ∧ -σ.ord φ ≤ (k * e) • b.z + (k * m) • (T.core σ.ord j)⁻ := by
  rintro ⟨_, ⟨φ, x, rfl⟩, _, ⟨ψ, y, rfl⟩, rfl⟩
  refine ⟨⟨φ + ψ, add_mem x.1 y.1⟩, congrArg Subtype.val (σ.χ.map_add_eq_mul ..), fun p => ?_⟩
  have old φ : μ.ord φ (f.fst p) = σ.ord φ p := (congrFun (h.ord φ) p).symm
  have := add_le_add (x.2 (f.fst p)) (y.2 (f.fst p))
  simpa only [cuts.fast, Strip.core, map_add, neg_add, mul_smul, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Function.comp_apply, Pi.posPart_apply, Pi.negPart_apply,
    Finset.inf'_apply, ord_zero h, old] using this

variable {st : Stairs T τ Y dim} (onto : ∀ p, ∃ q, ∀ φ : σ.Ω, σ.ord φ q = τ.ord φ p) (sec : σ.HasOrders (S := surface Y ⊤) τ.ord)
include onto sec

theorem widths_subset : (widths e m (st.j n) μ cuts).of k ⊆ (surface Y ⊤).sec ((k * e) • (-τ.ord T.ξ)⁺ + (k * m) • (st.foot.R (st.j n))⁺) := fun _ i => by
  obtain ⟨φ, rfl, le⟩ := of_mem_widths h i
  refine (surface Y ⊤).mono (fun p => ?_) (sec φ).2
  obtain ⟨q, eq⟩ := onto p
  specialize le q
  simp only [cuts.fast, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.posPart_apply, eq] at le ⊢
  refine le.trans (add_le_add le_rfl (nsmul_le_nsmul_right (max_le_max (neg_le.1 ?_) le_rfl) _))
  simp only [Strip.core, Finset.inf'_apply, eq]; exact Finset.le_inf' _ _ fun i _ => neg_le.1 (st.foot.le_R i p)

theorem isFast (same : ∀ φ, (σ.χ φ).1 = τ.fn Y φ) : st.IsFast n e (widths e m (st.j n) μ cuts) := ⟨fun _ => ⟨_, widths_subset h onto sec⟩, fun k a l =>
  ⟨_, ⟨a • T.ξ.1, ⟨nsmul_mem T.ξ.2 a, by
    rw [map_nsmul, ← smul_neg, smul_smul]
    exact (nsmul_le_nsmul_right (fun p => by simp [cuts.fast, ord_zero h, neg_le_negPart]) a).trans (nsmul_le_nsmul_left (a := b.z ∘ f.lines.zero) (fun _ => cuts.nonneg _) l)⟩, rfl⟩,
    1, Wide.Widths.one .., by simp only [AddChar.map_nsmul_eq_pow, SubmonoidClass.coe_pow, same, mul_one]⟩⟩

theorem widens (tame : (st.foot.cross Y (st.allows n).le).degrees.IsTame F.ring) (mem : b.z ∈ Deg H' ∧ (T.core σ.ord j)⁻ ∈ Deg H') (deep : j ≤ st.j n) {C : Deg H}
    (le : C.1 ∈ Set.Icc 0 ((e • b.z + m • (T.core σ.ord j)⁻) ∘ f.lines.zero)) : Wide.Widens (F := F.chart tame) C (widths e m j μ cuts) { ρ with } :=
  μ.widens (F := F.chart tame) (A := e • L.fits.mid ⟨_, mem.1⟩) (B := m • L.fits.mid ⟨_, mem.2⟩) σ.χ { ρ with } h.row (L.fits.ample (Y := X.self) L.ample) h.big h.linear
    (.nsmul _ (by convert Far.Steady.isPolytope_poles μ fun _ : Unit => T.ξ; ext p; change b.z (f.lines.zero p) = _; simp [cuts.fast, ord_zero h]))
    (.nsmul _ (by convert Far.Steady.isPolytope_poles μ (T.cut j); ext p; change (T.core σ.ord _)⁻ (f.lines.zero p) = _; simp [Strip.core, ord_zero h])) _ _ le fun k =>
    ⟨k * e + k * m, 1, .one_left, fun y i => Set.mem_of_eq_of_mem (one_mul y) <| (surface Y ⊤).mono ((add_le_add (nsmul_le_nsmul_right (st.allows n).bounds.2 _) (nsmul_le_nsmul_right (st.allows n).bounds.1 _)).trans
      (add_nsmul ..).ge) (widths_subset (cuts := cuts) h onto sec (widths_mono μ cuts le_rfl le_rfl deep k i))⟩

omit h onto sec in
theorem sum_weights (z : Fin 3 × Bool → ℝ) : letI w := Lift.Worlds.weight Lift.Worlds.projections (some ∘ Lift.first); ∑ k, (w k 0 - w k 1 : ℝ) * z k = z (0, true) - z (1, true) := by
  simp [Lift.Worlds.weight, Lift.Worlds.projections, Lift.first, Fintype.sum_prod_type, Fin.sum_univ_three, sub_eq_add_neg]

end FormsAsCovers.Summit.Far.End
