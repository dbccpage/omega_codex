import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FineSheaves.Regrading
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.ShallowHalf
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.LevelData

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Whole

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Bridge Far.Halves Tests.Filtration
open Grand.Variety (late)
open Transport (IsAmple)
open scoped Grand.Volume

variable {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup Ω n} {P₀ P : Type} [Divisors P₀] [Divisors P] {d₀ d : ℕ}
  [NeZero d] {X₀ : Summit.Model P₀ d₀} {X : Summit.Model P d} {π : (P₀ → ℝ) →ₗ[ℝ] P → ℝ} (half : Half X₀ X π) (Q : ℕ → P₀ → ℝ) (H : (convex P).Convex)

structure Net where
  Z : Deg H
  mem : Z.1 ∈ half.cone
  nonneg : 0 ≤ Z.1
  polytope (D) : IsPolytope D → 0 ≤ D → half.polytope D ∈ under half Z
  (h ω : ℕ × ℕ → Deg H)
  ray : Level → Deg H
  ample (q : Level) : IsAmple (X.self.all.rich H) (h q.1 + ray q)
  big : X.IsBig H
  own (i) : ∃ D, IsConvex D ∧ (ω i).1 = π D
  le (i) : 0 ≤ (ω i).1 ∧ π (Q i.2) ≤ (ω i).1 ∧ (h i).1 ≤ (ω i).1
  below : ∀ a > (1 : ℝ), ∀ᶠ i in pairs, ∃ m, half.Below (ω i) (a • π (Q m))
  margin : Level → ℕ
  top (i) : Tendsto (margin ⟨i, ·⟩) late atTop

namespace Net

variable {half Q H} (R : Net half Q H)

structure Rows (N : ℕ) where
  β : Type
  [finite : Fintype β]
  base : β → Level → Deg H
  index : Finset.Icc 1 N → β
  pos : 0 < N
  eq (t q) : base (index t) q = (t.1 : ℝ) • R.ray q
  order (a b) : (∀ q, (base b q - base a q).1 ∈ half.cone) ∨ ∀ ⦃D⦄, IsConvex D → ∀ i, ∀ᶠ m in late, X.self.secs (π D + ↑(base b (i, m) - base a (i, m))) = ⊥

attribute [instance] Rows.finite

set_option linter.defProp false in
def exists_regraded_reading (q : Level) := exists_regrade_le (g := R.ω q.1 + R.ray q) (R.ample q) (Rays.vol_pos R.big (R.ample q)) (add_le_add (R.le q.1).2.2 le_rfl)

variable (B : half.AveragingModelData c.M.X Q true) (F : Level → Type) [∀ q, OpField (F q)] [∀ q, Algebra ℚ (F q)] (U : Set (X.self.all.Alg H))
  (Z : Level → Set (RamanujanBound.Axes.Form (X.self.all.deg H)))

abbrev stage (q : Level) : Ranks.Stage d := ⟨⟨X.self.all.rich H, ⟨(F q)ᵐᵒᵖ⟩⟩, Transport.Frame.moves X.self H, _, R.ample q, ⟨U, Z q, ∅⟩⟩

def between (E : P → ℝ) (q : Level) : Set (UltraPower X.F tripleUltrafilter) := {φ ∈ Far.Halves.within X (B.nearlyExactPairing q.1.1).base (R.margin q • R.Z.1 + E) | E ∈ half.cone}

theorem term_top : Tendsto Prod.fst (levels.map Prod.fst : Filter (ℕ × ℕ)) atTop := runs.term.mono_right Nat.hyperfilter_le_atTop

omit [NeZero d] in
theorem box_mem (b : ℝ) (z : 0 ≤ b) : b • π half.B.Z ∈ under half R.Z :=
  let ⟨_, k, l⟩ := R.polytope _ (half.B.isPolytope_cube.sup .zero) le_sup_right
  ⟨half.cone.smul_mem z half.box, ⌈b⌉₊ * k, by
    rw [mul_smul, ← Nat.cast_smul_eq_nsmul ℝ ⌈b⌉₊]
    exact (smul_le_smul_of_nonneg_left (le_trans (half.mono (a := half.B.Z) fun p => le_trans (by simp [Diagonal.Fibration.Z, Diagonal.Fibration.cube]; rfl) (le_max_left ..)) l) z).trans (smul_le_smul_of_nonneg_right (Nat.le_ceil b) (nsmul_nonneg R.nonneg k))⟩

omit [NeZero d] in
theorem bounds {α : Type} [Fintype α] (t : ℝ) {E deg : α → Level → P → ℝ} (le : ∀ a q, deg a q ≤ t • (R.ω q.1).1 + E a q)
    (order : ∀ a, (∀ᶠ q in levels, E a q ∈ half.cone) ∨ ∀ ⦃D⦄, IsConvex D → ∀ i, ∀ᶠ m in late, X.self.secs (π D + E a (i, m)) = ⊥) :
    letI := B.consts; Far.Halves.Bounds (fun i : ℕ × ℕ => B.owned i.1) levels (fun a q => R.between B (E a q) q) deg (max t 0 ^ (2 * frank n - 2)) := by
  choose D cv eq using R.own
  have z := le_max_right t 0
  replace le (a q) : deg a q ≤ π (max t 0 • D q.1) + E a q :=
    (le a q).trans (add_le_add (by rw [map_smul, ← eq]; exact smul_le_smul_of_nonneg_right (le_max_left ..) (R.le q.1).1) le_rfl)
  refine B.bounds term_top z (D := fun i => max t 0 • D i) (fun i => Divisors.smul_mem z (cv i)) (fun s lt => ?_) fun x a => ?_
  · obtain ⟨y, l, u⟩ := exists_between lt
    have p := z.trans_lt l
    rw [map_levels]
    exact (R.below _ ((one_lt_div p).2 u)).mono fun i => .imp fun m k => (Half.Below.of_le (show _ ≤ y • (R.ω i).1 by
      rw [map_smul, ← eq]; exact smul_le_smul_of_nonneg_right l.le (R.le i).1)).trans
      (by simpa only [smul_smul, mul_div_cancel₀ _ p.ne'] using k.smul p)
  obtain mem | empty := order a
  · choose k box using fun i => (R.box_mem |x i| (abs_nonneg _)).2
    filter_upwards [mem, eventually_levels (p := fun q => k q.1 ≤ R.margin q) |>.2 (.of_forall fun i => (R.top i).eventually_ge_atTop (k i))] with q mem large _
    refine ⟨⟨_, mem⟩, le a q, fun φ ⟨p, ⟨lim, base⟩, e⟩ => ⟨⟨p, ⟨lim.mono_right (Summit.Model.systems_mono (add_le_add ?_ le_rfl)), base⟩, e⟩, mem⟩⟩
    exact (smul_le_smul_of_nonneg_right (le_abs_self _) (π.map_zero.ge.trans (half.mono half.B.Z_nonneg))).trans ((box _).trans (nsmul_le_nsmul_left R.nonneg large))
  exact eventually_levels.2 (.of_forall fun i => (empty (Divisors.smul_mem z (cv i)) i).mono fun m zero ne =>
    (ne (bot_unique ((Summit.Model.Over.IsCleared.sections_le_of_le (le a _)).trans zero.le))).elim)

open Classical in
abbrev scene (own : ∀ j, ∃ D, IsConvex D ∧ B.Z.W j = π D) {N : ℕ} (𝓑 : R.Rows N) : letI := B.consts; Middle.Scene c X N true :=
  letI := B.consts
  { β := 𝓑.β
    L := R.stage F U Z
    T := .of levels fun q => .id (F q)ᵐᵒᵖ
    nested _ h := eventually_levels.2 (map_levels ▸ h)
    gauge _ := rfl
    S i := (B.nearlyExactPairing i.1).pairing
    k := UltraPower X.k tripleUltrafilter
    F i := B.owned i.1
    𝓔 := under half R.Z
    slopes := Half.hasSlopes_pairing_of_isFree (fun i : ℕ × ℕ => B.weaves i.1) R.box_mem
    const _ := rfl
    free := B.isFree_owned term_top runs R.polytope own
    ρ _ := sectional X H
    ω q := R.ω q.1
    base := 𝓑.base
    le q := (R.le q.1).2.1
    smul _ _ := rfl
    bounded _ g := Summit.Model.exists_convex_ge (H := H) g
    𝒮 _ _ _ := ∅
    rows _ := trivial
    reach h := (h rfl).elim
    𝒯 a b q := R.between B ↑(𝓑.base b q - 𝓑.base a q) q
    wide _ := Far.Halves.hasRows fun t b => R.bounds B t (fun _ _ => (add_sub_assoc ..).le) fun a => (𝓑.order a b).imp_left .of_forall
    ψ q := (R.exists_regraded_reading q).choose
    regrades q _ _ _ m := ((R.exists_regraded_reading q).choose_spec.2.2 m).imp fun _ => .imp_right (congrArg (Variety.ev.comp X.self.fn))
    window := .image 𝓑.index .univ
    card := Finset.card_image_le.trans (by simp)
    index t := ⟨𝓑.index ⟨max 1 (min t N), by have := 𝓑.pos; grind⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    eq t m q := by
      rw [← Nat.cast_smul_eq_nsmul ℝ]
      refine ((R.exists_regraded_reading q).choose_spec.2.1 t t.cast_nonneg).trans ?_
      simp only [degree, 𝓑.eq, show max 1 (min t N) = t by grind]; push_cast; module
    unit _ := rfl }

end Net

end FormsAsCovers.Summit.Robustness.Whole
