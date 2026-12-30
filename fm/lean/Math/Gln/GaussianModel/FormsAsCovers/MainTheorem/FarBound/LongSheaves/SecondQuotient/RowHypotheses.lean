import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SecondQuotient.ProductSlopes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SecondQuotient.CommonSections
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.BundleVolumes

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Second
open Filter GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit Main Diagonal
open Grand.Variety hiding Term
open Boxes (isConvex_add₂ isConvex_smul Faithful)

variable {G : Given} {C : Choices G} {P P₀ α ι J : Type} [Divisors P] [Divisors P₀] [Fintype α] [Fintype ι] {d d₀ : ℕ} {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀}
  {turn : (α → FormsAsCovers.Cover.Model.Special G.n) → P → P} {c : P → Chain (Graph.base G.n)} {atlas : C.chained.counted.Atlas} {small : C.target.square.full.source.Small}
  {R : Seeded C.o ι C.𝓖 X X₀ turn c} {t : ℚ} {H : P → ℝ}

theorem lines_mem {τ : ℝ} (pos : 0 ≤ τ) : R.along.up 0 τ ∈ R.map.base.cone := by
  rw [show R.along.up 0 τ = τ • ∑ i, |R.along.υ i| by ext; simp [Lined.up]]
  refine R.map.base.cone.smul_mem pos (sum_mem fun i _ => ?_)
  obtain ⟨⟨u, a, x⟩, v, b, y⟩ := And.intro ((R.lines i).1 1) ((R.lines i).1 (-1))
  have eq p : R.pull (u ⊔ v) p = |R.along.υ i p| :=
    Eq.trans (b := max (R.pull u p) (R.pull v p)) (by obtain ⟨_, h⟩ | h := R.map.isPull.apply p <;> simp [h]) (by simp [x, y, abs])
  exact ⟨u ⊔ v, ⟨Divisors.sup_mem a b, fun q => let ⟨p, e⟩ := R.onto q; (abs_nonneg _).trans_eq ((eq p).symm.trans (e _))⟩, funext eq⟩

variable [DecidableEq ι] [Nonempty P₀] [NeZero d] [NeZero d₀] (S : R.Stands atlas small)

theorem exists_below : ∃ c ∈ (Wild.Base.surface S.upon.base ⊤).cone, R.B₀.Z ∘ R.along.fst ≤ (S.link ⊤).pull c := by
  obtain ⟨_, ⟨u, cv, rfl⟩, le⟩ := S.cube
  obtain ⟨n, top⟩ := (Pairing.eventually_le_majorant cv.1).exists
  refine ⟨(n : ℝ) • majorant, Pairing.convex_majorant n, fun p => ?_⟩
  have key : R.B₀.Z (R.along.fst _) ≤ n * R.size _ := (le.trans ((R.map.isPull.monotone top).trans_eq (R.map.pull_linear _ u _).2)) (R.along.pair (R.along.fst p) 0)
  rw [map_smul]; simpa [S.size, R.along.fst_pair, R.along.υ_pair] using! key

set_option maxHeartbeats 800000 in
theorem frequently_rows [Fintype J] {V} (T : R.Thin V) (p : 0 < t) {A : J → P₀ → ℝ} {τ : J → ℝ} {M τ₀} (cv : IsConvex H ∧ IsConvex M) (large : IsLarge H ∧ IsLarge M)
    (room : 0 ≤ τ₀ ∧ HasRoom (R.along.up M τ₀) H) (each : ∀ j, IsConvex (A j) ∧ 0 ≤ A j ∧ 0 ≤ τ j) : letI 𝒮 := Wild.Base.surface S.upon.base ⊤; letI π := S.link ⊤
    ∃ᶠ s : ℝ in atTop, ∀ D₀ : 𝒮.Offset, ∃ D₁ : 𝒮.Excess, (∀ D ∈ 𝒮.cone, D₀.square D ≤ D₁.square D) ∧
      ∀ (j) {N : Native X} {Γ ρ a b u} (K : N.Limit) [Faithful K] (L : (native (T.flowed p) K.host).Limit) [Faithful L], Boxes.IsFree N Γ ρ → IsConvex a → IsLarge a → HasRoom b H →
        IsFinite (A := K.host) (T.flowed p) (K.hull (Γ a) b) → D₀.Fits (X.vol <| a + b + R.along.up 0 (τ₀ + τ j) + π.pull ·) u →
          ∃ B : Boxes.Rows 𝒮 d D₁ (Boxes.space ⟨L.R⟩ (L.w.comp π.j)),
            B.row = (L.hull (cover (T.flowed p) K.host ((t : ℝ) • R.along.up M τ₀) (K.hull (Γ a) b)) <| R.along.up (A j + s • M) (τ j) + π.pull ·) ∧
              B.u = (Rk (R.pairing.gen (((t : ℝ) • (M + A j + s • M)) ∘ R.along.fst)) ⊥).toReal * (ρ * u) := by
  refine ((frequently_isOld T p (A := (M + A ·)) (τ := (τ₀ + τ ·)) cv.1 cv.2 large.2 fun j => have z := add_nonneg room.1 (each j).2.2
    ⟨isConvex_add₂ cv.2 (each j).1, add_nonneg large.2.nonneg (each j).2.1, z, lines_mem z⟩).and_eventually (eventually_ge_atTop 0)).mono fun s ⟨old, s0⟩ D₀ => ?_
  obtain ⟨c, mem, le⟩ := exists_below S
  exact exists_rows (S.link ⊤) (f := T.flowed p) (D := fun _ => R.along.up M τ₀) (g := fun j => R.along.up (A j + s • M) (τ j)) (B' := whole R.map) (mod_cast p) cv.1 large.1
    (shares_whole R.flow_over_base R.seed _) (mem_whole R.map) (fun _ m => S.comes m)
    ⟨R.along.link.convex (convex_cube R.B₀.toFibration), mem, fun _ => cube_nonneg R.B₀.toFibration _, le⟩ (fun j => by rw [R.along.up_add, ← add_assoc]; exact old j)
    (fun _ => room.2) (fun j => R.along.up_convex (isConvex_add₂ (each j).1 (isConvex_smul cv.2 s)) (each j).2.2) D₀

end FormsAsCovers.Summit.Far.Second
