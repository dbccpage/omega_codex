import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.LayeredBoxes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.LegPencils

noncomputable section

namespace FormsAsCovers.Summit.Far.Wild.Base

open GaussianFoundations.Laurent Grand Grand.Limit Filter FormsAsCovers.Graph NumberField
open GaussianFoundations (Lin World)
open FormsAsCovers.Tests.Hecke (Good)

variable {L : Lin} [World L] [Arith L] {n M : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} {𝓗 : Grand.Setting L (base n)} {S : Total.Surface L n}
  [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] (T : Total 𝓖 𝓗 S) (full : T.IsFull) [NeZero M] [Subsingleton (InfinitePlace (Fld n))] {G : Good n M}

variable {T full} in
theorem legs_mild {A : (chained T full).counted.Atlas} (Y slow mem) : (legs A G Y slow mem).A ∈ mild (chain T full) :=
  have k := isChains T full
  have plus {φ} (l : ∀ p, IsFinite (chain T full p) → 0 ≤ (chain T full p).val φ) (m) : (-orders (chain T full) φ) ⊔ 0 ∈ mild (chain T full) :=
    sup_mild ⟨(convex_val k φ).2, fun p f => neg_nonpos.2 (l p f), hasPole_legs G _ m⟩ (zero_mem _)
  add_mem (plus (fun _ f => (legs_nonneg k G f).1) (.inr (.inr rfl))) (plus (fun _ f => (legs_nonneg k G f).2) (.inr (.inl rfl)))

theorem exists_chart {ι : Type} [Finite ι] {E} {s : ι → Option ℝ} {W : ∀ i, Witness G E (s i)} (h : ∀ i, (W i).IsLayered) : letI deg φ := -orders (chain T full) φ
    ∃ D ∈ mild (chain T full), ∀ i, (∀ φ ∈ insert (W i).u (insert (W i).z (Set.range (W i).w)), deg φ ≤ D) ∧
      ∀ {A : (chained T full).counted.Atlas} (sub : E ≤ exponents A) (Y slow mem) {D'} (c l), D ≤ D' →
        letI x (φ : regular E) := ((monomials A Y).x ⟨φ, sub φ.2.1⟩).1; ((legs_over A G Y slow mem).wider (D := D') c l).Cuts (x (W i).u) (x (W i).z) (x <| (W i).w ·) := by
  choose D m le cuts using fun i => h i (isChains T full)
  refine (exists_mild (Set.finite_range D) (Set.range_subset_iff.2 m)).imp fun _ => .imp_right fun top i => ?_
  refine ⟨fun φ k => (le i φ k).trans (top _ ⟨i, rfl⟩), fun {A} sub Y slow mem _ c l k => ?_⟩
  have is (φ : regular E) := (monomials A Y).is ⟨φ, sub φ.2.1⟩
  exact cuts i ((legs_over A G Y slow mem).over_wider c l) rfl rfl (le_sup_of_le_right ((top _ ⟨i, rfl⟩).trans k)) (is _) (is _) fun _ => is _

end FormsAsCovers.Summit.Far.Wild.Base
