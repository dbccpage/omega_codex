import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.StableFamilyPieces
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.StableLattices.TopClass.PathExistence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.StableLattices.TopClass.StepClasses

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

noncomputable section
namespace FormsAsCovers.Summit.Far.End
open Filter Topology Main Joint Fibres GaussianFoundations GaussianFoundations.Laurent
open _root_.FormsAsCovers.Summit.Far.Short hiding PointGeometry HasWays HasWaysAtPoints
open Real (exp exp_pos)
open Grand.Limit (Divisors IsConvex)
open Boxes (isConvex_add₂ isConvex_smul isConvex_congr)
open Wild.Base (surface Fn)
open scoped NNReal

variable {G : Given} {C : Choices G} {P P₀ α ι I : Type} [Divisors P] [Divisors P₀] [Nonempty P₀] [Fintype α] [Fintype ι] [DecidableEq ι] {d d₀ k₁ k₂ N' n : ℕ} [NeZero d] [NeZero d₀]
  {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {turn : (α → Cover.Model.Special G.n) → P → P} {w : FactorWithLines C.pr C.total X} {mid : P → P} {s : ℚ} {ρ : Rig w s} {pick : Pick w}
  {φ : Grand.Exponent (Graph.base G.n)} {guides : Finset (Option ℝ)} (x : Far.Steady.FlatGeometry ι X₀ turn mid ρ φ guides) (W : Global.Walls x.R.along.toProduct (ρ.lineTestList pick)) (U : Line.Widths ι d₀ d)
  {H₀ : (convex P₀).Convex} {H : (convex P).Convex} (L : Line.Levels x.R.along.lines H₀ H) (l : Filter I) {N : I → Diagonal.Native X} (M : ∀ i, (N i).Limit) (Y₀ Z₀ : ∀ i, (N i).Sub)
  (K : ∀ i, (M i).host.Sub) (L₀ : I → Line.Levels x.R.along.lines H₀ H) (depth : ℕ) (wall width : I → ℕ) {C₁ C₂ a tilt : ℝ} {G' : ℝ≥0}

variable {U L l M} in
def Delivers [Algebra ℚ (Fn x.S.upon.base)] {cell} {T : x.R.Thin cell} {t : ℚ} {p : 0 < t} {β : Type} [Fintype β] [DecidableEq β] {list : Option β → Subquotient₃.Terms X₀ X}
    {σ : Subquotient₃.Script list x.R.lowering U.N ((t : ℝ) • L.fits.mid L.h) H.1} {st : Stairs x.T (torusOf x.A) x.S.upon.base d} {D₀}
    {y : Long.Supply (ℓ := x.R.along.toLined) st σ (T.flowed p) (x.S.link ⊤) D₀ l M} (rest : y.Rest) (size : ℝ≥0) : Prop :=
  (st.foot = x.foot ∧ ∀ᶠ n in atTop, st.j n = W.depth n) ∧
  (Cone.AreSlow (st.stage D₀) ∧ Tendsto st.Λ atTop atTop ∧ Tendsto st.G atTop atTop) ∧
  (∀ᶠ i in l, ∑ k, Grand.ParametrisedFamilies.gauge _ (y.Y i k) ⊥ ≤ size) ∧
  (Tendsto (fun i => (y.n i, wall i)) l (atTop.curry atTop)) ∧
  (∃ part > (0 : ℝ), ∃ power : ℕ, ∀ᶠ i in l, letI a : ℕ := Cone.steps (y.n i) ^ 6 * (y.w i + 1)
    ((a : ℝ) ∈ Set.Icc (part * wall i) (y.n i ^ power * wall i) ∧ (y.stock i).depth ≤ a) ∧ depth ≤ W.depth (y.n i) ∧ width i ≤ a) ∧
  (∀ᶠ i in l, ∀ ψ : x.S.blank.Ω, -x.S.blank.ord ψ ≤ (4 * U.N * width i) • ρ.b.z + (4 * U.N * width i) • (x.T.core x.S.blank.ord depth)⁻ →
    y.Y i .main ≤ (y.M i).comap ((M i).w ((x.S.link ⊤).j (x.S.blank.χ ψ)))) ∧
  (∀ᶠ i in l, ∀ k ∈ (L₀ i).kill, ∃ (g : Deg H) (ψ : x.S.blank.Ω), (X.self.all.cox H).form g = k ∧ 0 ≤ g.1 ∧ x.S.blank.ord ψ ∘ x.R.along.lines.zero ≤ g.1 ∘ x.R.along.lines.zero ∧
    (x.S.blank.χ ψ).1 ∈ (surface x.S.upon.base ⊤).sec ((y.stock i).g • (st.foot.R (st.j (y.n i)))⁺) ∧ ∀ j, letI z := rest.tower i
      z.hull j (z.gen j z.m) 0 ≤ (z.hull j (z.rel z.m) 0).comap ((M i).w ((x.S.link ⊤).j (x.S.blank.χ ψ)))) ∧
  (∀ᶠ i in l, ∀ b, y.Y i (.rel b) = (M i).hull (Y₀ i) (0 + (σ.a / t) • H.1)) ∧
  (∃ V : ∀ i, (M i).host.Sub, (∀ Z ∈ [(rest.blocks · .main), (rest.blocks · .sub), V], Diagonal.Pairing.IsDeep (𝓢 := ((T.flowed p).scene <| M · |>.host)) l Z) ∧
    ∀ᶠ i in l, rest.blocks i .main = (M i).hull (Y₀ i) 0 ∧ (M i).host.Full (rest.blocks i .sub) ∧ (M i).lim (Z₀ i) ≤ rest.blocks i .sub ∧ y.Z' i ≤ V i ∧ y.Z' i ≤ K i)

def IsSupplied : Prop := ∀ [Algebra ℚ (Fn x.S.upon.base)] ⦃cell⦄ (T : x.R.Thin cell) ⦃t : ℚ⦄ (p : 0 < t) ⦃β : Type⦄ [Fintype β] [DecidableEq β] (list : Option β → Subquotient₃.Terms X₀ X) (deg : ℝ),
  ∃ size, ∀ (σ : Subquotient₃.Script list x.R.lowering U.N ((t : ℝ) • L.fits.mid L.h) H.1) ⦃O⦄, σ.a = deg → σ.Fits (f := x.R.along.toLined) O →
    ∃ (st : Stairs x.T (torusOf x.A) x.S.upon.base d) (D₀ : _) (y : Long.Supply (ℓ := x.R.along.toLined) st σ (T.flowed p) (x.S.link ⊤) D₀ l M) (rest : y.Rest),
      Delivers x W Y₀ Z₀ K L₀ depth wall width rest size

end FormsAsCovers.Summit.Far.End
