import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitsOfEmbeddings.PlaceCaseReduction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitsOfEmbeddings.CoordinateLimit


namespace AbsoluteGrothendieck.W82.Ff
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology AbsoluteGrothendieck.TowerFormsPoints.KY

noncomputable section
set_option autoImplicit false
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

variable (p) in
def placeCaseAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) (M M' : ModAtEveryPrime X) (z : PtAtEveryPrime M) (z' : PtAtEveryPrime M')
    (s : StepAtEveryPrime z z') (g : Fin (M'.d + 1) → T.KK) (𝒰 : Ultrafilter ℕ) (io : ℕ → (T.KK →+* z'.G.CC))
    (q : ℕ → z'.G.De → X.F), z.Alg A → z'.Alg A → OmZAtEveryPrime T.toPre0AtEveryPrime z' g → (∃ j, g (s.ι j) ≠ 0) →
    (𝒰 : Filter ℕ) ≤ atTop →
    (∀ᶠ N in (𝒰 : Filter ℕ), IsPtAtEveryPrime T.toPre0AtEveryPrime M'.V z'.G (io N) (q N) ∧
      ∀ k, ∑ j, z'.G.θ j * EptAtEveryPrime (onAtEveryPrime z' (s.pt N)) (q N) j k = 0) →
    ∀ O : Place (Qb p) T.KK, TendsToPlace 𝒰 (fun N => io N) O →
      (∀ a, a ∈ O.1 ↔ ∃ C : ℝ, ∀ᶠ N in (𝒰 : Filter ℕ), ‖io N a‖ ≤ C) →
      (∀ j k, Tendsto (fun N => EptAtEveryPrime (onAtEveryPrime z' (s.pt N)) (q N) (s.ι j) (s.ι k)) 𝒰 (𝓝 (0 : z'.G.CC))) ∧
        ∃ l, ∀ j, O.1.valuation (g (s.ι j)) < O.1.valuation (g l)

theorem zeros_limit_of_placeCase_atEveryPrime (h : InAtEveryPrime p) (hpl : placeCaseAtEveryPrime p) : ThirdPartStatementAtEveryPrime p := by
  intro X A T M M' z z' s g 𝒰 io q hz hz' hg hne hU hev
  obtain ⟨O, hO⟩ := h.lim T.KK z'.G.CC io 𝒰
  by_cases htop : ∀ a : T.KK, a ∈ O
  · left
    exact exists_isPt_tendsto_coordinates_atEveryPrime h T s hz hz' hg hne hU hev fun a => (hO a).1.mp (htop a)
  · right
    push Not at htop
    obtain ⟨a0, ha0⟩ := htop
    let O' : Place (Qb p) T.KK := ⟨O, fun c => (hO _).1.mpr ⟨‖z'.G.io (algebraMap (Qb p) ℂ_[p] c)‖,
      hev.mono fun N hN => by rw [hN.1.1 c]⟩, fun hT => ha0 (by rw [hT]; trivial)⟩
    obtain ⟨h1, h2⟩ := hpl X A T M M' z z' s g 𝒰 io q hz hz' hg hne hU hev O' (fun a => (hO a).2) fun a => (hO a).1
    exact ⟨h1, O', fun a => (hO a).2, h2⟩

end

end AbsoluteGrothendieck.W82.Ff
