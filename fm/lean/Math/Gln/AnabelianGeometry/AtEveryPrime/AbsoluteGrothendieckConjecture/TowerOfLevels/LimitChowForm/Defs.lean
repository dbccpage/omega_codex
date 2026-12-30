import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.LimitChowForm.Defs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement

namespace AbsoluteGrothendieck.W77.LimitChowForm
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

def UnscaledVisibleCurvePointsAtEveryPrime (Φ : FamAtEveryPrime A) (t l : ℕ) (Ω : Type) [Field Ω] [Algebra ℂ_[p] Ω] : Set (Φ.J l → Ω) :=
  {y | ∃ y0, (Φ.zt t l).IsVisible₂ y0 ∧ Spec p y0 fun j => algebraMap ℂ_[p] Ω ((p : ℂ_[p]) ^ Φ.e t l j) * y j}

def IsLimitChowForm₂AtEveryPrime (Φ : FamAtEveryPrime A) (l δ : ℕ) (Ch : BigradedPolynomial p ((Φ.M l).d + 1)) (Cht : ℕ → BigradedPolynomial p ((Φ.M l).d + 1)) : Prop :=
  Ch ≠ 0 ∧ HasAlgebraicCoefficients p Ch ∧ (∀ m, Tendsto (fun t => (Cht t).coeff m) NonprincipalUltrafilter (𝓝 (Ch.coeff m))) ∧
    ∀ᶠ t in NonprincipalUltrafilter, ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra ℂ_[p] Ω], SplitsOnHyperplanes p Ω δ (Cht t) ∧
      ∀ y : Φ.J l → Ω, y ≠ 0 → (Supp p (Cht t) y ↔ y ∈ UnscaledVisibleCurvePointsAtEveryPrime Φ t l Ω)

theorem splitsOnHyperplanes_of_isLimitChowForm_atEveryPrime (hI : InAtEveryPrime p) (Φ : FamAtEveryPrime A) (l δ : ℕ) (Ch : BigradedPolynomial p ((Φ.M l).d + 1)) (Cht : ℕ → BigradedPolynomial p ((Φ.M l).d + 1))
    (h : IsLimitChowForm₂AtEveryPrime Φ l δ Ch Cht) : SplitsOnHyperplanes p (Φ.C 0) δ Ch :=
  (hI.lim (hyperfilter ℕ) (Φ.C 0) ((Φ.M l).d + 1) δ Cht Ch (Φ.z 0).G.io_norm
    (h.2.2.2.mono fun _ ht => (ht (Φ.C 0)).1) h.1 h.2.2.1).1

end

end AbsoluteGrothendieck.W77.LimitChowForm
