import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseData.Defs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.GaussPointClasses

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Lv
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂ AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

def visiblePointsOnCurveAtEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) : Prop :=
  ∃ (δ : ℕ) (Y : Fin δ → Fin (M.d + 1) → z.G.CC), 0 < δ ∧ δ < M.R ∧ IsGenericHyperplaneSection p z.G.θ Y ∧
      (∀ y, z.IsVisible₂ y ↔ y ≠ 0 ∧ ∃ (i : Fin δ) (la : z.G.CC), y = la • Y i) ∧
      ∀ y, z.IsVisible₂ y → ∀ XX, z.Reps XX → ∃ (g : Fin (M.d + 1) → Rat p y) (v : Rat p y),
        ∀ (φ : Rat p y →ₐ[ℂ_[p]] z.G.CC) (y' : Fin (M.d + 1) → z.G.CC), z.IsVisible₂ y' →
        (∀ (j k : Fin (M.d + 1)) (r : Rat p y), (r : z.G.CC) = y j / y k → φ r = y' j / y' k) →
        ∀ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC)
          (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (D : Fin (M.d + 1) → z.G.CC → z.G.CC), isLogDerivations (z.G.ext hL) D →
          (∀ r, φ r ∈ L) → ∀ j k,
            z.G.frm (z.c j) (fun i => z.etaAt XX y' i k) * z.G.θ k = φ (g j) * D k (φ v)

def isGaussFieldEmbedding₂AtEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    (iK : K →+* ℂ_[p]) (HH : Type) [Field HH] [Algebra (GaussCompletion K M.d) HH]
    (D' : Fin (M.d + 1) → Derivation ℤ HH HH) (j : HH →+* z.G.CC) : Prop :=
  (∀ c, j (extensionConstHom K M.d HH c) = z.G.io (iK c)) ∧ (∀ l, j (extensionVar K M.d HH l) = z.G.θ l) ∧
  (∃ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC), GaussFieldAbelConverse.GenOver z.G.FF L x0 F ∧ ∀ a, j a ∈ L) ∧
  ∀ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F)
    (D : Fin (M.d + 1) → z.G.CC → z.G.CC), isLogDerivations (z.G.ext hL) D →
    ∀ k a, j a ∈ L → j (D' k a) * z.G.θ k = D k (j a)

def abelConverseData₂AtEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (XX : Finset z.G.CC) : Prop :=
  ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K) (_ : CompleteSpace K) (_ : CharZero K)
    (iK : K →+* ℂ_[p]), isDiscretelyValuedNorm K ∧ (∀ a, ‖iK a‖ = ‖a‖) ∧
  ∃ (HH : Type) (_ : Field HH) (_ : Algebra (GaussCompletion K M.d) HH)
    (_ : FiniteDimensional (GaussCompletion K M.d) HH) (_ : IsGalois (GaussCompletion K M.d) HH)
    (D' : Fin (M.d + 1) → Derivation ℤ HH HH) (j : HH →+* z.G.CC)
    (E : XX → Fin (M.d + 1) → Fin (M.d + 1) → HH) (yv : XX → Fin (M.d + 1) → HH) (ρ : XX → HH)
    (N : ℕ) (x : Fin N → Fin (M.d + 1) → K),
    isGaussFieldEmbedding₂AtEveryPrime z K iK HH D' j ∧ (∀ i a k, j (E i a k) = z.E i a k) ∧
    rawFormCoeffData K M.d HH D' (fun i : XX => ((z.m i : ℕ) : K)) E yv ρ x

end

end AbsoluteGrothendieck.PointsSpecialisationsForms.Lv
