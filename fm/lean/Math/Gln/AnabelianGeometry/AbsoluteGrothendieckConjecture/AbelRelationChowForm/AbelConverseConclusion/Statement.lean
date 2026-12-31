import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseData.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseConclusion.ProportionalVectorSums

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Lr
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂ AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues AbsoluteGrothendieck.PointsSpecialisationsForms.Lv Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def lr_mv {CC : Type} [Field CC] {n : ℕ} (f : ℂ_[p] →+* CC) (B : Matrix (Fin n) (Fin n) ℂ_[p])
    (U : Fin n → CC) : Fin n → CC :=
  fun l => ∑ m, f (B l m) * U m

def lr_Pack {X : Ctx p} {M : Mod X} (z : Pt M) (XX : Finset z.G.CC) : Prop :=
  ∃ (δ : ℕ) (U : Fin δ → Fin (M.d + 1) → z.G.CC) (MU : Fin δ → z.G.CC)
    (A B : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]) (w : z.G.CC → Fin (M.d + 1) → z.G.CC),
    A * B = 1 ∧ B * A = 1 ∧ (∀ a, U a 0 = 1) ∧ Function.Injective U ∧ (∀ a, MU a ≠ 0) ∧
    (∀ a, ∑ l, z.G.θ l * lr_mv z.G.io B (U a) l = 0) ∧
    (∀ x ∈ XX, z.E x = 0 ∨ (w x ≠ 0 ∧ ∃ ρ : z.G.CC, ρ ≠ 0 ∧ ∀ j k, z.E x j k = ρ * w x j * w x k)) ∧
    (∀ a j k, lr_S XX (fun x => (z.m x : z.G.CC)) z.E w (lr_mv z.G.io B (U a)) j k =
      MU a * lr_mv z.G.io B (U a) j * lr_mv z.G.io B (U a) k) ∧
    (∀ v, v ≠ 0 → (∀ a (c : z.G.CC), v ≠ c • lr_mv z.G.io B (U a)) →
      lr_S XX (fun x => (z.m x : z.G.CC)) z.E w v = 0) ∧
    (∀ mm, MvPolynomial.coeff mm (∏ a, ∑ j, MvPolynomial.C (U a j) * MvPolynomial.X j) ∈
      IntermediateField.adjoin ℂ_[p] (Set.range z.G.θ)) ∧
    (∀ a, Algebra.trdeg ℂ_[p] (Rat p (U a)) ≤ 1) ∧
    ∀ a, ∃ H G V W : MvPolynomial (Fin (M.d + 1)) ℂ_[p], ∀ a',
      (∀ P : MvPolynomial (Fin (M.d + 1)) ℂ_[p],
        MvPolynomial.aeval (U a) P = 0 ↔ MvPolynomial.aeval (U a') P = 0) →
      ∀ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F)
        (D : Fin (M.d + 1) → z.G.CC → z.G.CC), isLogDerivations (z.G.ext hL) D →
        MvPolynomial.aeval (U a') V / MvPolynomial.aeval (U a') W ∈ L →
        ∀ i, MU a' * U a' i = MvPolynomial.aeval (U a') H / MvPolynomial.aeval (U a') G *
          ∑ l, z.G.io (A i l) * (z.G.θ l)⁻¹ *
            D l (MvPolynomial.aeval (U a') V / MvPolynomial.aeval (U a') W)

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.Lr
