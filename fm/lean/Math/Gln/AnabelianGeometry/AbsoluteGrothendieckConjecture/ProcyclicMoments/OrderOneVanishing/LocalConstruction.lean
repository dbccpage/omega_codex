import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthDescent.OrderOneVanishingShort
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthDescent.LatticePushforwardStatements

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.S
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def LocalConstruction : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (φ : MulAut F) (Q : Dist p F) (V : Subgroup F) (h : ℕ)
    (π : Fin h → F → ℤ_[p]) (c : ℕ) (L : Module.End ℤ_[p] (Lat p (Fin h))),
    Continuous φ → IsOpen (V : Set F) → Chart p V h π → Keeps (φ ^ p ^ c : MulAut F) V →
    (∀ x ∈ V, (fun i => π i ((φ ^ p ^ c : MulAut F) x)) = One p 2 L (fun i => π i x)) →
    ∀ (n : ℕ) (z' : F), 1 ≤ n → z' ∈ V → Prim p (fun i => π i z') →
      ∃ (W : Subgroup F) (hW : IsOpen (W : Set F)) (h' : ℕ) (J : F → Lat p (Fin h'))
        (hJ : ContinuousOn J W) (P : Lat p (Fin h') →ₗ[ℤ_[p]] Lat p (Fin h))
        (ΦY : Module.End ℤ_[p] (Lat p (Fin h'))),
        W ≤ V ∧ (∀ x ∈ W, ∀ y ∈ W, J (x * y) = J x + J y) ∧
        (∀ x ∈ W, P (J x) = fun i => π i x) ∧
        (∀ y, ∃ (u : ℤ_[p]) (w : Lat p (Fin h)),
          P y = u • (fun i => π i z') + (p : ℤ_[p]) ^ n • w) ∧
        (∀ (u : ℤ_[p]) (w : Lat p (Fin h)), ∃ y,
          P y = u • (fun i => π i z') + (p : ℤ_[p]) ^ n • w) ∧
        Keeps (φ ^ p ^ (n + c) : MulAut F) W ∧
        (∀ x ∈ W, J ((φ ^ p ^ (n + c) : MulAut F) x) = ΦY (J x)) ∧
        (∀ y, P (ΦY y) = (One p 2 L ^ p ^ n) (P y)) ∧
        (∀ y i, ‖ΦY y i - y i‖ ≤ (p : ℝ) ^ (-2 : ℤ)) ∧
        ∀ f, IsInd p f {x | z'⁻¹ * x ∈ NN p n V} →
          (∀ x g, IsInd p g ({y | P y ∈ cell p n (fun i => π i z')} ∩ cell p 1 x) →
            latticePushforward p Q W hW J hJ g = 0) → Q f = 0

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.S
