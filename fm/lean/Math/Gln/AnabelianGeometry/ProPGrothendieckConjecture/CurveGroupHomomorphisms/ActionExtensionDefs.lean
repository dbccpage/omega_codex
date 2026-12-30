import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ExtensionCurveStatement

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
def OpenSubgroupActionExtends : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q)) (K : Type) [Field K] [Algebra K k] [Algebra.IsAlgebraic K k]
    (D : Subgroup Q) {n : ℕ} (a' b' : Fin n → (⊤ : Subgroup D)) (T1 : BranchedGaloisCover k D), IsOddProPSurfaceGroup p a b → IsSubPadic p K → IsOpen (D : Set Q) → IsOddProPSurfaceGroup p a' b' → T1.IsFreeOnPlacesWithGenus n →
    (∀ (B : Finset T1.KK) (N : Subgroup Q) (d : Q), IsOpen (N : Set Q) → ∃ c : Finset k, ∀ σ : k ≃ₐ[K] k, (∀ x ∈ c, σ x = x) →
      ∃ (τ : RingAut T1.KK) (κ : MulAut Q) (κ' : MulAut D), T1.LiesOverWithActionFixing σ τ κ' B ∧ (∀ v : D, (κ' v : Q) = κ v) ∧ d * (κ d)⁻¹ ∈ N) →
    ∃ (T0 : BranchedGaloisCover k Q) (e : T1.KK ≃ₐ[k] T0.KK), T0.IsFreeOnPlacesWithGenus g ∧ ∀ (v : D) z, e (T1.af v z) = T0.af v (e z)
def EquivariantOfEquivariantOnOpen : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q)) (D : Subgroup Q) (T T' : BranchedGaloisCover k Q) (σ : k → k) (τ : T.KK ≃+* T'.KK) (κ : MulAut Q),
    IsOddProPSurfaceGroup p a b → Nonempty (k →+* Qb p) → IsOpen (D : Set Q) → T.IsFreeOnPlacesWithGenus g → (∀ c, τ (algebraMap k _ c) = algebraMap k _ (σ c)) →
    (∀ v ∈ D, ∀ z, τ (T.af v z) = T'.af (κ v) (τ z)) → ∀ d z, τ (T.af d z) = T'.af (κ d) (τ z)
end ProPGrothendieck
