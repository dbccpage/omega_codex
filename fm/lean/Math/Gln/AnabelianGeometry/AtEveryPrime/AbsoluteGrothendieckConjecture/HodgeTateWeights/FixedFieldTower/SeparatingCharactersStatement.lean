import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.FixedFieldTower.SeparatingCharactersStatement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.FixedFieldTower.Tower

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.FixedFieldTower
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.L0 Polynomial

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def separatingCharactersAtEveryPrime : Prop := ∀ (hp : 2 ≤ p) (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M]
    [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
    (Ω : Type) [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω] [IsGalois M Ω] (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F)
    (s : G1 →* RingAut Ω) (π : (Ω ≃ₐ[M] Ω) →* F) (D : Finset (Qb p)) (S : Finset (Place (Qb p) M))
    (ε : ℕ → Qb p) (n : ℕ) (b : Fin n → Place (Qb p) M) (x : Fin n → F) (a0 : Qb p)
    (hF : ProP p F) (hA : CurveSurfaceGroup.Act p ρ1 ρ) (hs : CurveSurfaceGroup.Sec p M s) (hc : CurveSurfaceGroup.IsConjugationAction₂ p s π ρ1) (hG : CurveSurfaceGroup.Grp p S π),
    CurveSurfaceGroup.IsBranchLocusOverLine D S → CurveSurfaceGroup.Eps p ε → CurveSurfaceGroup.IsCuspGeneratorFamily p ε S π b x → CurveSurfaceGroup.CuspValuesSumZeroPadicInt p x → a0 ∈ D →
    (∀ V : Place (Qb p) M, LiesOver V (X - C a0) → IsUnif V (linearParameter M a0)) →
    ∀ O0 : Place (Qb p) (kernelFieldTowerAtEveryPrime hp hF hA hs hc hG).KK,
      O0.1.valuation ((kernelFieldTowerAtEveryPrime hp hF hA hs hc hG).x - algebraMap (Qb p) (kernelFieldTowerAtEveryPrime hp hF hA hs hc hG).KK a0) < 1 →
    ∃ l : (actionContextAtEveryPrime hp hF hA).F → ℤ_[p], IsHom p (⊤ : Subgroup (actionContextAtEveryPrime hp hF hA).F) l ∧
      ∀ (O : Place (Qb p) (kernelFieldTowerAtEveryPrime hp hF hA hs hc hG).KK) (ν : (actionContextAtEveryPrime hp hF hA).F),
        O.1.valuation ((kernelFieldTowerAtEveryPrime hp hF hA hs hc hG).x - algebraMap (Qb p) (kernelFieldTowerAtEveryPrime hp hF hA hs hc hG).KK a0) < 1 →
        (kernelFieldTowerAtEveryPrime hp hF hA hs hc hG).Gen ⊤ O ν →
        (l ν ≠ 0 ↔ ∃ v ∈ (⊤ : Subgroup (actionContextAtEveryPrime hp hF hA).F), (kernelFieldTowerAtEveryPrime hp hF hA hs hc hG).MapsPlaceTo₄ v O O0)

end

end AbsoluteGrothendieck.CurveHodgeTateWeights.FixedFieldTower
