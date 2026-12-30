import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.FactorizationTheorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.Determinant.Main
namespace AbsoluteGrothendieck.DeterminantFactorization
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights MvPowerSeries
variable (p : ℕ) [Fact p.Prime]
theorem polynomialFamilyDeterminant_holds : DeterminantStatement p := De.polynomialFamilyDeterminant_of_rules (w64_GR p) (groupRingSubstitutionRules_holds p) (substitutionJointContinuity_holds p) (w64_EV p) (senWeightRules_holds p) (homWeightExistsUnique_holds₂ p)
theorem abelRelationForCocycles_holds : AbelRelationForCocycles p := PeriodAssociativity.abel_of (polynomialFamilyDeterminant_holds p) (factorisationProperty_holds₂ p)
theorem abel_determinant_factorisation_of_three_cusps (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F) (hM : MarkedGaloisHypotheses p H0 F ρ α β x) (hN : NoStableNoncuspidalClass p ρ x)
    (V : Subgroup F) (g' n' : ℕ) (α' β' : Fin g' → V) (y : Fin n' → V) (hV : IsOpen (V : Set F))
    (hS : MarkSys p α' β' y) (hC : AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf x V y) (hn : 3 ≤ n') (d : ℕ) (b : Fin d → (⊤ : Subgroup V))
    (hb : IsFreeProPBasis p ⊤ d b) :
    ∃ (H1 : Subgroup (padicInertiaSubgroup p)) (h1 : H1 ≤ H0) (ρ1 : H1 →* MulAut V)
      (a : padicInertiaSubgroup p → Matrix (Fin d) (Fin d) ℤ_[p]) (U : padicInertiaSubgroup p → Matrix (Fin d) (Fin d) (padicIntMvPowerSeries p d))
      (yv : Fin n' → Fin d → ℤ_[p]) (H : Subgroup (padicInertiaSubgroup p)) (w : ℤ) (c : padicInertiaSubgroup p → padicIntMvPowerSeries p d),
      (∀ (σ : H1) (v : V), ((ρ1 σ v : V) : F) = ρ ⟨σ, h1 σ.2⟩ v) ∧ IsFoxMatrixOfAction p ρ1 b a U ∧ Coord p b y yv ∧
      IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H1 ∧
      (∀ σ ∈ H, (U σ).det = C ((inertiaCyclotomicChar p σ ^ w : ℤ_[p]ˣ) : ℤ_[p]) * c σ) ∧ IsOneUnitMulCocycle p H a c ∧ HasPowerFactorisation p H a yv c :=
  abelRelationForCocycles_holds p (lubinTateCharacterWeights_of_ne_two p hM.1.1) H0 F ρ g n α β x hM hN V g' n' α' β' y hV hS hC hn d b hb
end AbsoluteGrothendieck.DeterminantFactorization
