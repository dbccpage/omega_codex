import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.Statement
import Gln.Functoriality.SmallRank.Statements.AutomorphicRepresentations.ClassificationAndLFunctions
import Gln.Functoriality.SmallRank.Statements.AutomorphicRepresentations.PotentialAutomorphy
open NumberField
noncomputable section
namespace LocalCoefficients
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory LocalHarmonicAnalysis AutomorphicRepresentationsGL.ShintaniLocalBaseChange SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
def ArchExponentBoundRank (n : ℕ) : Prop := ∀ (K : Type) [Field K] [NumberField K] (π : Cusp K (Fin n)), 0 < n → π.Unitary →
  (∀ w φ, HasRealParameter (jR w) π.1 φ → ∀ a ∈ φ, |a.2| ≤ 1 / 2 - 1 / ((n : ℝ) ^ 2 + 1)) ∧
  ∀ w φ, HasComplexParameter (jC w) π.1 φ → ∀ a ∈ φ, |a.2.re| ≤ 1 / 2 - 1 / ((n : ℝ) ^ 2 + 1)
theorem boundTowardsRamanujanArchimedean_link : BoundTowardsRamanujanArchimedean ↔ ∀ n, ArchExponentBoundRank n := ⟨fun h n K _ _ => h K n, fun h K _ _ n => h n K⟩
def IsobaricMultiplicityOneRank (n : ℕ) : Prop := ∀ (K : Type) [Field K] [NumberField K] (x y : EssentiallyCuspidalLeviDatum K n) (V : Finset (AdelicSymplecticBasics.Pl K)),
  0 < n → (∀ v ∉ V, (∀ i, ((x.f i).loc v).Sph) ∧ (∀ i, ((y.f i).loc v).Sph) ∧
    ∀ τ τ', x.IsUnramifiedSubquotient v τ → y.IsUnramifiedSubquotient v τ' → IsIsomorphicRep τ τ') →
  ∃ e : Fin x.β.r ≃ Fin y.β.r, ∀ i, ∃ h : y.m (e i) = x.m i, CuspIsometricEquivalent (x.f i) (h ▸ y.f (e i))
theorem cuspidalSupportUniqueness_link : CuspidalSupportUniqueness ↔ ∀ n, IsobaricMultiplicityOneRank n := ⟨fun h n K _ _ => h K n, fun h K _ _ n => h n K⟩
def CuspidalBaseChangeRank (n : ℕ) : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] (d : ℕ) σ η, CyclicExtensionNormCharacter k k' d σ η → d.Prime →
  ∀ (π : Cusp k (Fin n)), 0 < n → π.Unitary → ¬ CuspIsometricEquivalent π (π.tw η) →
    ∃ π' : Cusp k' (Fin n), π'.Unitary ∧ WLiftH π ![π'] ∧ CuspIsometricEquivalent π' (π'.cj σ)
theorem cuspidalBaseChangeExistsNormChar_link : CuspidalBaseChangeExistsNormChar ↔ ∀ n, CuspidalBaseChangeRank n :=
  ⟨fun h n k k' _ _ d σ η C p => h k k' d σ η C p n, fun h k k' _ _ d σ η C p n => h n k k' d σ η C p⟩
def SelfTwistBaseChangeRank (n : ℕ) : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] (d : ℕ) σ η, CyclicExtensionNormCharacter k k' d σ η → d.Prime →
  ∀ (π : Cusp k (Fin n)), 0 < n → π.Unitary → CuspIsometricEquivalent π (π.tw η) → ∃ (m : ℕ) (π' : Cusp k' (Fin m)),
    n = m * d ∧ π'.Unitary ∧ ¬ CuspIsometricEquivalent π' (π'.cj σ) ∧ LiftInd π fun j : Fin d => π'.cj (σ ^ j.val : k' ≃+* k').symm
theorem selfTwistBaseChangeNormChar_link : SelfTwistBaseChangeNormChar ↔ ∀ n, SelfTwistBaseChangeRank n :=
  ⟨fun h n k k' _ _ d σ η C p => h k k' d σ η C p n, fun h k k' _ _ d σ η C p n => h n k k' d σ η C p⟩
def CyclicDescentRank (n : ℕ) : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] (d : ℕ) σ η, CyclicExtensionNormCharacter k k' d σ η → d.Prime →
  ∀ (π' : Cusp k' (Fin n)), 0 < n → π'.Unitary → CuspIsometricEquivalent π' (π'.cj σ) →
    (∃ π : Cusp k (Fin n), π.Unitary ∧ WLiftH π ![π']) ∧ ∀ π₁ π₂ : Cusp k (Fin n), π₁.Unitary → π₂.Unitary →
      WLiftH π₁ ![π'] → WLiftH π₂ ![π'] → ∃ i : ℕ, CuspIsometricEquivalent π₂ ((fun π => π.tw η)^[i] π₁)
theorem invariantCuspidalDescentNormChar_link : InvariantCuspidalDescentNormChar ↔ ∀ n, CyclicDescentRank n :=
  ⟨fun h n k k' _ _ d σ η C p => h k k' d σ η C p n, fun h k k' _ _ d σ η C p n => h n k k' d σ η C p⟩
def StrongBaseChangeRank (n : ℕ) : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] (d : ℕ) s σ η (C : CycExt k k' d s σ η),
  d.Prime → ∀ (π : Cusp k (Fin n)) (Q : IC k' n), 0 < n → π.Unitary → Weak π Q → Strong C.le σ π Q
theorem weakLiftIsStrongLift_link : WeakLiftIsStrongLift ↔ ∀ n, StrongBaseChangeRank n :=
  ⟨fun h n k k' _ _ d s σ η C p => h k k' d s σ η C p n, fun h k k' _ _ d s σ η C p n => h n k k' d s σ η C p⟩
def HenniartLocalCyclicLiftRank (n : ℕ) : Prop := ∀ (x y : Pt) f τ, Cyc x y f τ → ∀ (ρ : Rp (GLv (Fin n) x.v)), 0 < n → IsUnitaryIrreducibleGeneric x ρ →
  ∃ R : Rp (GLv (Fin n) y.v), IsUnitaryIrreducibleGeneric y R ∧ Lift x f τ ρ R ∧ (∀ R', IsUnitaryIrreducibleGeneric y R' → Lift x f τ ρ R' → IsIsomorphicRep R' R) ∧
    rec' y _ R = resP x y 1 (rec' x _ ρ)
theorem henniartLocalShintaniBaseChange_link : HenniartLocalShintaniBaseChange ↔ ∀ n, HenniartLocalCyclicLiftRank n :=
  ⟨fun h n x y f τ C => h x y f τ C n, fun h x y f τ C n => h n x y f τ C⟩
def ClozelRationalityRank (n : ℕ) : Prop := ∀ (K : Type) [Field K] [NumberField K] (π : Cusp K (Fin n)) ρ, π.IsRegularAlgebraic → π.IsFin ρ →
  ((∃ (I : Type) (b : Module.Basis I ℂ ρ.Y), ∀ g i j, b.repr (ρ.π g (b i)) j ∈ rationalityField ρ) ∧
    FiniteDimensional ℚ (rationalityField ρ)) ∧
  ∀ σ : ℂ ≃+* ℂ, ∃ (π' : Cusp K (Fin n)) (ρ' : _), π'.IsFin ρ' ∧ IsAutC σ ρ ρ' ∧
    ∀ τ, π'.inf τ = π.inf (σ.symm.toRingHom.comp τ)
theorem clozelCAlgebraicRationality_link : ClozelCAlgebraicRationality ↔ ∀ n, ClozelRationalityRank n := ⟨fun h n K _ _ => h K n, fun h K _ _ n => h n K⟩
end LocalCoefficients
