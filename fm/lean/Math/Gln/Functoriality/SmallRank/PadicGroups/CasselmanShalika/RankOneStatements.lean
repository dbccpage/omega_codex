import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.SimpleAffineRoots
import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.InertStatement
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryCasselmanShalika₂
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.CasselmanShalikaSymplectic WhittakerFunctionals
def RankOneDatumShortAndAffineRoot : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) [StarRing (Fv F v)] [NormedStarGroup (Fv F v)]
  (n : ℕ) (a : SymplecticIndex₂ n) (m : ℤ) (u : Fv F v) (hu0 : u ≠ 0), IsOddUnramifiedInvolution v → ‖u‖ = qv v ^ (-m) →
  (m = 0 ∧ wtB n a = 1 ∨ m = 1 ∧ wtB n a = -n) →
  ∃ R : R1 (UnitaryIwahori n v), R.s = mA a u hu0 ∧
    R.X = {g | ∃ x b h, ‖x‖ ≤ qv v ^ (-m) ∧ ‖b‖ ≤ qv v ^ (-m) ∧ g = rankOneRootElement a x b h} ∧
    (m = 0 → ∀ K : SkewResidueRepresentatives v, (R.Q : ℝ) = qv v * Nat.card K.κ)
def StFrob : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) [StarRing (Fv F v)] [NormedStarGroup (Fv F v)]
  (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (OddUnitaryAtPlace n v) V) (hs : Smooth π)
  (l : fx π (UnitaryIwahori n v) →ₗ[ℂ] ℂ) (c : (Fin n → ℤ) → ℂ), (∀ μ ν, c (μ + ν) = c μ * c ν) → (∀ μ, c μ ≠ 0) →
  (∀ μ : Fin n → ℤ, Antitone μ → 0 ≤ lastZ μ → ∀ y : fx π (UnitaryIwahori n v),
    l ⟨_, ej_mem_fx hs I_cpt (π (tU μ) y)⟩ = c μ * l y) →
  ∃ L : V →ₗ[ℂ] ℂ, (∀ y : fx π (UnitaryIwahori n v), L y = l y) ∧ (∀ u ∈ OddUnitaryBorelRadical n (Fv F v), ∀ z, L (π u z) = L z) ∧
    (∀ μ z, L (π (tU μ) z) = c μ * L z) ∧ ∀ d ∈ OddUnitaryIntegralSubgroup n v, (mat d).IsDiag → ∀ z, L (π d z) = L z
end UnitaryLift.UnitaryCasselmanShalika₂
