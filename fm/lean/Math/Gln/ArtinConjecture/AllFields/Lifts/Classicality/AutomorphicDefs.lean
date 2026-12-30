import Gln.ArtinConjecture.AllFieldsProofs.Statements.MainTheorem.Defs
import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.WeightsAndLevels
import Gln.ArtinConjecture.AllFields.Assembly.Induction.FlagsLatticesDefs
noncomputable section
open NumberField ArtinAllFieldsProofs.Top
namespace ArtinAllFields.GaloisLifts.Classicality₂
open DworkFamily.St (Ql)
open AdelicSymplecticBasics (Pl)
variable {p N : ℕ} [Fact p.Prime] {K : DworkFamily.St.Fld} [NumberField K] {O : Type} [CommRing O]

structure IsAlg (j : O → Ql p) (k : (K →+* Ql p) → Fin N → ℤ) (c : Top.Chr K N O) : Prop where
  anti : ∀ τ, StrictAnti (k τ)
  mem : ∀ v : Pl K, (p : 𝓞 K) ∈ v.asIdeal → v ∈ c.S
  small : Top.CompactOpen c.S c.A
  wild : ∀ v : Pl K, (p : 𝓞 K) ∈ v.asIdeal → ∀ a ∈ c.A v, ∀ i, j (c.χ v i a) = wtChar v (fun τ => k τ i.rev + (i.rev : ℕ)) a
  tame : ∀ v ∈ c.S, (p : 𝓞 K) ∉ v.asIdeal → ∀ a ∈ c.A v, ∀ i, c.χ v i a = 1

def Present (c : Top.Chr K N O) (θ : Pl K × Fin N → O) : Prop := ∀ A ≤ c.A, Top.CompactOpen c.S A →
  ∃ m, InfinitePlace.nrComplexPlaces K * (N + 1).choose 2 ≤ m + 1 ∧ ¬ Top.Chr.Absent ⟨c.S, A, c.χ⟩ θ m

def Occurs (k : (K →+* ℂ) → Fin N → ℤ) (S : Finset (Pl K)) (e : Pl K × Fin N → ℂ) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (ρ : Representation ℂ (ArithmeticGroupCohomology.GLq K N) V) (L : ArithmeticGroupCohomology.Level ℂ (ArithmeticGroupCohomology.GLa K N))
    (T : Type) (_ : CommRing T) (_ : Algebra ℂ T) (a : L.Act T) (θ : T →ₐ[ℂ] ℂ) (s : Pl K → ℕ → T) (m : ℕ),
    ArtinGalois.RCt.IsWt (fun τ i => -k τ i.rev - ((N : ℤ) - 1 - (i : ℕ))) ρ ∧ ArtinGalois.RCt.IsLevelOutsideGL L S ∧ (∀ v ∉ S, ∀ i ∈ Finset.Icc 1 N, ArtinGalois.RCt.IsSphericalHeckeOperatorGL a v i (s v i)) ∧
    ¬ ArithmeticGroupCohomology.LocalisationVanishes (RingHom.ker θ) (AutomorphicCohomology.coefficientCohomology a ρ (ArithmeticGroupCohomology.rationalToAdelicGL₅ K N) m) ∧ AutomorphicCohomology.cohomologyBottomDegree K N + AutomorphicCohomology.lz K N ≤ m ∧ ∀ v ∉ S, ∀ i : Fin N, θ (s v (i + 1)) = e (v, i)

end ArtinAllFields.GaloisLifts.Classicality₂
