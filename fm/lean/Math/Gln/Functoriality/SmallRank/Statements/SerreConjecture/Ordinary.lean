import Gln.Functoriality.SmallRank.Statements.ArtinConjecture.Statement
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ModularitySatoTateStatement
open NumberField IsDedekindDomain Filter
open scoped Pointwise
noncomputable section
namespace SerreModularityOrdinary
open TotallyRealEllipticStatement

section general
variable {F L R : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [CommRing R]

def OrdinaryAt (ρ : Gal(L/F) →* GL (Fin 2) R) (P : Ideal (𝓞 L))
    (μ : MulAction.stabilizer Gal(L/F) P →* Rˣ) : Prop :=
  (∀ σ ∈ P.inertia (MulAction.stabilizer Gal(L/F) P), μ σ = 1) ∧
  ∃ g : GL (Fin 2) R, ∀ σ : MulAction.stabilizer Gal(L/F) P,
    (g * ρ σ * g⁻¹).val 1 0 = 0 ∧ (g * ρ σ * g⁻¹).val 1 1 = μ σ

def RepUnramifiedAt (ρ : Gal(L/F) →* GL (Fin 2) R) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∀ (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver v.asIdeal],
    ∀ σ ∈ P.inertia (MulAction.stabilizer Gal(L/F) P), ρ (σ : MulAction.stabilizer Gal(L/F) P) = 1
end general

def SplitsCompletely (F : Type) [Field F] [NumberField F] (p : ℕ) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal →
    (p : 𝓞 F) ∉ v.asIdeal ^ 2 ∧ Ideal.absNorm v.asIdeal = p

section modp
variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] {p : ℕ}

def BigImage (r : Gal(L/F) →* GL (Fin 2) (ZMod p)) : Prop :=
  IsOpen (r.ker : Set Gal(L/F)) ∧ ∀ g : GL (Fin 2) (ZMod p), g.val.det = 1 → g ∈ r.range

def CycloDet (r : Gal(L/F) →* GL (Fin 2) (ZMod p)) : Prop :=
  ∀ (σ : Gal(L/F)) (ζ : L), ζ ^ p = 1 → σ ζ = ζ ^ (r σ).val.det.val

def OrdinaryModP (r : Gal(L/F) →* GL (Fin 2) (ZMod p)) : Prop :=
  ∀ (P : Ideal (𝓞 L)) [P.IsPrime], (p : 𝓞 L) ∈ P →
    ∃ μ : MulAction.stabilizer Gal(L/F) P →* (ZMod p)ˣ, OrdinaryAt r P μ ∧ μ ^ 2 ≠ 1
end modp

section padic
variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] {p : ℕ} [Fact p.Prime]

def Cong (a : PadicAlgCl p) (x : ZMod p) : Prop :=
  ∃ t : ℤ, (t : ZMod p) = x ∧ ‖a - (t : PadicAlgCl p)‖ < 1

def CycloDetAdic (ρ : Gal(L/F) →* GL (Fin 2) (PadicAlgCl p)) : Prop :=
  ∀ (σ : Gal(L/F)) (n : ℕ) (ζ : L) (a : ℕ), IsPrimitiveRoot ζ (p ^ n) → σ ζ = ζ ^ a →
    ‖(ρ σ).val.det - (a : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p)‖ ^ n

def OrdinaryAdic (ρ : Gal(L/F) →* GL (Fin 2) (PadicAlgCl p)) : Prop :=
  ∀ (P : Ideal (𝓞 L)) [P.IsPrime], (p : 𝓞 L) ∈ P →
    ∃ μ : MulAction.stabilizer Gal(L/F) P →* (PadicAlgCl p)ˣ, OrdinaryAt ρ P μ ∧
      ∃ σ, 1 ≤ ‖(((μ σ) ^ 2 : (PadicAlgCl p)ˣ) : PadicAlgCl p) - 1‖
end padic

def Serre (C : ℕ) : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (p : ℕ) [Fact p.Prime], C < p → SplitsCompletely F p →
  ∀ (r : Gal(L/F) →* GL (Fin 2) (ZMod p)), BigImage r → CycloDet r → OrdinaryModP r →
  ∀ ι : PadicAlgCl p ≃+* ℂ, ∃ φ : GT.G F → ℂ, IsHilbertWeightTwo φ ∧
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∃ c : ℂ,
      UnramifiedAt φ v ∧ HeckeEigen φ v c ∧
      ∀ Φ : ArtinSatoTate.FrobAt L v, Cong (ι.symm c) (r (Φ.σ : Gal(L/F))).val.trace

def FontaineMazur (C : ℕ) : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (p : ℕ) [Fact p.Prime], C < p → SplitsCompletely F p →
  ∀ (ρ : Gal(L/F) →* GL (Fin 2) (PadicAlgCl p)), Continuous ρ →
    (∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, RepUnramifiedAt (L := L) ρ v) →
    CycloDetAdic ρ → OrdinaryAdic ρ →
  ∀ (r : Gal(L/F) →* GL (Fin 2) (ZMod p)), BigImage r →
    (∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∀ Φ : ArtinSatoTate.FrobAt L v,
      Cong (ρ (Φ.σ : Gal(L/F))).val.trace (r (Φ.σ : Gal(L/F))).val.trace) →
  ∀ ι : PadicAlgCl p ≃+* ℂ, ∃ φ : GT.G F → ℂ, IsHilbertWeightTwo φ ∧
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∃ c : ℂ,
      UnramifiedAt φ v ∧ HeckeEigen φ v c ∧
      ∀ Φ : ArtinSatoTate.FrobAt L v, c = ι (ρ (Φ.σ : Gal(L/F))).val.trace

def Main : Prop := ∃ C : ℕ, Serre C ∧ FontaineMazur C
end SerreModularityOrdinary
