import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.UnipotentRadicalCohomology.KoszulCohomologyStatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Smoothing
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11
open KosQ ArithmeticGroupCohomology

def ResBd {T Γ : Type} [CommRing T] [Group Γ] (N : Subgroup Γ) (R : ℕ → Rep T Γ)
    (d : ∀ j, ArithmeticGroupCohomology.HochschildSerrePairMaps.EquivariantRepMap (MonoidHom.id Γ) (R j) (R (j + 1))) : ∀ i, (R i).V → Prop
  | 0, y => y = 0
  | j + 1, y => ∃ w : (R j).V, (∀ n : N, (R j).ρ n w = w) ∧ (d j).l w = y

def ResCoh : Prop :=
  ∀ (T Γ : Type) [CommRing T] [Group Γ] (N : Subgroup Γ) [N.Normal] (C : Rep T Γ) (R : ℕ → Rep T Γ)
    (ε : ArithmeticGroupCohomology.HochschildSerrePairMaps.EquivariantRepMap (MonoidHom.id Γ) C (R 0)) (d : ∀ j, ArithmeticGroupCohomology.HochschildSerrePairMaps.EquivariantRepMap (MonoidHom.id Γ) (R j) (R (j + 1))),
    Function.Injective ε.l →
    (∀ y, (d 0).l y = 0 ↔ ∃ x, ε.l x = y) →
    (∀ j y, (d (j + 1)).l y = 0 ↔ ∃ x, (d j).l x = y) →
    (∀ j b (x : groupCohomology (Rep.res N.subtype (R j)) (b + 1)), x = 0) →
    ∀ i, ∃ ψ : ↥(Representation.invariants ((R i).ρ.comp N.subtype) ⊓ LinearMap.ker (d i).l) →ₗ[T]
        (ArithmeticGroupCohomology.HochschildSerrePairMaps.cohomologyQuotientRep N C i).V,
      Function.Surjective ψ ∧
      (∀ w, ψ w = 0 ↔ ResBd N R d i w.1) ∧
      ∀ (γ : Γ) w w', w'.1 = (R i).ρ γ w.1 → ψ w' = (ArithmeticGroupCohomology.HochschildSerrePairMaps.cohomologyQuotientRep N C i).ρ (QuotientGroup.mk' N γ) (ψ w)

def PolResData : Prop :=
  ∀ (T Q M 𝒬 ℳ κ δ : Type) [CommRing T] [Algebra ℂ T] [Group Q] [Group M] [Group 𝒬] [Group ℳ] [Fintype κ]
    [LinearOrder κ] [Fintype δ] [DecidableEq δ] (ι : Q →* 𝒬) (ι' : M →* ℳ) (π : Q →* M) (σ : M →* Q) (p : 𝒬 →* ℳ)
    (K : Subgroup 𝒬) (W : Q →* Matrix δ δ ℂ) (ad : M →* Matrix κ κ ℝ) (u : π.ker → κ → ℝ)
    (U : (κ → ℝ) → Matrix δ δ ℂ) (W' : M →* Matrix (Finset κ × δ) (Finset κ × δ) ℂ) (v : Q → κ → ℝ)
    (a : (Level.triv ℂ K).Act T) (a' : (Level.triv ℂ (K.map p)).Act T)
    (ρ : ∀ j, Representation ℂ Q (AutomorphicCohomology.PolynomialFormStatements.PolynomialForms κ δ j)),
    AutomorphicCohomology.AbPar ι ι' π σ p K W ad u U →
    (∀ m, W' m = Matrix.kroneckerMap (· * ·) (LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam (ad m⁻¹).transpose)) (W (σ m))) →
    (∀ s, a'.op s - MonoidAlgebra.mapDomain p (a.op s) ∈ (Level.triv ℂ (K.map p)).ideal) →
    AutomorphicCohomology.PolynomialFormStatements.Split π σ u v → (∀ j g, ρ j g = AutomorphicCohomology.PolynomialFormStatements.act (ad (π g)⁻¹) (v g) (W g) j) →
    ∃ (ε : ArithmeticGroupCohomology.HochschildSerrePairMaps.EquivariantRepMap (MonoidHom.id Q) (AutomorphicCohomology.coefficientModule a (AutomorphicCohomology.matRep W) ι) (AutomorphicCohomology.coefficientModule a (ρ 0) ι))
      (d : ∀ j, ArithmeticGroupCohomology.HochschildSerrePairMaps.EquivariantRepMap (MonoidHom.id Q) (AutomorphicCohomology.coefficientModule a (ρ j) ι) (AutomorphicCohomology.coefficientModule a (ρ (j + 1)) ι)),
      (∀ (F : ArithmeticGroupCohomology.Fn a (δ → ℂ)) g, (show ArithmeticGroupCohomology.Fn a (AutomorphicCohomology.PolynomialFormStatements.PolynomialForms κ δ 0) from ε.l F).val g = AutomorphicCohomology.PolynomialFormStatements.incl (F.val g)) ∧
      (∀ j (F : ArithmeticGroupCohomology.Fn a (AutomorphicCohomology.PolynomialFormStatements.PolynomialForms κ δ j)) g,
        (show ArithmeticGroupCohomology.Fn a (AutomorphicCohomology.PolynomialFormStatements.PolynomialForms κ δ (j + 1)) from (d j).l F).val g = AutomorphicCohomology.PolynomialFormStatements.dP j (F.val g)) ∧
      Function.Injective ε.l ∧
      (∀ y, (d 0).l y = 0 ↔ ∃ x, ε.l x = y) ∧
      ∀ j y, (d (j + 1)).l y = 0 ↔ ∃ x, (d j).l x = y

def InvIsoL : Prop :=
  ∀ (T Q M 𝒬 ℳ κ δ : Type) [CommRing T] [Algebra ℂ T] [Group Q] [Group M] [Group 𝒬] [Group ℳ] [Fintype κ]
    [LinearOrder κ] [Fintype δ] [DecidableEq δ] (ι : Q →* 𝒬) (ι' : M →* ℳ) (π : Q →* M) (σ : M →* Q) (p : 𝒬 →* ℳ)
    (K : Subgroup 𝒬) (W : Q →* Matrix δ δ ℂ) (ad : M →* Matrix κ κ ℝ) (u : π.ker → κ → ℝ)
    (U : (κ → ℝ) → Matrix δ δ ℂ) (W' : M →* Matrix (Finset κ × δ) (Finset κ × δ) ℂ) (v : Q → κ → ℝ)
    (a : (Level.triv ℂ K).Act T) (a' : (Level.triv ℂ (K.map p)).Act T)
    (ρ : ∀ j, Representation ℂ Q (AutomorphicCohomology.PolynomialFormStatements.PolynomialForms κ δ j)),
    AutomorphicCohomology.AbPar ι ι' π σ p K W ad u U →
    (∀ m, W' m = Matrix.kroneckerMap (· * ·) (LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam (ad m⁻¹).transpose)) (W (σ m))) →
    (∀ s, a'.op s - MonoidAlgebra.mapDomain p (a.op s) ∈ (Level.triv ℂ (K.map p)).ideal) →
    AutomorphicCohomology.PolynomialFormStatements.Split π σ u v → (∀ j g, ρ j g = AutomorphicCohomology.PolynomialFormStatements.act (ad (π g)⁻¹) (v g) (W g) j) →
    ∃ (θ : ∀ j, (AutomorphicCohomology.coefficientModule a' (AutomorphicCohomology.matRep W') ι').V →ₗ[T] (AutomorphicCohomology.coefficientModule a (ρ j) ι).V) (c : ℂ), c ≠ 0 ∧
      (∀ j (G : ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ)), (∀ x, Deg j (G.val x)) → θ j G = 0 → G = 0) ∧
      (∀ j (F : ArithmeticGroupCohomology.Fn a (AutomorphicCohomology.PolynomialFormStatements.PolynomialForms κ δ j)), (∀ n : π.ker, (AutomorphicCohomology.coefficientModule a (ρ j) ι).ρ n F = F) ↔
        ∃ G : ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ), (∀ x, Deg j (G.val x)) ∧ θ j G = F) ∧
      (∀ j (q : Q) (G : ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ)), θ j ((AutomorphicCohomology.coefficientModule a' (AutomorphicCohomology.matRep W') ι').ρ (π q) G) = (AutomorphicCohomology.coefficientModule a (ρ j) ι).ρ q (θ j G)) ∧
      ∀ j (G H : ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ)), (∀ x, H.val x = (koszulDifferentialMatrix U).mulVec (G.val x)) →
        ∀ g, AutomorphicCohomology.PolynomialFormStatements.dP j ((show ArithmeticGroupCohomology.Fn a (AutomorphicCohomology.PolynomialFormStatements.PolynomialForms κ δ j) from θ j G).val g) =
          c • (show ArithmeticGroupCohomology.Fn a (AutomorphicCohomology.PolynomialFormStatements.PolynomialForms κ δ (j + 1)) from θ (j + 1) H).val g

def CutNCohKosL : Prop := KosEqv → PolResData → InvIsoL → ResCoh → NCohKos

end ArtinAllFieldsProofs.P3_11
