import Gln.Functoriality.SmallRank.Statements.MaassForms.HypothesesAndModel
open NumberField IsDedekindDomain UpperHalfPlane Matrix MeasureTheory
open scoped MatrixGroups ContDiff
set_option linter.unusedSectionVars false
noncomputable section
namespace MaassForm
open SymplecticTransfer AdelicSymplecticBasics
section glob
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
abbrev AdelicGL2NormOne (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) := G1 F S0 (Fin 2)
def IsBoundedCuspFormGL2 (φ : AdelicGL2NormOne F S0 → ℂ) : Prop := Continuous φ ∧ (∃ M, ∀ y, ‖φ y‖ ≤ M) ∧
  (∀ γ ∈ (ΓL F S0 _).subgroupOf (AdelicGL2NormOne F S0), ∀ y, φ (γ * y) = φ y) ∧
  Cuspidal ((ΓL F S0 _).subgroupOf _) (𝒩L F S0 _) φ
def IsSmoothVectorGL2 (B : URep (AdelicGL2NormOne F S0)) (x : B.E) : Prop :=
  IsOpen {l : GL (Fin 2) (Af F S0) | ∀ y, IsNormOneLift l y → B.ρ y x = x}
structure GL2HilbertRealisation (ρ : CuspFin F S0 (Fin 2)) where
  B : URep (AdelicGL2NormOne F S0)
  pr : (AdelicGL2NormOne F S0 → ℂ) →ₗ[ℂ] B.E
  eqv : ∀ f y, IsBoundedCuspFormGL2 f → pr (rt y f) = B.ρ y (pr f)
  fin : ∀ x, x ≠ 0 → IsSmoothVectorGL2 B x → ∃ q : B.E →ₗ[ℂ] ρ.Y, q x ≠ 0 ∧
    ∀ x' l y, IsSmoothVectorGL2 B x' → IsNormOneLift l y → q (B.ρ y x') = ρ.π l (q x')
variable (F S0)
def GL2CuspidalSpectrumDiscrete : Prop := ∀ φ : AdelicGL2NormOne F S0 → ℂ, IsBoundedCuspFormGL2 φ → φ ≠ 0 → ∃ ρ, ∃ R : GL2HilbertRealisation ρ, R.pr φ ≠ 0
def FlathGL2 : Prop := ∀ (ρ : CuspFin F S0 (Fin 2)) v, ∃ c : LocComp ρ v, ∀ x : ρ.Y, x ≠ 0 →
  ∃ q : ρ.Y →ₗ[ℂ] c.Y, q x ≠ 0 ∧ ∀ g h x', EmbAt v g h → q (ρ.π h x') = c.π g (q x')
def GL2CuspidalDiscreteInnerProduct : Prop := ∀ φ : AdelicGL2NormOne F S0 → ℂ, IsBoundedCuspFormGL2 φ → φ ≠ 0 → ∃ ρ : CuspFin F S0 (Fin 2), ∃ ψ ∈ ρ.ρ,
  ∫ g in ρ.m.D, φ g * starRingEnd ℂ (ψ g) ∂ρ.m.μ ≠ 0
variable {F S0}
def IsRealPlaceLift (h : SL(2, ℝ)) (y : AdelicGL2NormOne F S0) : Prop := y.1.2 = 1 ∧
  ∀ i j, y.1.1.val i j = (fun _ => h i j, (1 : Matrix (Fin 2) (Fin 2) _) i j)
def IsWeightZeroEigenfunction (lam : ℂ) (φ : AdelicGL2NormOne F S0 → ℂ) : Prop := ∀ g, ∃ f : ℍ → ℂ,
  ContDiffOn ℝ ∞ (f ∘ ofComplex) {z | 0 < z.im} ∧ (∀ z, hyperbolicLaplacian f z = lam * f z) ∧
  ∀ h y, IsRealPlaceLift h y → φ (g * y) = f (h • UpperHalfPlane.I)
end glob

def SphLang (F : Type) [Field F] [NumberField F] : Prop := ∀ (v : Pl F) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin 2) v)),
  ρ.Good → ρ.Sph → ∃ (𝔣 : Fam 2 v) (z : Fin 𝔣.β.r → ℂ), Function.Injective 𝔣.β.blk ∧
    (∀ i g, (𝔣.δ i).π g = 1) ∧ (Antitone fun i => (z i).re) ∧ AutomorphicComparison.Quo (𝔣.InducedFamilySpace z) ρ

open SymmetricPowerDeduction SymmetricPowerDeduction.AutomorphicData in
def RealPlaceDictionary {W : AutomorphicData} (D : AutomorphicComparison.AutomorphicDictionary W) : Prop := ∀ (v₀ : TotallyRealFieldFinitePlace RatAsTotallyRealField) (ρ : CuspFin RatAsTotallyRealField.K {v₀} (Fin 2))
  (φ : AdelicGL2NormOne RatAsTotallyRealField.K {v₀} → ℂ) (lam : ℂ) (w : TotallyRealFieldInfinitePlace RatAsTotallyRealField), IsBoundedCuspFormGL2 φ → IsWeightZeroEigenfunction lam φ →
  (∃ ψ ∈ ρ.ρ, ∫ g in ρ.m.D, φ g * starRingEnd ℂ (ψ g) ∂ρ.m.μ ≠ 0) → ∃ (ε ε' : Bool) (s₁ s₂ : ℂ),
    toRealWeilRep (reP (W.par ((D.cusp RatAsTotallyRealField v₀).cusp ρ 0)) w) = ({(ε, s₁), (ε', s₂)}, 0) ∧
    lam = 1 / 4 - ((s₁ - s₂) / 2) ^ 2

structure GL2RationalHypotheses : Prop where
  spec : ∀ v₀, GL2CuspidalSpectrumDiscrete RatAsTotallyRealField.K {v₀}
  flath : ∀ v₀, FlathGL2 RatAsTotallyRealField.K {v₀}
  sph : SphLang RatAsTotallyRealField.K
def RamOf : Prop := GL2RationalHypotheses → AutomorphicComparison.RamanujanBoundLowRank → Ramanujan
def SelOf : Prop := ∀ (W : SymmetricPowerDeduction.AutomorphicData) (D : AutomorphicComparison.AutomorphicDictionary W), (∀ v₀, GL2CuspidalDiscreteInnerProduct RatAsTotallyRealField.K {v₀}) → RealPlaceDictionary D →
  SymmetricPowerDeduction.RamanujanSelbergRankTwo W → Selberg
def SelbergRamanujanOfGL2Inputs₂ : Prop := ∀ X : Model, CitedTheorems X → AssumedArguments X → GL2RationalHypotheses → AutomorphicComparison.SquareIntegrableParameterBounded X.D.R →
  (∀ v₀, GL2CuspidalDiscreteInnerProduct RatAsTotallyRealField.K {v₀}) → RealPlaceDictionary X.D → Selberg ∧ Ramanujan

section loc
variable {F : Type} [Field F] [NumberField F]
def al (A : Type) [Field A] [CharZero A] (p : ℕ) (hp : p.Prime) : Option (Fin p) → GL (Fin 2) A
  | some b => GeneralLinearGroup.mkOfDetNeZero !![(p : A), -((b : ℕ) : A); 0, 1] (by simp [hp.ne_zero])
  | none => GeneralLinearGroup.mkOfDetNeZero !![1, 0; 0, (p : A)] (by simp [hp.ne_zero])
end loc
end MaassForm
