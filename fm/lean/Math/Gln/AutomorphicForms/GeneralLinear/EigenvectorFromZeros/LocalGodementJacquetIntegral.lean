import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.HeckeOnWhittaker

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.EigenvectorFromZeros
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

variable {k : Type} [Field k] [NumberField k] {m : ℕ}
def IsHermiteRepresentativeSet (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (M : (Ad k)ˣ) (j : ℕ) (R : Finset (GL (Fin (m + 1 + 1)) (v.adicCompletion k))) : Prop :=
  (∀ x ∈ IntegralLastRowDeterminantSet v M j, ∃! x₀, x₀ ∈ R ∧ K1 v M (x₀⁻¹ * x)) ∧ (∀ x₀ ∈ R, x₀ ∈ IntegralLastRowDeterminantSet v M j ∧ ∃ (b : Fin (m + 1) → (v.adicCompletion k)) (n : GL (Fin (m + 1)) (v.adicCompletion k)) (ν : Fin (m + 1) → ℤ), (∀ i, ‖b i‖ ≤ 1) ∧ Uni n ∧ 0 ≤ ν ∧
    ∑ i, ν i = j ∧ x₀ = (RankinSelbergDefinitions.col (m + 1) b : GL (Fin (m + 1 + 1)) (v.adicCompletion k)) * up (m + 1).le_succ (n * dg fun i => ϖ ^ ν i) ∧ ((∀ i, i ≠ 0 → ν i = 0) → n ∈ KO v (m + 1))) ∧
  ((R.filter fun x₀ => ‖x₀.val 0 0‖ = (q v ^ j)⁻¹).card : ℝ) = q v ^ (j * (m + 1))
structure W3 [AdeleTopologyProperties k] (S : Finset (Pl k)) (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (M : (Ad k)ˣ) (c : k) (α : ℂ) (Φ : G k (m + 1 + 1) → ℂ) : Prop where
  unif : Unif v ϖ
  mem : v ∈ S
  md : IsModulus₂ S M
  deep : ‖pv v M.val‖ < 1
  un : IsUnramifiedCharacterOff c {v}ᶜ
  cont : Continuous Φ
  inv : IsInvariantRationalUnipotentFromRow (m + 1 + 1) Φ
  lev : Lev Set.univ M Φ
  z00 : ColumnMeansVanishOn c (CentreMirabolicLocus S) Φ
  kH : IsSmallerCompactInvariant v Φ
  cen : ∀ z : (v.adicCompletion k)ˣ, ∃ w : ℂ, ∀ g ∈ CentreMirabolicLocus S, Φ (g * finitePlaceEmbedding v (blockScalarDiagonal (m + 1 + 1) z)) = w * Φ g
  h3 : ∀ y ∈ CentreMirabolicLocus S, gv v y = 1 → ∀ l, co c 0 Φ (y * pw v ϖ l) = firstCoordPowerSequence (α / √(q v) ^ (m + 1)) l * co c 0 Φ y

def FixedByMirabolicCongruenceSubgroup : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) S v ϖ M c α (Φ : G k (m + 1 + 1) → ℂ), W3 S v ϖ M c α Φ → ∀ κ, K1 v M κ → ∀ g, Φ (g * finitePlaceEmbedding v κ) = Φ g
def CongruenceCosetSumEigenvalue : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) S v ϖ M c α (Φ : G k (m + 1 + 1) → ℂ), W3 S v ϖ M c α Φ → (∀ κ, K1 v M κ → ∀ g, Φ (g * finitePlaceEmbedding v κ) = Φ g) → ∀ j R, IsHermiteRepresentativeSet v ϖ M j R →
  ∀ g, ∑ x₀ ∈ R, Φ (g * finitePlaceEmbedding v x₀) = (√(q v) ^ (m + 1) * α) ^ j * Φ g
def LocalGodementJacquetCosetSum : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (v : Pl k) ϖ (M : (Ad k)ˣ) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (r : ℕ) (α : ℂ), Unif v ϖ → ‖pv v M.val‖ < 1 → ∃ (vol σ : ℝ), 0 < vol ∧
  ∀ f : GL (Fin (m + 1 + 1)) (v.adicCompletion k) → ℂ, Continuous f → (∃ B, ∀ x, ‖f x‖ ≤ B * sz x ^ r) → (∀ x κ, K1 v M κ → f (x * κ) = f x) →
  (∀ j R, IsHermiteRepresentativeSet v ϖ M j R → ∑ x₀ ∈ R, f x₀ = (√(q v) ^ (m + 1) * α) ^ j * f 1) → ∀ s : ℂ, σ < s.re →
    (1 - α * qs v s) * LocalGodementJacquetZeta μ (MonoidHom.id _) (IntegralLastRowIndicator v M) f s 1 = vol * f 1
def LocalTranslateSumLevel : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (S : Finset (Pl k)) (v : Pl k) (M : (Ad k)ˣ) (μ : G k n →₀ ℂ), v ∈ S → IsModulus₂ S M → (∀ y ∈ μ.support, IsTrivialOffPlaces {v} y) →
  ∃ M₃, IsModulus₂ S M₃ ∧ ‖pv v M₃.val‖ < 1 ∧ ∀ Φ : G k n → ℂ, Lev Set.univ M Φ → Lev Set.univ M₃ (act μ Φ)
def SeriesCentralEigenfunction : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (X : Dat k m), X.Bas → ∀ z : (X.v.adicCompletion k)ˣ, ∃ w : ℂ, ∀ g, X.A (g * finitePlaceEmbedding X.v (blockScalarDiagonal (m + 1) z)) = w * X.A g
def WhittakerRayVectorExists : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) (X : Dat k (m + 1)) c P Φ₀ (a : Sys k) (Φ' : G k (m + 1 + 1) → ℂ), X.Bas → X.HeckePolynomialWhittakerData c P Φ₀ →
  (∀ β : Fin (m + 1) → ℂ, Function.Injective β → MvPolynomial.eval (fun i : Fin (m + 1) => (Finset.univ.val.map β).esymm (i.val + 1)) P ≠ 0) →
  (∃ r, HasModerateGrowthOfOrder r Φ') → IsInvariantRationalUnipotentFromRow (m + 1 + 1) Φ' → Lev Set.univ X.M Φ' → (∀ u ∉ X.S, Sat u Φ' (a u)) → (∀ g ∈ CentreMirabolicLocus X.S, Φ' g = X.A g) →
  ∃ (M₃ : (Ad k)ˣ) (Φ₃ : G k (m + 1 + 1) → ℂ), W3 X.S X.v X.ϖ M₃ c X.α Φ₃ ∧ Φ₃ ≠ 0 ∧ (∃ r, HasModerateGrowthOfOrder r Φ₃) ∧ ∀ u ∉ X.S, Sat u Φ₃ (a u)
def LocalZetaOfWhittakerRayVector : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) S v ϖ M c α (a : Sys k) (Φ : G k (m + 1 + 1) → ℂ), W3 S v ϖ M c α Φ → Φ ≠ 0 → (∃ r, HasModerateGrowthOfOrder r Φ) → (∀ u ∉ S, Sat u Φ (a u)) → Lead v (m + 1 + 1) a α

end GeneralLinearForms.EigenvectorFromZeros
