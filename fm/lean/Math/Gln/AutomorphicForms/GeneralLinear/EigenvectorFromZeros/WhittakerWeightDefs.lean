import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.RankinSelbergZeros

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.EigenvectorFromZeros
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

open GeneralLinearForms.IwahoriForms GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.ReductionTheory
variable {k : Type} [Field k] [NumberField k] {m : ℕ}
def aS (c : k) (U : Set (G k (m + 1))) (h : G k m) : ℂ := if e : ∃ b : G k (m + 1), Uni b ∧ ∃ η ∈ U, uh h = b * η then psi (algebraMap k _ c * sup 0 e.choose) else 0
structure PrescribedWeightVector [AdeleTopologyProperties k] (c : k) (S : Finset (Pl k)) (M₀ M : (Ad k)ˣ) (a : Sys k) (Θ Θβ : G k (m + 1) → ℂ) (ai : GL (Fin m) (EE k) → ℂ) (U : Set (G k (m + 1))) (ε : ℝ) : Prop where
  md : IsModulus₂ S M
  mg : ∃ r, HasModerateGrowthOfOrder r Θ ∧ SmW r Θ
  inv : IsInvariantRationalUnipotentFromRow (m + 1) Θ
  cen : ∀ z, ∃ w : ℂ, ∀ g, Θ (blockScalarDiagonal (m + 1) z * g) = w * Θ g
  lev : Lev Set.univ M Θ
  sat : ∀ u ∉ S, Sat u Θ (a u) ∧ Sat u Θβ (a u)
  mgβ : (∃ r, HasModerateGrowthOfOrder r Θβ) ∧ IsInvariantRationalUnipotentFromRow (m + 1) Θβ
  z00 : ColumnMeansVanishOn c (CentreMirabolicLocus S) Θ
  w : ∀ (x : GL (Fin m) (EE k)) (h : G k m) y, IsTrivialOffPlaces S h → Ofs S y → glInfiniteComponent y = 1 → co c 0 Θ (uh (jE x * h) * y) = ai x * aS c U h * co c 0 Θβ y
  ne : co c 0 Θβ 1 ≠ 0
  aic : Continuous ai ∧ ai 1 = 1 ∧ ∀ u h, Uni u → ai (u * h) = psi (algebraMap k _ c * infiniteInclusion (sup 0 u)) * ai h
  archWeightSupport : ∀ h, ai h ≠ 0 → ∃ u σ, Uni u ∧ ‖σ.val - 1‖ ≤ ε ∧ h = u * σ
  us : ∀ η ∈ U, Near S 0 M₀ η
  u1 : ∃ b : G k (m + 1), Uni b ∧ Near S 0 M₀ b ∧ ∃ η ∈ U, (1 : G k (m + 1)) = b * η
structure PrescribedWeightTypedVector [AdeleTopologyProperties k] (c : k) (S T : Finset (Pl k)) (u₀ : Pl k) (δ ϖ₀ : (u₀.adicCompletion k)ˣ) (M : (Ad k)ˣ) (a : Sys k) (Θ Θβ : G k (m + 1) → ℂ) (aw : G k m → ℂ) : Prop where
  un : IsUnramifiedCharacterOff c (↑S \ ↑T)
  md : IsModulus₂ S M
  deep : ∀ u ∈ S, ‖pv u M.val‖ < 1
  mg : ∃ r, HasModerateGrowthOfOrder r Θ ∧ SmW r Θ
  inv : IsInvariantRationalUnipotentFromRow (m + 1) Θ
  cen : ∀ z, ∃ w : ℂ, ∀ g, Θ (blockScalarDiagonal (m + 1) z * g) = w * Θ g
  lev : Lev Set.univ M Θ
  sat : ∀ u ∉ S, Sat u Θ (a u) ∧ Sat u Θβ (a u)
  mgβ : (∃ r, HasModerateGrowthOfOrder r Θβ) ∧ IsInvariantRationalUnipotentFromRow (m + 1) Θβ
  sub : T ⊆ S
  kH : ∀ u ∈ T, IsSmallerCompactInvariant u Θ
  u0 : u₀ ∈ S ∧ u₀ ∉ T ∧ HasAddCharConductorMaximalIdeal u₀ δ ∧ Unif u₀ ϖ₀
  typ : ∀ u x g, InJ u₀ δ u x → Θ (g * uh (finitePlaceEmbedding u₀ x)) = chi u₀ δ ϖ₀ u x * Θ g
  z00 : ColumnMeansVanishOn c (CentreMirabolicLocus S) Θ
  w : ∀ h y, OnI S h → Ofs S y → glInfiniteComponent y = 1 → co c 0 Θ (uh h * y) = aw h * co c 0 Θβ y
  ne : co c 0 Θβ 1 ≠ 0
  a1 : aw 1 ≠ 0
  awc : Continuous aw
  cpt : ∃ C : Set (G k m), IsCompact C ∧ ∀ h, OnI S h → aw h ≠ 0 → ∃ n, ∃ x ∈ C, Uni n ∧ h = n * x
  aT : ∀ u ∈ T, ∀ h, OnI S h → aw h ≠ 0 → ∃ n, ∃ κ ∈ KO u m, Uni n ∧ gv u h = n * κ

end GeneralLinearForms.EigenvectorFromZeros
