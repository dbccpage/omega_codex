import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.WhittakerGrowth
import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.GlobalIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.EigenvectorFromZeros
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

open GeneralLinearForms.IwahoriForms GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.ReductionTheory
variable {k : Type} [Field k] [NumberField k] {J : ℕ}
structure WeightedWhittakerHypotheses [AdeleTopologyProperties k] (c : k) (S : Finset (Pl k)) (a : Sys k) (l : ℝ) (F Θ : G k (J + 1 + 1) → ℂ) (aw : G k (J + 1) → ℂ) : Prop where
  un : IsUnramifiedCharacterOff c S
  ne : S.Nonempty
  cont : Continuous F
  inv : IsInvariantRationalUnipotentFromRow (J + 1 + 1) F
  cen : ∀ z, ∃ w : ℂ, ∀ g, F (blockScalarDiagonal (J + 1 + 1) z * g) = w * F g
  levF : ∃ M, IsModulus₂ S M ∧ Lev Set.univ M F
  z00 : ColumnMeansVanishOn c (CentreMirabolicLocus S) F
  w : ∀ h y, OnI S h → Ofs S y → glInfiniteComponent y = 1 → co c 0 F (uh h * y) = aw h * co c 0 Θ y
  mg : ∃ r, HasModerateGrowthOfOrder r Θ
  invΘ : IsInvariantRationalUnipotentFromRow (J + 1 + 1) Θ
  sat : ∀ u ∉ S, Sat u Θ (a u) ∧ (0 : ℂ) ∉ a u ∧ ∀ z ∈ a u, ‖z‖ ≤ q u ^ l
  awc : Continuous aw
  cpt : ∃ C : Set (G k (J + 1)), IsCompact C ∧ ∀ h, OnI S h → aw h ≠ 0 → ∃ n, ∃ x ∈ C, Uni n ∧ h = n * x
def RestrictedWhittakerTranslate [AdeleTopologyProperties k] (c : k) (F : G k (J + 1 + 1) → ℂ) (g : G k (J + 1 + 1)) (h : G k (J + 1)) : ℂ := co c 0 F (uh h * g)
def PartialRankinSelbergIntegral [AdeleTopologyProperties k] (c : k) (A φ : G k (J + 1) → ℂ) (Sg : Finset (Pl k)) (s : ℂ) : ℂ :=
  ∫ h in {h | ∀ u ∉ Sg, NK u h}, A h * co (-c) 0 φ h * exp ((s - 1 / 2) * lnd h) ∂qm k (J + 1) 0
def Hol (x : ℝ) (f : ℂ → ℂ) : Prop := ∃ E : ℂ → ℂ, DifferentiableOn ℂ E {s | x < s.re} ∧ ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → f s = E s

def PieriFunctionExponentialBound : Prop := ∀ (n : ℕ) (a : Multiset ℂ) (s : (Fin n → ℤ) → ℂ) (ρ : ℝ), Pieri a s → (∀ z ∈ a, ‖z‖ < ρ) → ∃ C : ℝ, ∀ l, 0 ≤ l → ‖s l‖ ≤ C * ρ ^ (∑ i, l i)
def PieriFunctionUniformBound : Prop := ∀ n : ℕ, ∃ c : ℕ, ∀ (Q : ℝ) (a : Multiset ℂ) (s : (Fin n → ℤ) → ℂ), 2 ≤ Q → (∀ z ∈ a, ‖z‖ ≤ Q) → Pieri a s → s 0 = 1 → ∀ l, 0 ≤ l → ‖s l‖ ≤ Q ^ (c * ∑ j, (l j).natAbs)
def ShintaniWhittakerFormula : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (c : k) (u : Pl k) ϖ (a : Multiset ℂ) (Θ : G k n → ℂ), IsUnramifiedCharacterOff c {u}ᶜ → Unif u ϖ → Continuous Θ → IsInvariantRationalUnipotentFromRow n Θ → Sat u Θ a → (0 : ℂ) ∉ a →
  ∃ s : (Fin n → ℤ) → ℂ, Pieri a s ∧ s 0 = 1 ∧ ∀ y, gv u y = 1 → ∀ l, co c 0 Θ (y * finitePlaceEmbedding u (dg fun j => ϖ ^ l j)) * (√(q u) : ℂ) ^ twoRhoPairing l = s l * co c 0 Θ y
def WhittakerSummandGaugeDominated : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (J : ℕ) c S a l (F Θ : G k (J + 1 + 1) → ℂ) aw, WeightedWhittakerHypotheses c S a l F Θ aw → ∀ g ∈ CentreMirabolicLocus S, IsGaugeDominated (RestrictedWhittakerTranslate c F g) ∧ IsUnipotentEquivariant₃ c (RestrictedWhittakerTranslate c F g) ∧
  ∃ b : ℝ, ∀ h, b < lnd h → RestrictedWhittakerTranslate c F g h = 0
def WhittakerSumExpansion : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (J : ℕ) c S a l (F Θ : G k (J + 1 + 1) → ℂ) aw, WeightedWhittakerHypotheses c S a l F Θ aw → (∀ g ∈ CentreMirabolicLocus S, ∀ h, F (uh h * g) = sumOverUnipotentCosets (RestrictedWhittakerTranslate c F g) h) ∧ VanishesForLargeDet S F
def RankinSelbergIntegralEntire : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (J : ℕ) c S a l (F Θ : G k (J + 1 + 1) → ℂ) aw (φ : AdelicBoundedContinuous k (J + 1)), WeightedWhittakerHypotheses c S a l F Θ aw → IsInvariantRationalUnipotentFromRow (J + 1) φ → ∀ g ∈ Y1 S,
  Differentiable ℂ (PartialRankinSelbergIntegral c (RestrictedWhittakerTranslate c F g) φ S)
def RankinSelbergIntegralCongruenceCase : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (J : ℕ) c S a l (F Θ : G k (J + 1 + 1) → ℂ) aw (φ : AdelicBoundedContinuous k (J + 1)) (Sg : Finset (Pl k)) (u : Pl k) (M' : (Ad k)ˣ), WeightedWhittakerHypotheses c S a l F Θ aw → IsInvariantRationalUnipotentFromRow (J + 1) φ → S ⊆ Sg → u ∉ Sg →
  ‖pv u M'.val‖ < 1 → ∀ g ∈ Y1 S, gv u g = 1 → ∃ (C : ℂ) (X : Finset (Fin (J + 1) → u.adicCompletion k)) (σ : ℝ), ∀ s : ℂ, σ < s.re →
  ∫ h in {h | (∀ w ∉ insert u Sg, NK w h) ∧ ∃ y, Uni y ∧ K1 u M' (y * gv u h)}, RestrictedWhittakerTranslate c F g h * co (-c) 0 φ h * exp ((s - 1 / 2) * lnd h) ∂qm k (J + 1) 0 =
    C * ∑ x ∈ X, conj (psi (algebraMap k _ c * ev u (x (Fin.last J)))) * PartialRankinSelbergIntegral c (RestrictedWhittakerTranslate c F (g * finitePlaceEmbedding u (RankinSelbergDefinitions.col (J + 1) x))) φ Sg s
def RankinSelbergIntegralTemperedCase : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (J : ℕ) c S a l (F Θ : G k (J + 1 + 1) → ℂ) aw (E x : ℝ) (φ₀ : G k (J + 1) → ℂ) (h : IsCuspForm φ₀) (Sg : Finset (Pl k)) (u : Pl k),
  WeightedWhittakerHypotheses c S a l F Θ aw → 0 ≤ E → Rb k E → (⟨J + 1, J.succ_pos, φ₀, h⟩ : Form k).IsTemperedAtAlmostAllPlaces → l + E < x → S ⊆ Sg → u ∉ Sg →
  (∀ g ∈ Y1 S, ∀ φ, InCuspidalClass ⟨J + 1, J.succ_pos, φ₀, h⟩ φ → Hol x (PartialRankinSelbergIntegral c (RestrictedWhittakerTranslate c F g) φ Sg)) → ∀ g ∈ Y1 S, ∀ φ, InCuspidalClass ⟨J + 1, J.succ_pos, φ₀, h⟩ φ → Hol x (PartialRankinSelbergIntegral c (RestrictedWhittakerTranslate c F g) φ (insert u Sg))
def RankinSelbergEulerProduct₂ : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (J : ℕ) c S a l (F Θ : G k (J + 1 + 1) → ℂ) aw (φ : AdelicBoundedContinuous k (J + 1)) (b : Sys k) (Sg : Finset (Pl k)) (L : ℂ → ℂ), WeightedWhittakerHypotheses c S a l F Θ aw →
  IsInvariantRationalUnipotentFromRow (J + 1) φ → S ⊆ Sg → ∀ g ∈ Y1 S, (∀ u ∉ Sg, gv u g ∈ KO u (J + 1 + 1) ∧ Sat u φ (b u) ∧ (0 : ℂ) ∉ b u) → IsEuler Sg (fun w => eulerFactorPolynomial (ten (a w) (b w))) L →
  ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → zt (-c) (RestrictedWhittakerTranslate c F g) φ (s - 1 / 2) = PartialRankinSelbergIntegral c (RestrictedWhittakerTranslate c F g) φ Sg s * L s
def RankinSelbergIntegralZeros : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (J : ℕ) (v : Pl k) c S a l (F Θ : G k (J + 1 + 1) → ℂ) aw (E : ℝ) (α : ℂ) (φ : G k (J + 1) → ℂ) (h : IsCuspForm φ) (S'' : Finset (Pl k)) (b : Sys k) (ν : G k (J + 1 + 1) →₀ ℂ),
  WeightedWhittakerHypotheses c S a l F Θ aw → 0 ≤ l → 0 ≤ E → Rb k E → l + E < ht v α → Nzr v a (J + 1) α → Pure ⟨J + 1, J.succ_pos, φ, h⟩ → (⟨J + 1, J.succ_pos, φ, h⟩ : Form k).IsTemperedAtAlmostAllPlaces → LevelPlaces S'' → v ∉ S'' →
  Par ⟨J + 1, J.succ_pos, φ, h⟩ S'' b → (b v).Nodup → (∀ z ∈ b v, ‖z‖ = 1) → (∀ g ∈ ν.support, g ∈ Y1 S) →
  (∀ σ : ℝ, Integrable (fun x => (ν.sum fun g e => e * F (uh x * g)) * φ x * exp (σ * lnd x)) (qm k (J + 1) (J + 1))) →
  ∀ z ∈ b v, ∀ s : ℂ, α * z * qs v s = 1 → ∫ x, (ν.sum fun g e => e * F (uh x * g)) * φ x * exp ((s - 1 / 2) * lnd x) ∂qm k (J + 1) (J + 1) = 0

end GeneralLinearForms.EigenvectorFromZeros
