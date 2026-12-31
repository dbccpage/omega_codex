import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweVectors
import Gln.AnabelianGeometry.Foundations.Statements.UnitRoot.CompactGroupWithDegree
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}
def Off (S : Finset (P ka K)) (E : B.HDiv ka K) : Prop := 0 ≤ E ∧ ∀ z ∈ S, E z = 0
def PartialLSeriesCoeff (S : Finset (P ka K)) (A : Sat ka K Om) (d : ℕ) : Om := ∑ᶠ (E : B.HDiv ka K) (_ : Off S E ∧ E.deg = d), E.prod fun V n => FunctionFieldLFunctionRoots.hC (A V) n.toNat
def rv (y : Fin k → K) (g : Fam ka K k) : PlaceIndexedVector ka K (Fin k) := fun i V => Matrix.vecMul y (g V).val i
def Θ (Φ : PlaceIndexedVector ka K (Fin k) → Om) (g : Fam ka K k) : Om := ∑ᶠ (y : Fin k → K) (_ : y ≠ 0), Φ (rv y g)
def EulerProductLogDerivative₂ := AllF fun ka K Om _ _ _ _ _ _ _ _ _ => ∀ S (A : Sat ka K Om), PartialLSeriesCoeff S A 0 = 1 ∧
  PowerSeries.X * PowerSeries.derivative (R := Om) (PowerSeries.mk (PartialLSeriesCoeff S A)) = PowerSeries.mk (PartialLSeriesCoeff S A) * PowerSeries.mk fun n => if n = 0 then 0 else A.sn (sS S) n
def EulerProductRankinSelbergExpansion := AllF fun ka K Om _ _ _ _ _ _ _ _ k => ∀ (m : ℕ) (S : Finset (P ka K)) (A A' : Sat ka K Om) (s : P ka K → (Fin (k + m) → ℤ) → Om) (s' : P ka K → (Fin k → ℤ) → Om) (d : ℕ),
  (∀ V, V ∉ S → (A V).card = k + m ∧ (A' V).card = k ∧ 0 ∉ A V ∧ 0 ∉ A' V ∧ SymmetricFunctionAlgebra.IsSch (A V) (s V) ∧ SymmetricFunctionAlgebra.IsSch (A' V) (s' V)) →
  ∑ᶠ (a : Fin k → B.HDiv ka K) (_ : (∀ i, Off S (a i)) ∧ hd a k = d), ∏ᶠ (V) (_ : V ∉ S), s V (Fin.append (fun i => a i V) 0) * s' V (fun i => a i V) = PartialLSeriesCoeff S (A.mul A') d
def ThetaSeriesUnfolding := AllF fun ka K Om _ _ _ _ gen _ om ψ k => ∃ c : ℚ, 0 < c ∧ ∀ (pi : P ka K → Kˣ) N d (φ W φ' W' : Fam ka K (k + 1) → Om) (Φ Φ' : PlaceIndexedVector ka K (Fin (k + 1)) → Om), (∀ V, B.IsUnif V (pi V : K)) → IsCuspFormWithoutCentralCharacter N φ → IsCuspFormWithoutCentralCharacter N φ' →
  IsWhittakerFunction₂ om ψ φ W → IsWhittakerFunction₂ om ψ⁻¹ φ' W' → FT om ψ gen Φ Φ' → (∀ y, IsLeftRightInvariantOfLevel ⊥ N fun g => Φ (rv y g)) →
  {a | hd a (k + 1) = d ∧ ∃ h, IsInPrincipalCongruenceLevel 0 h ∧ (W * W' * fun g => Φ (rv (Pi.single (Fin.last k) 1) g)) (tp pi a * h) ≠ 0}.Finite ∧ DegreeClassIntegral N d (φ * φ' * Θ Φ) = c * TorusDivisorSum pi N d (W * W' * fun g => Φ (rv (Pi.single (Fin.last k) 1) g))
def ThetaSeriesTransformation := AllF fun ka K Om _ _ _ _ gen _ om ψ k => ∀ N (Φ Φ' : PlaceIndexedVector ka K (Fin (k + 1)) → Om), FT om ψ gen Φ Φ' → (∀ y, IsLeftRightInvariantOfLevel ⊥ N fun g => Φ (rv y g)) → ∃ d₀ : ℤ, ∀ (d : ℤ) g (φ : Fam ka K (k + 1) → Om),
  IsCuspFormWithoutCentralCharacter N φ → IsAdelicFamily g → IsDeg g d → φ g ≠ 0 → (d₀ ≤ d → Θ Φ g = (Nat.card ka : Om) ^ d * Φ' 0 - Φ 0) ∧ (d ≤ -d₀ → Θ Φ g = 0)
def SL := AllF fun ka K Om _ _ _ _ _ _ _ _ k => ∀ N, ∃ C : ℤ, ∀ (φ : Fam ka K k → Om) g D (j : ℕ), IsCuspFormWithoutCentralCharacter N φ → Tri g D → φ g ≠ 0 → j ≤ k → j * hd D k - C ≤ k * hd D j
def LC := AllF fun ka K Om _ _ _ _ _ _ _ _ k => ∀ (pi : P ka K → Kˣ) (S : Finset (P ka K)) (m : ℕ) (N : B.HDiv ka K), (∀ V, B.IsUnif V (pi V : K)) → 1 ≤ m → Off ∅ N → (∀ V, V ∉ S → N V = 0) →
  (∀ z ∈ S, ∀ h : GL (Fin (k + 1)) K, Cong z (N z) h → Lo.InHoweSubgroup z.1 (pi z) m h) → ∃ c : ℚ, 0 < c ∧ ∀ d (F : Fam ka K (k + 1) → Om), IsLeftRightInvariantOfLevel ⊥ N F → (∀ n g : Fam ka K (k + 1), Up n → IsAdelicFamily g → F (n * g) = F g) →
    (∀ g, IsAdelicFamily g → ∀ z ∈ S, (F g ≠ 0 → ∃ n h, Lo.Up n ∧ Lo.InHoweSubgroup z.1 (pi z) m h ∧ g z = n * h) ∧ ∀ h, Lo.InHoweSubgroup z.1 (pi z) m h → F (g * Pi.mulSingle z h) = F g) →
    {a | hd a (k + 1) = d ∧ ∃ h, IsInPrincipalCongruenceLevel 0 h ∧ F (tp pi a * h) ≠ 0}.Finite → TorusDivisorSum pi N d F = c * ∑ᶠ (a : Fin (k + 1) → B.HDiv ka K) (_ : (∀ i, ∀ z ∈ S, a i z = 0) ∧ hd a (k + 1) = d), (Nat.card ka : Om) ^ de a * F (tp pi a)
def R1 := AllF fun ka K Om _ _ _ _ _ K0 om ψ k => ∀ (sq : Om) (pi : P ka K → Kˣ) (S : Finset (P ka K)) (A A' : Sat ka K Om) (m : ℕ) N (φ φ' : Fam ka K (k + 1) → Om), sq ^ 2 = Nat.card ka → (∀ V, B.IsUnif V (pi V : K)) → S.Nonempty → (∀ z ∈ S, K0 z = 0) →
  1 ≤ m → Eig sq (sS S) φ A → Eig sq (sS S) φ' A' → HoweAt om ψ pi S m φ → HoweAt om ψ⁻¹ pi S m φ' → IsLeftRightInvariantOfLevel ⊤ N (φ * φ') →
  ∃ (c : Om) (e : ℤ) (d₀ : ℕ), c ≠ 0 ∧ ∀ d : ℕ, d₀ ≤ d → PartialLSeriesCoeff S (A.mul A') d = c * (Nat.card ka : Om) ^ d * DegreeClassIntegral N (d + e) (φ * φ')
def R2 := AllF fun ka K Om _ _ _ _ _ _ _ _ k => ∀ (sq : Om) S k' (A A' : Sat ka K Om), sq ^ 2 = Nat.card ka → k' < k → Cusp k sq (sS S) A → Cusp k' sq (sS S) A' →
  ∃ d₀, ∀ d, d₀ ≤ d → PartialLSeriesCoeff S (A.mul A') d = 0
def IsRankinSelbergRootsPoles (sq : Om) (S : ValuationSubringSet K) (A A' : Sat ka K Om) (B B' : Multiset Om) : Prop := (A.mul A'.inv).IsPartialLFunction₄ S B B' ∧ B'.Nodup ∧ (∀ b ∈ B', b ∉ B) ∧ ∀ c, sq ^ 2 * c ∈ B' ↔ ∀ V : P ka K, V.1 ∉ S → A V = A'.tw c V
def ForAllCuspidalEigensystems (Q : (ka K Om : Type) → [Field ka] → [Field K] → [Algebra ka K] → [Field Om] → ℕ → Om → Finset (P ka K) → Sat ka K Om → Prop) : Prop :=
  AllF fun ka K Om _ _ _ _ _ _ _ _ k => ∀ (sq : Om) (S : Finset (P ka K)) (A : Sat ka K Om), sq ^ 2 = Nat.card ka → S.Nonempty → Cusp k sq (sS S) A → Q ka K Om k sq S A
def R3 := ForAllCuspidalEigensystems fun _ _ _ _ _ _ _ _ sq S A => ∀ k' A', Cusp k' sq (sS S) A' → ∃ B B', IsRankinSelbergRootsPoles sq (sS S) A A' B B'
def RankinSelbergZerosPolesLocation := ForAllCuspidalEigensystems fun ka _ Om _ _ _ _ _ sq S A => ∀ k' A' (B B' : Multiset Om) (io : Om →+* ℂ), Cusp k' sq (sS S) A' → IsRankinSelbergRootsPoles sq (sS S) A A' B B' → (∀ b ∈ B, ‖io b‖ < Nat.card ka) ∧ ∀ b ∈ B', ‖io b‖ = Nat.card ka
def JacquetShalikaBound₄ := ForAllCuspidalEigensystems fun _ _ Om _ _ _ _ _ sq S A => ∀ (io : Om →+* ℂ) V, V ∉ S → ∀ a ∈ A V, ‖io a‖ < ‖io sq‖ ^ V.deg
def IsRayClassHom {G : Type} [CommGroup G] (N : B.HDiv ka K) (cl : FunctionFieldLFunctionRoots.Ide ka K →* G) : Prop := (∀ x : FunctionFieldLFunctionRoots.Ide ka K, (∃ a : Kˣ, ∀ v, x.1 v = a) → cl x = 1) ∧
  ∀ x : FunctionFieldLFunctionRoots.Ide ka K, (∀ v : P ka K, v.1.valuation (x.1 v : K) = 1) → (fun v => (x.1 v : K) - 1) ∈ PadicSections.K.RrA (-N) → cl x = 1
def IsUnramifiedIdeleClassHom {G : Type} [CommGroup G] (cl : FunctionFieldLFunctionRoots.Ide ka K →* G) : Prop := IsRayClassHom 0 cl
def tc (pi : P ka K → Kˣ) (χ : FunctionFieldLFunctionRoots.Ide ka K →* Omˣ) (A : Sat ka K Om) : Sat ka K Om := fun V => (A V).map ((χ (FunctionFieldLFunctionRoots.piE pi (Finsupp.single V 1)) : Om) * ·)
def RayCharacterTwistNoSelfTwist := ForAllCuspidalEigensystems fun ka K Om _ _ _ _ k sq S A => ∀ (pi : P ka K → Kˣ) (N : B.HDiv ka K) (χ : FunctionFieldLFunctionRoots.Ide ka K →* Omˣ), (∀ V, B.IsUnif V (pi V : K)) → Off S N → IsRayClassHom N χ → IsOfFinOrder χ →
  Cusp k sq (sS (S ∪ N.support)) (tc pi χ A) ∧ (A.IsUnramifiedTwist₂ (sS (S ∪ N.support)) (tc pi χ A) → IsUnramifiedIdeleClassHom χ)
def ExistsAuxiliaryCommGroup := AllF fun ka K Om _ _ _ _ _ _ _ _ _ => ∃ h : ℕ, ∀ (S : Finset (P ka K)) (n₀ M : ℕ), 1 ≤ n₀ → ∃ (G : Type) (_ : CommGroup G) (_ : Finite G) (N : B.HDiv ka K) (cl : FunctionFieldLFunctionRoots.Ide ka K →* G),
  Off S N ∧ IsRayClassHom N cl ∧ Nat.card {χ : G →* Omˣ // IsUnramifiedIdeleClassHom (χ.comp cl)} ≤ h ∧ M ≤ Nat.card G ∧ ∀ i : ℕ, i.Prime → i ∣ n₀ → M * Nat.card (powMonoidHom i : G →* G).range ≤ Nat.card G
def CuspidalLargePrimeEstimate := ForAllCuspidalEigensystems fun ka K Om _ _ _ _ _ _ S A => ∀ (io : Om →+* ℂ) (n₀ : ℕ) (ε : ℝ), 1 ≤ n₀ → 0 < ε → ∃ e₀, ∀ e : ℕ, e.Prime → e₀ ≤ e →
  (∑ᶠ (V : P ka K) (_ : V ∉ S ∧ V.deg ∣ n₀ * e ∧ V.deg ≠ n₀ * e), (V.deg : ℝ) * ‖io (psm (A V) (n₀ * e / V.deg))‖ ^ 2) ≤ ε * (Nat.card ka : ℝ) ^ (n₀ * e) ∧
  ∀ V, V ∉ S → V.deg = n₀ * e → (V.deg : ℝ) * ‖io (psm (A V) 1)‖ ^ 2 ≤ ε * (Nat.card ka : ℝ) ^ (n₀ * e)
def ChartPointsAndPlaces := All fun _ _ ka K _ _ _ C _ S _ _ => (∃ V : P ka K, V.1 ∈ S) ∧ ∃ pl : ClosureCoordinateTuple C → P ka K, (∀ z s, ValuationLiesOverPoint C s z → HE.below s = (pl z).1) ∧ ∀ n, 1 ≤ n → (RationalChartPoints C S n).Finite ∧
  (∀ z ∈ RationalChartPoints C S n, (pl z).1 ∉ S ∧ (pl z).deg ∣ n ∧ (Prim C n z ↔ (pl z).deg = n)) ∧ ∀ V : P ka K, V.1 ∉ S → V.deg ∣ n → {z ∈ RationalChartPoints C S n | pl z = V}.ncard = V.deg
def R0 := ForAllCuspidalEigensystems fun ka _ Om _ _ _ _ k sq S A => Cusp k sq (sS S) A.inv ∧ ∀ [CharZero Om], ∃ E : IntermediateField ℚ Om, FiniteDimensional ℚ E ∧ ∀ V, V ∉ S → IsOfFinOrder (A V).prod ∧ (∀ i, (A V).esymm i ∈ E) ∧
  (∀ a ∈ A V, IsIntegral ℤ ((Nat.card ka : Om) ^ (k * V.deg) * a) ∧ IsIntegral ℤ ((Nat.card ka : Om) ^ (k * V.deg) * a⁻¹)) ∧
  ∀ io : Om →+* ℂ, (A V).map (fun a => (starRingEnd ℂ) (io a)) = (A V).map fun a => io a⁻¹
def RankinSelbergImplication : Prop := FunctionFieldLFunctionRoots.WeilDifferentialExists → R0 → R3 → JacquetShalikaBound₄ → CuspidalLargePrimeEstimate → ChartPointsAndPlaces → RankinSelbergForAll
end PadicSections.G.FunctionFieldLanglands.B2
