import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.RankinSelberg
import Gln.AnabelianGeometry.Foundations.Statements.UnramifiedCorrespondence.PointsAndPlaces
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
def HoweMeanOnPartOfBadSet := AllF fun ka K Om _ _ _ _ _ K0 om ψ k => ∀ (sq : Om) (pi : P ka K → Kˣ) (S S' : Finset (P ka K)) (A : Sat ka K Om) (φ : Fam ka K (k + 1) → Om),
  (∀ V, B.IsUnif V (pi V : K)) → (∀ z ∈ S, K0 z = 0) → S ⊆ S' → Eig sq (sS S') φ A → ∃ m₀, ∀ m, m₀ ≤ m → ∃ φ', Eig sq (sS S') φ' A ∧
    HoweAt om ψ pi S m φ' ∧ φ' ∈ Submodule.span Om {f | ∃ h : Fam ka K (k + 1), IsSupportedOnPlaces₂ S h ∧ f = fun g => φ (g * h)}
def Irr1 := AllF fun ka K Om _ _ _ _ _ _ _ _ k => ∀ (sq : Om) (S : Finset (P ka K)) (v : P ka K) (A : Sat ka K Om) t χ (φ φ' : Fam ka K (k + 1) → Om), sq ^ 2 = Nat.card ka → v ∉ S →
  Eig sq (sS (insert v S)) φ A → Eig sq (sS (insert v S)) φ' A.inv → ScT False v t χ φ → ScT False v t χ⁻¹ φ' →
  ∃ (h : Fam ka K (k + 1)) (N : _) (e : ℕ), IsSupportedOnPlaces₂ S h ∧ HasPeriodicDegreeIntegrals N e (fun g => φ (g * h) * φ' g) ∧ ∑ d ∈ Finset.range e, DegreeClassIntegral N d (fun g => φ (g * h) * φ' g) ≠ 0
def LevelOffBadSetForLocalGroups := AllF fun ka K Om _ _ _ _ _ _ _ _ k => ∀ (pi : P ka K → Kˣ) (S : Finset (P ka K)) (N : B.HDiv ka K) (H : P ka K → Subgroup (GL (Fin (k + 1)) K)), (∀ V, B.IsUnif V (pi V : K)) → 0 ≤ N →
  (∀ z ∈ S, (∀ h, Cong z (N z) h → h ∈ H z) ∧ ∃ b : K, b ≠ 0 ∧ ∀ h ∈ H z, ∀ i j, b * h.val i j ∈ z.1) → ∃ c : ℚ, 0 < c ∧ ∀ d (F : Fam ka K (k + 1) → Om), IsLeftRightInvariantOfLevel ⊥ N F →
    (∀ n g : Fam ka K (k + 1), Up n → IsAdelicFamily g → F (n * g) = F g) → (∀ g, IsAdelicFamily g → ∀ z ∈ S, (F g ≠ 0 → ∃ n, ∃ h ∈ H z, Lo.Up n ∧ g z = n * h) ∧ ∀ h ∈ H z, F (g * Pi.mulSingle z h) = F g) →
    {a | hd a (k + 1) = d ∧ ∃ h, IsInPrincipalCongruenceLevel 0 h ∧ F (tp pi a * h) ≠ 0}.Finite → TorusDivisorSum pi N d F = c * ∑ᶠ (a : Fin (k + 1) → B.HDiv ka K) (_ : (∀ i, ∀ z ∈ S, a i z = 0) ∧ hd a (k + 1) = d),
      (Nat.card ka : Om) ^ de a * DoubleCosetMass.hk (AdelicCongruenceSubgroup _ N) {h | IsInPrincipalCongruenceLevel 0 h ∧ ∀ z ∈ S, Cong z (N z) (h z)} F (tp pi a)
def WhittakerChangeOfValues := AllF fun ka K Om _ _ _ _ _ _ om ψ k => ∀ (Om' : Type) [Field Om'] (e : Om →+* Om') N (φ W : Fam ka K (k + 1) → Om), (IsCuspFormWithoutCentralCharacter N φ → IsCuspFormWithoutCentralCharacter N (e ∘ φ)) ∧ (IsFiniteOrderCuspForm N φ → IsFiniteOrderCuspForm N (e ∘ φ)) ∧
  (IsWhittakerFunction₂ om ψ φ W → IsWhittakerFunction₂ om (e.toMonoidHom.compAddChar ψ) (e ∘ φ) (e ∘ W)) ∧ (∀ d, DegreeClassIntegral N d (e ∘ φ) = e (DegreeClassIntegral N d φ)) ∧ ∀ sq V A, EigAt sq φ V A → EigAt (e sq) (e ∘ φ) V (A.map e)
def CuspidalEigensystemTwoPlaces := AllF fun ka K Om _ _ _ _ _ _ _ _ k => ∀ (sq : Om) (S : Finset (P ka K)) (A : Sat ka K Om) (v v' : P ka K), sq ^ 2 = Nat.card ka → v ≠ v' →
  Cusp k sq (sS (insert v S)) A → Cusp k sq (sS (insert v' S)) A → Cusp k sq (sS S) A
def UnipotentGroupFacts := AllF fun ka K _ _ _ _ _ _ _ om ψ k => (∀ n n' : Fam ka K (k + 1), Up n → Up n' → psN om ψ (n * n') = psN om ψ n * psN om ψ n') ∧ (∀ γ ∈ UpperUnitriangularSubgroup₂ (k + 1) K, Up (cst γ : Fam ka K _) ∧ psN om ψ (cst γ) = 1) ∧
  ∀ j, ∃ H : Subgroup (Fam ka K (k + 1)), (∀ n, n ∈ H ↔ IsUnipotentTrivialColumns₃ j n) ∧ (∀ n ∈ H, ∀ u, Up u → u * n * u⁻¹ ∈ H) ∧ ∀ (N : B.HDiv ka K) g, 0 ≤ N → IsAdelicFamily g →
    Finite (DoubleCosetMass.DoubleCosetQuotient₃ ((cG ka (UpperUnitriangularSubgroup₂ (k + 1) K)).subgroupOf H) (((AdelicCongruenceSubgroup (k + 1) N).map (MulAut.conj g).toMonoidHom).subgroupOf H))
def HoweMeanImplication : Prop := HAv → ChartPointsAndPlaces
def CuspidalClosureImplication : Prop := FunctionFieldLFunctionRoots.WeilDifferentialExists → ChartPointsAndPlaces → R0 → CuspFormTwistsAndAdjoints → G0 → C0 → CuspidalEigensystemTwoPlaces → CuspidalClosureForAll
def Orth2Of : Prop := FunctionFieldLFunctionRoots.WeilDifferentialExists → HAv → ChartPointsAndPlaces → R0 → R3 → RankinSelbergZerosPolesLocation → HOrth2
end PadicSections.G.FunctionFieldLanglands.B2
