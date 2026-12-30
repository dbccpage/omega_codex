import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.FamiliesModelsDefs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums

def IteratedInfiniteSetZariskiDense : Prop := ∀ (n : ℕ) (D : Set (Fin n → ℂ)), ItD n D → IsZariskiDenseSet D
def ZariskiDenseDiffZeroLocus : Prop := ∀ (n : ℕ) (D : Set (Fin n → ℂ)) (p₀ : MvPolynomial (Fin n) ℂ), IsZariskiDenseSet D → p₀ ≠ 0 → IsZariskiDenseSet {x ∈ D | MvPolynomial.eval x p₀ ≠ 0}
def St_pmul : Prop := ∀ P Q : ℂ[X], P ≠ 0 → Q ≠ 0 → (∀ z ≠ 0, P.rootMultiplicity z = Q.rootMultiplicity z) → ∃ (c : ℂ) (i i' : ℕ), c ≠ 0 ∧ P * X ^ i = C c * Q * X ^ i'
def St_ext : Prop := ∀ (n : ℕ) (A : ℕ → (Fin n → ℂ) → ℂ) (K : ℕ) (P Q : Fin n → ℂ[X]) (lam : ℂ) (D : Set (Fin n → ℂ)), lam ≠ 0 → (∀ j, P j ≠ 0) → (∀ j, Q j ≠ 0) → (∀ ν, LPf (A ν)) → D ⊆ Tor n → IsZariskiDenseSet D →
  (∀ β ∈ D, (∃ ρ : ℝ, 0 < ρ ∧ ∀ x : ℂ, ‖x‖ < ρ → Summable fun ν => A ν β * x ^ ν) ∧ ∃ c₀, GammaPolynomialIdentity lam (fun x => (x ^ K)⁻¹ * ∑' ν, A ν β * x ^ ν) P Q β c₀) →
  ∀ β ∈ Tor n, (∃ ρ : ℝ, 0 < ρ ∧ ∀ x : ℂ, ‖x‖ < ρ → Summable fun ν => A ν β * x ^ ν) → ∃ c₀, GammaPolynomialIdentity lam (fun x => (x ^ K)⁻¹ * ∑' ν, A ν β * x ^ ν) P Q β c₀
def St_pdiv : Prop := ∀ (n : ℕ) (lam : ℂ) (Γ : ℂ → ℂ) (P Q : Fin n → ℂ[X]) (PΓ QΓ : ℂ[X]) (β : Fin n → ℂ) (c₀ : ℂ) (ρ : ℝ), lam ≠ 0 → (∀ j, P j ≠ 0) → (∀ j, Q j ≠ 0) → PΓ ≠ 0 → QΓ ≠ 0 → β ∈ Tor n → 0 < ρ → (∀ x : ℂ, x ≠ 0 → ‖x‖ < ρ → QΓ.eval (lam / x) * Γ x = PΓ.eval (lam / x)) →
  GammaPolynomialIdentity lam Γ P Q β c₀ → c₀ ≠ 0 ∧ ∀ z ≠ 0, (PΓ.rootMultiplicity z⁻¹ : ℤ) - QΓ.rootMultiplicity z⁻¹ = ∑ j, (((Q j).rootMultiplicity (z / β j)⁻¹ : ℤ) - (P j).rootMultiplicity (z / β j)⁻¹)
def IdentityOfEqualOrders : Prop := ∀ (n : ℕ) (lam : ℂ) (Γ : ℂ → ℂ) (P Q : Fin n → ℂ[X]) (PΓ QΓ : ℂ[X]) (β : Fin n → ℂ) (ρ : ℝ), lam ≠ 0 → (∀ j, P j ≠ 0) → (∀ j, Q j ≠ 0) → PΓ ≠ 0 → QΓ ≠ 0 → β ∈ Tor n → 0 < ρ → (∀ x : ℂ, x ≠ 0 → ‖x‖ < ρ → QΓ.eval (lam / x) * Γ x = PΓ.eval (lam / x)) →
  (∀ z ≠ 0, (PΓ.rootMultiplicity z⁻¹ : ℤ) - QΓ.rootMultiplicity z⁻¹ = ∑ j, (((Q j).rootMultiplicity (z / β j)⁻¹ : ℤ) - (P j).rootMultiplicity (z / β j)⁻¹)) → ∃ c₀, GammaPolynomialIdentity lam Γ P Q β c₀
def St_triv : Prop := ∀ (k : Type) [Field k] [NumberField k], ∃ f : Form k, f.n = 1 ∧ (∀ u, Sat u f.φ {1}) ∧ ∀ v, HasIwahoriExponents v f [1]
def ExistsUnramifiedOutsideSuperset : Prop := ∀ (k : Type) [Field k] [NumberField k] (S₀ : Finset (Pl k)), ∃ (S : Finset (Pl k)) (c : k), S₀ ⊆ S ∧ IsUnramifiedCharacterOff c (S : Set (Pl k)) ∧ IsUnramifiedCharacterOff (-c) (S : Set (Pl k))
def UniformWhittakerSupportBound : Prop := ∀ (k : Type) [Field k] [NumberField k] (u : Pl k) (n : ℕ) (c : k) ϖ (t : u.adicCompletion k), c ≠ 0 → Unif u ϖ → t ≠ 0 → ∃ C : ℤ, ∀ w, IsLocalWhittakerType u c w → IsCongruenceRightInvariant u t w →
  ∀ (l : Fin n → ℤ), ∀ κ ∈ KO u n, w (dg (fun j => ϖ ^ l j) * κ) ≠ 0 → ∀ i j : Fin n, i.val + 1 = j.val → -C ≤ l i - l j
def St_Lsf : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (u : Pl k) (m : ℕ) (c : k) ϖ (t : u.adicCompletion k), c ≠ 0 → 0 < m → Unif u ϖ → t ≠ 0 → ∃ K : ℕ, ∀ (w : GL (Fin (m + 1)) (u.adicCompletion k) → ℂ) (w' : GL (Fin m) (u.adicCompletion k) → ℂ),
  IsLocalWhittakerType u c w → IsCongruenceRightInvariant u t w → Mgl u w → IsLocalWhittakerType u (-c) w' → IsCongruenceRightInvariant u t w' → Mgl u w' → ∃ ρ : ℝ, 0 < ρ ∧ ∀ x : ℂ, ‖x‖ < ρ → Summable (fun ν : ℕ => Lc u ϖ (fun h => w (up m.le_succ h) * w' h * 1) ((ν : ℤ) - K) * x ^ ν) ∧
    (x ≠ 0 → LocalPairPowerSeries u ϖ w w' (fun _ => 1) x = (x ^ K)⁻¹ * ∑' ν : ℕ, Lc u ϖ (fun h => w (up m.le_succ h) * w' h * 1) ((ν : ℤ) - K) * x ^ ν)
def LaurentCoefficientsWhittakerType : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (u : Pl k) (m : ℕ) (c : k) ϖ (t : u.adicCompletion k) (F : (Fin (m + 1) → ℂ) → GL (Fin (m + 1)) (u.adicCompletion k) → ℂ) (w' : GL (Fin m) (u.adicCompletion k) → ℂ), c ≠ 0 → 0 < m → Unif u ϖ → t ≠ 0 →
  (∀ β ∈ Tor (m + 1), IsLocalWhittakerType u c (F β) ∧ IsCongruenceRightInvariant u t (F β)) → (∀ g, LPf fun β => F β g) → IsCongruenceRightInvariant u t w' → ∀ j, LPf fun β => Lc u ϖ (fun h => F β (up m.le_succ h) * w' h * 1) j

end GeneralLinearForms.GammaMultiplicativity
