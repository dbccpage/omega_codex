import Gln.AutomorphicForms.GeneralLinear.WhittakerRays.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.EisensteinSums
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

def MirabolicCoefficientProperties : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (c : k) (Φ : G k n → ℂ) (j : ℕ), Continuous Φ → IsInvariantRationalUnipotentFromRow j Φ → ∀ p ≤ j,
  Continuous (co c p Φ) ∧ IsInvariantRationalUnipotentFromRow p (co c p Φ) ∧ (∀ y g, IsUnipotentTrivialColumns₂ (p + 1) y → co c p Φ (y * g) = psi (algebraMap k _ c * sup p y) * co c p Φ g) ∧
  ∀ (h : p < n) (a : GL (Fin p) k) g, 0 < p → avg (fun x : Fin p → Ad k => co c p Φ (col p x * g) *
    conj (psi (algebraMap k _ c * (ra (lastRow₄ a) ⬝ᵥ x)))) = co c (p - 1) Φ (rat (up h.le a) * g)
def St_exp1 : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (c : k) (Φ : G k n → ℂ) (j p : ℕ) (h : p < n) (g : G k n), c ≠ 0 → Continuous Φ →
  IsInvariantRationalUnipotentFromRow j Φ → 0 < p → p ≤ j → avg (fun x : Fin p → Ad k => co c p Φ (col p x * g)) = 0 →
  Summable (fun ξ : NonzeroVector k p => ‖co c (p - 1) Φ (rat (up h.le (rep ξ.1)) * g)‖) →
  HasSum (fun ξ : NonzeroVector k p => co c (p - 1) Φ (rat (up h.le (rep ξ.1)) * g)) (co c p Φ g)
def UnipotentCosetSumConverges : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (c : k) (A : G k m → ℂ), IsGaugeDominated A → IsUnipotentEquivariant₃ c A → ∀ h, Summable fun γ : RationalUnipotentCosets k m => ‖A (rat γ.out * h)‖
def UnipotentCosetRowBijection : Prop := ∀ (k : Type) [Field k] [NumberField k] (p : ℕ), ∃ e : NonzeroVector k (p + 1) × RationalUnipotentCosets k p ≃ RationalUnipotentCosets k (p + 1), ∀ ξ γ, ∃ u : GL (Fin (p + 1)) k, Uni u ∧
  (e (ξ, γ)).out = u * up p.le_succ γ.out * rep ξ.1

section
variable {k : Type} [Field k] [NumberField k] {n : ℕ}
def IsRowCongruentToBasisVector (S : Finset (Pl k)) (M : (Ad k)ˣ) (l : ℕ) (g : G k n) : Prop := ∀ v ∈ S, ∀ a b : Fin n, a.val = l → b.val ≤ l →
  ‖(gv v g).val a b - (if a = b then 1 else 0)‖ ≤ ‖pv v M.val‖
structure UnipotentCutoffData (c : k) (S : Finset (Pl k)) (M₀ : (Ad k)ˣ) (l₀ l : ℕ) (μ : G k n →₀ ℂ) (M : (Ad k)ˣ) (U : Set (G k n)) : Prop where
  md : IsModulus₂ S M
  le : ∀ v, ‖pv v M.val‖ ≤ ‖pv v M₀.val‖
  lt : ∀ v ∈ S, ‖pv v M.val‖ < 1
  supp : ∀ y ∈ μ.support, IsTrivialOffPlaces S y ∧ Uni y
  near : ∀ η ∈ U, Near S 0 M₀ η ∧ ∀ a b : Fin n, l ≤ a.val ∨ l ≤ b.val → η.val a b = if a = b then 1 else 0
  dec : ∀ η, Near S 0 M η → IsUnipotentFromRow l η → ∃ b, ∃ η' ∈ U, IsUnipotentFromRow l₀ b ∧ Near S 0 M₀ b ∧ η = b * η'
  lev : ∀ Λ : G k n → ℂ, Lev S M₀ Λ → Lev S M (act μ Λ)
  zero : ∀ (Λ : G k n → ℂ) g x p, Lev S M₀ Λ → IsTrivialOffPlaces S g → IsUnipotentFromRow l g → Ofs S x → l₀ < p → p ≤ l → IsPartialWhittakerType c S p Λ → act μ Λ (g * x) = 0
  val : ∀ (Λ : G k n → ℂ) g x, Lev S M₀ Λ → IsTrivialOffPlaces S g → IsUnipotentFromRow l g → Ofs S x → IsPartialWhittakerType c S 0 Λ →
    (∀ b, ∀ η ∈ U, IsUnipotentFromRow l₀ b → g = b * η → act μ Λ (g * x) = Λ (b * x)) ∧ ((∀ b, ∀ η ∈ U, IsUnipotentFromRow l₀ b → g ≠ b * η) → act μ Λ (g * x) = 0)
end
def CutoffSingleStep : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (c : k) (S : Finset (Pl k)) (M : (Ad k)ˣ) (l : ℕ), c ≠ 0 → l + 1 < n → S.Nonempty → IsModulus₂ S M →
  (∀ v ∈ S, ‖pv v M.val‖ < 1) → ∃ (ν : G k n →₀ ℂ) (M' : (Ad k)ˣ), IsModulus₂ S M' ∧ (∀ v, ‖pv v M'.val‖ ≤ ‖pv v M.val‖) ∧
   (∀ y ∈ ν.support, IsTrivialOffPlaces S y ∧ ∃ x, y = RankinSelbergDefinitions.col (l + 1) x) ∧ ∀ F : G k n → ℂ, Lev S M F → Lev S M' (act ν F) ∧
   ∀ g x, IsTrivialOffPlaces S g → IsUnipotentFromRow (l + 1) g → Ofs S x → (IsPartialWhittakerType c S (l + 1) F → act ν F (g * x) = 0) ∧
     ∀ p ≤ l, IsPartialWhittakerType c S p F → act ν F (g * x) = if IsRowCongruentToBasisVector S M l g then F (g * x) else 0
def CutoffDataInductionStep : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (c : k) (S : Finset (Pl k)) (M₀ : (Ad k)ˣ) (l₀ l : ℕ) μ M (U : Set (G k n)), c ≠ 0 → l₀ ≤ l → l + 1 < n →
  S.Nonempty → UnipotentCutoffData c S M₀ l₀ l μ M U → ∃ μ' M' U', UnipotentCutoffData (n := n) c S M₀ l₀ (l + 1) μ' M' U'

end GeneralLinearForms.EisensteinSums
