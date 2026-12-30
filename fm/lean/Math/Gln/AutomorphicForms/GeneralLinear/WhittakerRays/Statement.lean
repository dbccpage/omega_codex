import Gln.AutomorphicForms.GeneralLinear.WhittakerRays.Defs
import Gln.AutomorphicForms.GeneralLinear.Background.TrivialFieldClass

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.WhittakerRays
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet

def LevelVectorsFiniteDimensional : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (f : Form k) φ (S : Finset (Pl k)) M, InCuspidalClass f φ →
  FiniteDimensional ℂ (Submodule.span ℂ {ψ | ψ ∈ spn S φ ∧ Lev S M ψ})
def LevelAnnihilatorDependsOnClass : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k) φ ψ M (μ : G k f.n →₀ ℂ), InCuspidalClass f φ → InCuspidalClass f ψ → (∀ y ∈ μ.support, IsTrivialOffPlaces {v} y) →
  (∀ F, Lev {v} M F → Lev {v} M (act μ F)) → (∀ φ' ∈ spn {v} φ, Lev {v} M φ' → act μ φ' = 0) → Lev {v} M ψ → act μ ψ = 0

def RayIndependentOfCharacter : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (c : k) f α, c ≠ 0 → (ClassHasWhittakerRay v c f α ↔ Ray v f α)
def St_pole : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (f : Form k) φ α, α ≠ 0 → ¬ Ray v f α → InCuspidalClass f φ →
  ∀ Ψ ∈ TsF (v.adicCompletion k) f.n, ∃ (l : ℂ[X]) (N : ℕ) (E : Fin N → ℂ → ℂ) (e : Fin N → G k f.n → ℂ) (σ : ℝ), l.eval α⁻¹ ≠ 0 ∧
    (∀ r, Differentiable ℂ (E r) ∧ e r ∈ spn {v} φ) ∧ ∀ s : ℂ, σ < s.re → ∀ g, l.eval (qs v s) * LocalGodementJacquetZeta μ (finitePlaceEmbedding v) Ψ φ s g = ∑ r, E r s * e r g
def St_sph : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k) b, Eigen f → Sat v f.φ b → ∀ z ∈ b, Ray v f z
def St_cut : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (c : k) (S : Finset (Pl k)) (M₀ : (Ad k)ˣ) (l₀ l : ℕ), c ≠ 0 → l₀ ≤ l → l < n → S.Nonempty → IsModulus₂ S M₀ →
  ∃ (μ : G k n →₀ ℂ) (M : (Ad k)ˣ) (U : Set (G k n)), IsModulus₂ S M ∧ (∀ y ∈ μ.support, IsTrivialOffPlaces S y ∧ Uni y) ∧ (∀ η ∈ U, Near S 0 M₀ η) ∧
   (∀ η, Near S 0 M η → IsUnipotentFromRow l η → ∃ b, ∃ η' ∈ U, IsUnipotentFromRow l₀ b ∧ Near S 0 M₀ b ∧ η = b * η') ∧ ∀ Λ : G k n → ℂ, Lev S M₀ Λ → Lev S M (act μ Λ) ∧
   ∀ g x, IsTrivialOffPlaces S g → IsUnipotentFromRow l g → Ofs S x → (∀ p, l₀ < p → p ≤ l → IsPartialWhittakerType c S p Λ → act μ Λ (g * x) = 0) ∧ (IsPartialWhittakerType c S 0 Λ →
    (∀ b, ∀ η ∈ U, IsUnipotentFromRow l₀ b → g = b * η → act μ Λ (g * x) = Λ (b * x)) ∧ ((∀ b, ∀ η ∈ U, IsUnipotentFromRow l₀ b → g ≠ b * η) → act μ Λ (g * x) = 0))
def St_nf : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (n : ℕ) (c : k) (M : (Ad k)ˣ) ϖ, IsUnramifiedCharacterOff c {v}ᶜ → Unif v ϖ → 0 < n → ∃ μ : G k (n + 1) →₀ ℂ, (∀ y ∈ μ.support, IsTrivialOffPlaces {v} y ∧ IsUnipotentFromRow n y) ∧
  ∀ (Φ : G k (n + 1) → ℂ) (α : ℂ), Continuous Φ → IsInvariantRationalUnipotentFromRow n Φ → Lev {v} M Φ →
  (∀ κ ∈ KO v n, ∀ g, act μ Φ (g * up n.le_succ (finitePlaceEmbedding v κ)) = act μ Φ g) ∧ ∀ y, gv v y = 1 → IsWhittakerRayAt v c Φ α y → ∀ l : Fin n → ℤ,
   co c 0 (act μ Φ) (y * up n.le_succ (finitePlaceEmbedding v (dg fun i => ϖ ^ l i))) =
     if 0 ≤ l ∧ ∀ i, i.val ≠ 0 → l i = 0 then (α / √(q v) ^ n) ^ (∑ i, l i) * co c 0 Φ y else 0

def St_half : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k) α, Ray v f α → ht v α < 1 / 2

def FunctionForSumOfSystems : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (i l : ℕ) (c : k) (S : Finset (Pl k)) a b (Φ : G k i → ℂ) (Φ' : G k l → ℂ), S.Nonempty → IsUnramifiedCharacterOff c S → AA c S a Φ → AA c S b Φ' →
  ∃ Θ : G k (i + l) → ℂ, AA c S (a + b) Θ
def St_expand : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (c : k) (Y : Set (G k (m + 1))) (Φ : G k (m + 1) → ℂ), c ≠ 0 →
  (∀ y g, IsUnipotentFromRow m y → g ∈ Y → y * g ∈ Y) → Continuous Φ → IsInvariantRationalUnipotentFromRow m Φ → ColumnMeansVanishOn c Y Φ → ∀ g ∈ Y, IsGaugeDominated (fun h => co c 0 Φ (up m.le_succ h * g)) →
    Φ g = sumOverUnipotentCosets (fun h => co c 0 Φ (up m.le_succ h * g)) 1

def St_ml1 : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (v : Pl k), (∀ S : Finset (Pl k), LevelPlaces S → ProductsExactOff S) → 1 < Module.finrank ℚ k → ∀ (m : ℕ) (a : Sys k) (S : Finset (Pl k)) (l E : ℝ) (α : ℂ), 2 ≤ m →
  (∀ S' ⊇ S, ∀ c, IsUnramifiedCharacterOff c S' → ∃ Φ : G k (m + 1) → ℂ, AA c S' a Φ) → (∀ u ∉ S, ∀ z ∈ a u, ‖z‖ ≤ q u ^ l) → 0 ≤ l → 0 ≤ E → Rb k E → l + E < ht v α →
  Nzr v a m α → Lead v (m + 1) a α
def St_endR : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (v : Pl k) (Y : RealIsobaricSum k) (a : Sys k) (α : ℂ), α ≠ 0 → (∀ᶠ u in cofinite, Y.HasIsobaricSatakeParameters u (a u)) → Lead v Y.rank a α →
  ∃ i, Ray v (Y.f i) (α * (q v ^ Y.x i : ℝ))

def St_o0 : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k), Eigen f → ∃ o, HasRationalZetaIntegral v f o
def St_o1 : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k) o, Eigen f → HasRationalZetaIntegral v f o → ∀ z ≠ 0, (0 < o z ↔ Ray v f z) ∧ (o z < 0 → 1 / 2 < ht v z)
def St_o2 : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (f : Form k) o, HasRationalZetaIntegral v f o → ∀ A : Multiset ℂ, (∀ z ≠ 0, o z ≤ A.count z) →
  ∀ φ, InCuspidalClass f φ → ∀ Ψ ∈ TsF (v.adicCompletion k) f.n, Ent μ (finitePlaceEmbedding v) Ψ φ fun s => eulerFactorPolynomial A (qs v s)
def St_o3 : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k) o (α : List ℂ), HasRationalZetaIntegral v f o → HasIwahoriExponents v f α → ∀ z ≠ 0, o z = (α.count z : ℤ) - α.count (z / q v)
def St_o4 : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k) o, HasRationalZetaIntegral v f o → Eigen f → ∃ (α : List ℂ) (p : Multiset ℂ), (0 : ℂ) ∉ α ∧ (0 : ℂ) ∉ p ∧ α.length ≤ f.n ∧
  (α.length = f.n → HasIwahoriExponents v f α) ∧ ∀ z ≠ 0, o z = (α.count z : ℤ) - α.count (z / q v) - p.count z
def St_mul : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (c d : Form k) (W : RealIsobaricSum k) (β : List ℂ) o (o' : Fin W.r → ℂ → ℤ), IsWeakProduct c d W → HasIwahoriExponents v d β → HasRationalZetaIntegral v c o → (∀ i, HasRationalZetaIntegral v (W.f i) (o' i)) →
  ∀ z ≠ 0, ∑ i, o' i (z * (q v ^ W.x i : ℝ)) = (β.map fun b => o (z / b)).sum

def TotallyRealWhittakerExponentBound : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (v : Pl k), (∀ S : Finset (Pl k), LevelPlaces S → ProductsExactOff S) → 1 < Module.finrank ℚ k →
  ∀ (f : Form k) (δ : ℝ) α, Bdd f δ → Ray v f α → ht v α ≤ δ
def IwahoriExponentsMultiply : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] (v : Pl k), WeakProductExponents v

end GeneralLinearForms.WhittakerRays
