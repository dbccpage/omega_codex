import Gln.AutomorphicForms.GeneralLinear.Background.FinitePlaceExponents
import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.RankInduction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.WhittakerRays
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

def InCuspidalClass (f : Form k) (φ : G k f.n → ℂ) : Prop :=
  ∃ h : IsCuspForm φ, Same f ⟨f.n, f.pos, φ, h⟩ ∧ ∃ M, IsModulus₂ Set.univ M ∧ Lev Set.univ M φ
def act {H : Type} [Group H] (μ : H →₀ ℂ) (φ : H → ℂ) (g : H) : ℂ := μ.sum fun y c => c * φ (g * y)
def spn (S : Finset (Pl k)) (φ : G k n → ℂ) : Submodule ℂ (G k n → ℂ) := Submodule.span ℂ {ψ | ∃ y, IsTrivialOffPlaces S y ∧ ψ = fun g => φ (g * y)}
def IsUnramifiedCharacterOff (c : k) (S : Set (Pl k)) : Prop := c ≠ 0 ∧ ∀ D, IsDif D → ∀ u ∉ S, ‖pv u (algebraMap k _ c)‖ = ‖pv u D.val‖
def Ofs (S : Finset (Pl k)) (x : G k n) : Prop := ∀ u ∈ S, gv u x = 1
def IsPartialWhittakerType (c : k) (S : Finset (Pl k)) (p : ℕ) (Λ : G k n → ℂ) : Prop :=
  ∀ y g, IsUnipotentTrivialColumns₂ p y → IsTrivialOffPlaces S y → Λ (y * g) = psi (algebraMap k _ c * sup p y) * Λ g

section
variable [AdeleTopologyProperties k] (v : Pl k)
def IsWhittakerRayAt (c : k) (Φ : G k n → ℂ) (α : ℂ) (y : G k n) : Prop :=
  ∀ (t : (v.adicCompletion k)ˣ) (j : ℕ), Valued.v t.val = WithZero.exp (-(j : ℤ)) →
    co c 0 Φ (y * finitePlaceEmbedding v (blockScalarDiagonal 1 t)) * √(q v) ^ (j * (n - 1)) = α ^ j * co c 0 Φ y
def ClassHasWhittakerRay (c : k) (f : Form k) (α : ℂ) : Prop := α ≠ 0 ∧ ∃ φ, InCuspidalClass f φ ∧ (∀ y, gv v y = 1 → IsWhittakerRayAt v c φ α y) ∧ ∃ y, gv v y = 1 ∧ co c 0 φ y ≠ 0
def Ray (f : Form k) (α : ℂ) : Prop := ClassHasWhittakerRay v 1 f α
structure AA (c : k) (S : Finset (Pl k)) (a : Sys k) (Φ : G k n → ℂ) : Prop where
  mg : ∃ r, HasModerateGrowthOfOrder r Φ
  inv : IsInvariantRationalUnipotentFromRow n Φ
  cen : ∀ z, ∃ w : ℂ, ∀ g, Φ (blockScalarDiagonal n z * g) = w * Φ g
  lev : ∃ M, IsModulus₂ S M ∧ Lev Set.univ M Φ
  sat : ∀ u ∉ S, Sat u Φ (a u) ∧ (0 : ℂ) ∉ a u
  one : co c 0 Φ 1 ≠ 0
def ColumnMeansVanishOn (c : k) (Y : Set (G k (m + 1))) (Φ : G k (m + 1) → ℂ) : Prop :=
  ∀ p, 0 < p → p ≤ m → ∀ g ∈ Y, avg (fun x : Fin p → Ad k => co c p Φ (col p x * g)) = 0
def Rb (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (E : ℝ) : Prop := ∀ (f : Form k) (u : Pl k) (α : ℂ), f.IsTemperedAtAlmostAllPlaces → Ray u f α → ht u α ≤ E
def Nzr (a : Sys k) (m : ℕ) (α : ℂ) : Prop := ∀ (τ : Form k) (S' : Finset (Pl k)) (b : Sys k), τ.n = m → τ.IsTemperedAtAlmostAllPlaces → LevelPlaces S' → v ∉ S' → Par τ S' b →
  (b v).Nodup → ∀ S₁ : Finset (Pl k), ∃ S ⊇ S₁, ∃ (H : ℂ → ℂ) (π : ℂ[X]), DifferentiableOn ℂ H {s | 0 < s.re} ∧
    IsEuler S (fun w => eulerFactorPolynomial (ten (a w) (b w))) (fun s => H s / π.eval s) ∧ ∀ s : ℂ, ∀ β ∈ b v, α * β * qs v s = 1 → π.eval s ≠ 0 ∧ H s = 0
def Lead (n : ℕ) (a : Sys k) (α : ℂ) : Prop := ∀ (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure],
  ∃ (S : Finset (Pl k)) (Φ : G k n → ℂ) (r : ℕ) (M : (Ad k)ˣ) (σ : ℝ), ∃ Ψ ∈ TsF (v.adicCompletion k) n, Φ ≠ 0 ∧ HasModerateGrowthOfOrder r Φ ∧ IsInvariantRationalUnipotentFromRow n Φ ∧ Lev {v} M Φ ∧
    (∀ u ∉ S, Sat u Φ (a u)) ∧ ∀ s : ℂ, σ < s.re → ∀ g, (1 - α * qs v s) * LocalGodementJacquetZeta μ (finitePlaceEmbedding v) Ψ Φ s g = Φ g
def TruncatedTraceCharacter₂ (n : ℕ) (R : ℝ) : Mx n (v.adicCompletion k) → ℂ := fun x => if ‖x‖ ≤ R then psi (ev v (of x).trace) else 0
def HasRationalZetaIntegral (f : Form k) (o : ℂ → ℤ) : Prop := ∀ (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure], ∃ P Q : ℂ[X], P ≠ 0 ∧ Q ≠ 0 ∧
  (∀ z ≠ 0, o z = (Q.rootMultiplicity z⁻¹ : ℤ) - P.rootMultiplicity z⁻¹) ∧ ∀ φ, InCuspidalClass f φ → ∀ᶠ R : ℝ in atTop, ∃ σ : ℝ,
    ∀ s : ℂ, σ < s.re → ∀ g, Q.eval (qs v s) * LocalGodementJacquetZeta μ (finitePlaceEmbedding v) (TruncatedTraceCharacter₂ v f.n R) φ s g = P.eval (qs v s) * φ g
end

end GeneralLinearForms.WhittakerRays
