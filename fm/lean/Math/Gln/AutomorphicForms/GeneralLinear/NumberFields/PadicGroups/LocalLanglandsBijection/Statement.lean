import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodField.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.Steps

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate TensorProduct Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Cuspidal (Eff Irred)

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m m' : ℕ}

variable (v n) in
structure Adm : Type 1 where
  V : Type
  [group : AddCommGroup V]
  [module : Module ℂ V]
  ρ : Representation ℂ (GLv v n) V
  adm : IsAdmissible ρ
attribute [instance] Adm.group Adm.module
variable (v n) in
structure Irr extends Adm v n where
  pos : 0 < n
  irr : ρ.IsIrreducible
def absPow (s : ℂ) (z : (kv v)ˣ) : ℂ := exp (s * Real.log ‖z.val‖)
def diagPow (ϖ : (kv v)ˣ) (l : Fin n → ℤ) : GLv v n := dg fun i => ϖ ^ l i
def Blocks (h : m + m' = n) (g : GLv v n) (a : GLv v m) (b : GLv v m') : Prop :=
  ∃ x, g.val.submatrix (Fin.cast h ∘ finSumFinEquiv) (Fin.cast h ∘ finSumFinEquiv) = fromBlocks a.val x 0 b.val
def levi (τ : Irr v m) (τ' : Irr v m') (a : GLv v m) (b : GLv v m') : Module.End ℂ (τ.V ⊗[ℂ] τ'.V) :=
  ((√(‖a.val.det‖ ^ m' / ‖b.val.det‖ ^ m) : ℝ) : ℂ) • TensorProduct.map (τ.ρ a) (τ'.ρ b)
def Adm.IsJacquet (π : Adm v n) (h : m + m' = n) (τ : Irr v m) (τ' : Irr v m') (ℓ : π.V →ₗ[ℂ] τ.V ⊗[ℂ] τ'.V) : Prop :=
  ∀ g a b x, Blocks h g a b → ℓ (π.ρ g x) = levi τ τ' a b (ℓ x)
namespace Irr
variable (π π' : Irr v n)
def Iso : Prop := Nonempty (π.ρ.Equiv π'.ρ)
def Twist (χ : (kv v)ˣ → ℂ) : Prop := ∃ e : π.V ≃ₗ[ℂ] π'.V, ∀ g x, π'.ρ g (e x) = χ (GeneralLinearGroup.det g) • e (π.ρ g x)
def Embeds (h : m + m' = n) (τ : Irr v m) (τ' : Irr v m') : Prop := ∃ ℓ ≠ 0, π.IsJacquet h τ τ' ℓ
def Tempered : Prop := ∀ ϖ, Unif v ϖ → ∀ c ∈ coeffs π.ρ, ∀ σ > (0 : ℝ), ∃ C, ∀ l, Antitone l → ‖c (diagPow ϖ l)‖ ≤ C * q v ^ (σ * ∑ i, |(l i : ℝ)| - twoRhoPairing l / 2)
def Discrete : Prop := π.Tempered ∧ ∀ ϖ, Unif v ϖ → ∀ c ∈ coeffs π.ρ,
  Summable fun l : {l : Fin n → ℤ // Antitone l ∧ l ⟨0, π.pos⟩ = 0} => q v ^ twoRhoPairing l.1 * ‖c (diagPow ϖ l.1)‖ ^ 2
def Supercuspidal : Prop := ∀ c ∈ coeffs π.ρ, ∃ Ω, IsCompact Ω ∧ ∀ g, c g ≠ 0 → ∃ z, blockScalarDiagonal n z * g ∈ Ω
def Global (γ : Sys K) : Prop := ∃ φ hφ i, IsComponent (⟨n, π.pos, φ, hφ⟩ : Form K) π.ρ i ∧ γ = FunctorialLifts₂.sat ⟨n, π.pos, φ, hφ⟩
end Irr

variable {p : Nat.Primes} {t : K →+* PadicAlgCl p}
def IsParameter (n : ℕ) (φ : CompletionLanglandsSubgroup t → ℂ) : Prop := ∃ r : CompletionLanglandsSubgroup t →* Matrix (Fin n) (Fin n) ℂ, Continuous r ∧ ∀ g, (r g).trace = φ g
def nu (s : ℂ) (g : CompletionLanglandsSubgroup t) : ℂ := exp (-s * WeilGroup.deg g.1.1 * Real.log (p : ℕ))
def Slopes (φ : CompletionLanglandsSubgroup t → ℂ) (S : Set ℝ) : Prop := ∃ a : ℝ →₀ (CompletionLanglandsSubgroup t → ℂ), ↑a.support ⊆ S ∧ (∀ x, Eff (a x)) ∧ φ = a.sum fun x θ => nu x * θ
def NoMonodromy (φ : CompletionLanglandsSubgroup t → ℂ) : Prop := ∀ g g' : CompletionLanglandsSubgroup t, g.1.1 = g'.1.1 → φ g = φ g'
variable (v) in
def Roots (φ : CompletionLanglandsSubgroup t → ℂ) (β : Multiset ℂ) : Prop := HasArtinLFactor t v (Function.extend Subtype.val φ 0) β
variable (t) in
def degreeZero : Set (CompletionLanglandsSubgroup t) := {g | WeilGroup.deg g.1.1 = 0}

variable (v t) in
abbrev Map : Type 1 := ∀ {n : ℕ}, Irr v n → CompletionLanglandsSubgroup t → ℂ
structure IsBijection (par : Map v t) : Prop where
  parameter {n : ℕ} (π : Irr v n) : IsParameter n (par π)
  injective {n : ℕ} (π π' : Irr v n) : par π = par π' ↔ π.Iso π'
  surjective {n : ℕ} φ : 0 < n → IsParameter n φ → ∃ π : Irr v n, par π = φ
  tempered {n : ℕ} (π : Irr v n) : π.Tempered ↔ Eff (par π)
  discrete {n : ℕ} (π : Irr v n) : π.Discrete ↔ Irred (par π)
  supercuspidal {n : ℕ} (π : Irr v n) : π.Supercuspidal ↔ NoMonodromy (par π) ∧ ∃ x : ℝ, Irred (nu x * par π)
  twist {n : ℕ} (π π' : Irr v n) s : π.Twist π' (absPow s) → par π' = nu s * par π
  sum {n m m' : ℕ} (h : m + m' = n) (π : Irr v n) (τ : Irr v m) (τ' : Irr v m') : τ.Tempered → τ'.Tempered → (π.Embeds h τ τ' ↔ par π = par τ + par τ')
  langlands {n m m' : ℕ} (h : m + m' = n) (π : Irr v n) (τ : Irr v m) (τ' : Irr v m') (x : ℝ) : Slopes (par τ) {x} → Slopes (par τ') (Set.Ioi x) →
    (π.Embeds h τ τ' ↔ par π = par τ + par τ')
  pairs {n m : ℕ} (le : m ≤ n) (π : Irr v n) (π' : Irr v m) μ ψ ϖ : IsStandard μ ψ → Unif v ϖ → π.Tempered → π'.Tempered → ∃ (β : Multiset ℂ) (w : ℂ) (a : ℕ), Roots v (par π * par π') β ∧ ‖w‖ = 1 ∧
    Pairs.HasFactors μ ψ ϖ le (Pairs.rankinSelbergData (Pairs.whittakerModel π.ρ ψ) (Pairs.whittakerModel π'.ρ ψ⁻¹)) β fun s => w * ((q v ^ a : ℝ) : ℂ) ^ (1 / 2 - s)
structure IsGlobal (R : Family) (par : Map v t) : Prop where
  compatible {n : ℕ} (π : Irr v n) γ : π.Global γ → par π = fun g : CompletionLanglandsSubgroup t => R t γ g
  discrete {n : ℕ} (π : Irr v n) : π.Discrete → ∃ γ, π.Global γ
  dense {n : ℕ} (π : Irr v n) : π.Tempered → ∀ U ∈ 𝓝 (par π), ∃ (π' : Irr v n) (γ : Sys K), π'.Global γ ∧ par π' ∈ U ∧ (degreeZero t).EqOn (par π') (par π)

def Result : Prop := ∀ (K : Type) [Field K] [NumberField K] (R : Family), GoodFieldModel.GoodField K → GoodFieldModel.IsRecAt K R →
  ∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p) v, PlaceOf t v → ∃ par : Map v t, IsBijection par ∧ IsGlobal R par
def EveryField : Prop := ∀ (p : Nat.Primes) (F : IntermediateField ℚ_[p] (PadicAlgCl p)), FiniteDimensional ℚ_[p] F →
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (v : Pl K) (ι : kv v →+* PadicAlgCl p), Topology.IsEmbedding ι ∧ Set.range ι = F ∧ PlaceOf (ι.comp (algebraMap K (kv v))) v ∧
    ∃ (N : Type) (_ : Field N) (_ : NumberField N) (_ : Algebra K N), IsGalois ℚ N ∧ Group.IsSolvable Gal(N/ℚ)

end GeneralLinearForms.LocalBijection
