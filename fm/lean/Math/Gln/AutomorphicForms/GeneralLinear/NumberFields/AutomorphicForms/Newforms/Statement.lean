import Gln.AutomorphicForms.GeneralLinear.LocalLevelBound.Statement
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.WhittakerGrowth
import Gln.AutomorphicForms.GeneralLinear.SphericalZetaIntegral.TamagawaSum

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Newforms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays
open GeneralLinearForms.LocalLevelBound (IsFixedByLastRowCongruence)
open GeneralLinearForms.SpinorDefinitions (kv od)

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}
def schur (β : Multiset ℂ) (l : Fin n → ℤ) : ℂ :=
  if Antitone l then (Matrix.of fun i j : Fin n => SphericalZetaIntegral.hZ β (l i - i.val + j.val)).det else 0
def Mon (m j : ℕ) : Finset (Fin m → ℕ) := (Fintype.piFinset fun _ => Finset.range (j + 1)).filter fun γ => ∑ i, γ i ≤ j
def R (v : Pl k) (x : GL (Fin n) (kv v)) (φ : G k n → ℂ) : G k n → ℂ := fun g => φ (g * finitePlaceEmbedding v x)
def Fix (v : Pl k) (l : ℕ) (φ : G k (m + 1) → ℂ) : Prop := ∀ ϖ, Unif v ϖ → IsFixedByLastRowCongruence v (ϖ.val ^ l) (finitePlaceEmbedding v) φ
def Level (𝔫 : Pl k →₀ ℕ) (φ : G k (m + 1) → ℂ) : Prop := ∀ v, Fix v (𝔫 v) φ

variable (k m) in
structure CuspEigenformOfRank where
  φ : G k (m + 1) → ℂ
  cusp : IsCuspForm φ
  eigen : Eigen ⟨m + 1, m.succ_pos, φ, cusp⟩
abbrev CuspEigenformOfRank.f (F : CuspEigenformOfRank k m) : Form k := ⟨m + 1, m.succ_pos, F.φ, F.cusp⟩
def CuspEigenformOfRank.V (F : CuspEigenformOfRank k m) (φ : G k (m + 1) → ℂ) : Prop := φ = 0 ∨ InCuspidalClass F.f φ
def CuspEigenformOfRank.Stable (F : CuspEigenformOfRank k m) (v : Pl k) (U : Submodule ℂ (G k (m + 1) → ℂ)) : Prop := ∀ φ ∈ U, F.V φ ∧ ∀ x, R v x φ ∈ U

def gen (φ : G k n → ℂ) : Submodule ℂ (G k n → ℂ) := Submodule.span ℂ {ψ | ∃ y, glInfiniteComponent y = 1 ∧ ψ = fun g => φ (g * y)}
def count (m : ℕ) (j : Pl k →₀ ℕ) : ℕ := j.prod fun _ x => (m + x).choose m
variable [AdeleTopologyProperties k]
section
variable (F : CuspEigenformOfRank k m) (𝔠 : Pl k →₀ ℕ) (β : Pl k → Multiset ℂ)
def LeastLevel : Prop := ∀ U, (∀ v, F.Stable v U) → U ≠ ⊥ → ∀ 𝔫, (∃ φ ∈ U, φ ≠ 0 ∧ Level 𝔫 φ) ↔ 𝔠 ≤ 𝔫
def OldformsFromTranslates : Prop := ∀ j, ∃ ν : Fin (count m j) → G k (m + 1) →₀ ℂ, (∀ i, ∀ y ∈ (ν i).support, ConverseTheoremPreliminaries.IsTrivialOffPlaces j.support y) ∧ ∀ U, (∀ v, F.Stable v U) →
    Set.BijOn (fun φ : Fin (count m j) → G k (m + 1) → ℂ => ∑ i, act (ν i) (φ i)) {φ | ∀ i, φ i ∈ U ∧ Level 𝔠 (φ i)} {φ | φ ∈ U ∧ Level (𝔠 + j) φ}
def Whittaker : Prop := ∀ φ D, InCuspidalClass F.f φ → Level 𝔠 φ → IsDif D → (∃ g, co 1 0 φ (jE g * dg fun i => D ^ (m - i.val)) ≠ 0) ∧
    ∀ g (t : Fin (m + 1) → (Ad k)ˣ), t (Fin.last m) = 1 → glInfiniteComponent (dg t) = 1 → co 1 0 φ (jE g * dg fun i => D ^ (m - i.val) * t i) =
      (∏ᶠ v, schur (β v) (fun i => od (pv v (t i).val)) / (√(q v) : ℂ) ^ twoRhoPairing fun i => od (pv v (t i).val)) * co 1 0 φ (jE g * dg fun i => D ^ (m - i.val))
def Dimension : Prop := ∀ φ, InCuspidalClass F.f φ → Level 𝔠 φ → (∀ ψ ∈ gen φ, ψ ≠ 0 → φ ∈ gen ψ) ∧ ∀ j, Set.finrank ℂ {ψ | ψ ∈ gen φ ∧ Level (𝔠 + j) ψ} = count m j
end

def raising (v : Pl k) (ϖ : (kv v)ˣ) (γ : Fin m → ℕ) (φ : G k (m + 1) → ℂ) : G k (m + 1) → ℂ :=
  (List.finRange m).foldr (fun i ψ => (EigenvectorFromZeros.ep v ϖ (i.val + 1))^[γ i] ψ) φ
def Equation (v : Pl k) (f : Form k) (β : Multiset ℂ) (a : ℤ) (w : ℂ) : Prop := (∀ z ∈ β, z ≠ 0 ∧ ‖z‖ ^ 2 < q v) ∧ ‖w‖ = 1 ∧
  ∀ (μ : Measure (kv v)) [μ.IsAddHaarMeasure] D, IsDif D → ∃ c > (0 : ℝ), ∀ φ, InCuspidalClass f φ → ∀ᶠ r : ℝ in atTop, ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → ∀ g,
    w * ((q v ^ a * ‖pv v D.val‖ ^ f.n : ℝ) : ℂ) ^ (-s) * eulerFactorPolynomial β (qs v s) * GodementJacquet.LocalGodementJacquetZeta μ (finitePlaceEmbedding v) (fun x => TruncatedTraceCharacter₂ v f.n r (-x)) φ s g = c * conj (eulerFactorPolynomial β (qs v (1 - conj s))) * φ g

structure AtPlace (F : CuspEigenformOfRank k m) (v : Pl k) (a : ℕ) (β : Multiset ℂ) (w : ℂ) : Prop where
  equation (β' a' w') : Equation v F.f β' a' w' ↔ β' = β ∧ a' = a ∧ w' = w
  least (U) : F.Stable v U → U ≠ ⊥ → ∀ l, (∃ φ ∈ U, φ ≠ 0 ∧ Fix v l φ) ↔ a ≤ l
  old (U ϖ j) : F.Stable v U → Unif v ϖ → Set.BijOn (fun φ : Mon m j → G k (m + 1) → ℂ => ∑ γ : Mon m j, raising v ϖ γ (φ γ))
    {φ | ∀ γ, φ γ ∈ U ∧ Fix v a (φ γ)} {φ | φ ∈ U ∧ Fix v (a + j) φ}
  dimension (φ) : InCuspidalClass F.f φ → Fix v a φ → (∀ ψ ∈ spn {v} φ, ψ ≠ 0 → φ ∈ spn {v} ψ) ∧ ∀ j, Set.finrank ℂ {ψ | ψ ∈ spn {v} φ ∧ Fix v (a + j) ψ} = (m + j).choose m
  whittaker (φ ϖ c) : InCuspidalClass F.f φ → Fix v a φ → Unif v ϖ → IsUnramifiedCharacterOff c {v}ᶜ → (∃ y, gv v y = 1 ∧ co c 0 φ y ≠ 0) ∧ ∀ y (l : Fin (m + 1) → ℤ), gv v y = 1 → l (Fin.last m) = 0 →
    co c 0 φ (y * finitePlaceEmbedding v (dg fun i => ϖ ^ l i)) = schur β l / (√(q v) : ℂ) ^ twoRhoPairing l * co c 0 φ y
  hecke (φ) : InCuspidalClass F.f φ → Fix v a φ → (a = 0 → Sat v φ β) ∧ (0 < a → β.card ≤ m ∧ ∀ ϖ, Unif v ϖ → ∀ i ≤ m,
    IwahoriForms.IwahoriHeckeOperator₇ v ϖ i φ = ((q v : ℂ) ^ (m - i) * (√(q v) : ℂ) ^ (i * (m + 1 - i)) * β.esymm i) • φ)
  gauss (φ ϖ) (δ : (kv v)ˣ) (D) (B : Finset (KO v (m + 1))) : InCuspidalClass F.f φ → Fix v a φ → Unif v ϖ → IsDif D → ‖δ.val‖ = ‖pv v D.val‖ →
    (∀ κ : KO v (m + 1), ∃! b, b ∈ B ∧ ∀ i, ‖κ.1.val i (Fin.last m) - b.1.val i (Fin.last m)‖ ≤ ‖ϖ.val ^ a‖) →
    ∑ b ∈ B, psi (ev v (-δ.val * b.1.val (Fin.last m) (Fin.last m) / ϖ.val ^ a)) • R v (b.1 * dg fun i => if i = Fin.last m then δ / ϖ ^ a else δ) φ =
      (conj w * (√(q v) : ℂ) ^ (a * (m + 1))) • φ

def Fricke (F : CuspEigenformOfRank k m) (𝔠 : Pl k →₀ ℕ) (β : Pl k → Multiset ℂ) (w : Pl k → ℂ) : Prop := ∀ D N : (Ad k)ˣ, InCuspidalClass F.f F.φ → Level 𝔠 F.φ → IsDif D → pinf N.val = 1 →
  (∀ v, od (pv v N.val) = 𝔠 v) → ∃ F' : CuspEigenformOfRank k m, (∀ g, F'.φ g = F.φ (transposeInverse₃ g * blockScalarDiagonal m N)) ∧ InCuspidalClass F'.f F'.φ ∧ Level 𝔠 F'.φ ∧ LeastLevel F' 𝔠 ∧
    (∀ᶠ v in cofinite, w v = 1 ∧ Sat v F'.φ ((β v).map (·⁻¹))) ∧
    ∀ g, co (-1) 0 F'.φ (jE g * dg fun i => D ^ (m - i.val)) = (∏ᶠ v, w v) ^ m * co 1 0 F.φ (jE (ConverseTheoremPreliminaries.wl (m + 1) * transposeInverse₃ g) * dg fun i => D ^ (m - i.val))

structure Full (F : CuspEigenformOfRank k m) (𝔠 : Pl k →₀ ℕ) (β : Pl k → Multiset ℂ) (w : Pl k → ℂ) : Prop where
  space : ∃ U : Submodule ℂ (G k (m + 1) → ℂ), U ≠ ⊥ ∧ (∀ v, F.Stable v U) ∧ ∀ φ, φ ∈ U ↔ F.V φ
  place (v) : AtPlace F v (𝔠 v) (β v) (w v)
  least : LeastLevel F 𝔠
  old : OldformsFromTranslates F 𝔠
  whittaker : Whittaker F 𝔠 β
  dimension : Dimension F 𝔠
  fricke : Fricke F 𝔠 β w

def NoPremise : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (F : CuspEigenformOfRank k m), ∃ 𝔠 β w, Full F 𝔠 β w

end GeneralLinearForms.Newforms
