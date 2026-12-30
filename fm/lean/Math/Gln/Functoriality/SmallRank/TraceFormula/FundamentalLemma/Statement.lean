import Mathlib
open Polynomial Matrix
open scoped Classical
noncomputable section
namespace UnitaryTraceFormula
variable {K : Type} [NormedField K] [StarRing K]
variable (K) in
structure IsUnramifiedQuadratic₂ (q : ℕ) (ϖ : K) : Prop where
  ch : CharZero K
  ultra : IsUltrametricDist K
  proper : ProperSpace K
  iso : ∀ x : K, ‖star x‖ = ‖x‖
  fix : star ϖ = ϖ
  ne : ϖ ≠ 0
  lt : ‖ϖ‖ < 1
  disc : ∀ x : K, ‖x‖ < 1 → ‖x‖ ≤ ‖ϖ‖
  unr : ∃ ω : K, ‖ω‖ ≤ 1 ∧ ‖ω - star ω‖ = 1
  card : ∃ s : Finset K, s.card = q ^ 2 ∧ (∀ x ∈ s, ‖x‖ ≤ 1) ∧ (∀ x ∈ s, ∀ y ∈ s, ‖x - y‖ < 1 → x = y) ∧
    ∀ x : K, ‖x‖ ≤ 1 → ∃ y ∈ s, ‖x - y‖ < 1
variable (K) in
def IntegralUnitaryGroup₂ (N : ℕ) : Subgroup (GL (Fin N) K) := Subgroup.closure {g | g.valᴴ * g.val = 1 ∧ ∀ i j, ‖g.val i j‖ ≤ 1}
variable {N : ℕ}
def T0 (γ : GL (Fin N) K) : Subgroup (GL (Fin N) K) :=
  Subgroup.closure {t | t.valᴴ * t.val = 1 ∧ Commute t γ ∧ ∀ n, ‖t.val.charpoly.coeff n‖ ≤ 1}
def idx (γ : GL (Fin N) K) : ℕ := (IntegralUnitaryGroup₂ K N).relIndex (T0 γ)
def kap (A : K[X]) (γ : GL (Fin N) K) : ℤ :=
  if ∃ B : Matrix (Fin N) (Fin A.natDegree) K, Bᴴ * B = 1 ∧ aeval γ.val A * B = 0 then 1 else -1
def Cls (N : ℕ) (P : K[X]) : Set (ConjClasses (IntegralUnitaryGroup₂ K N)) := {c | c.out.1.val.charpoly = P}
def SO (N : ℕ) (P : K[X]) : ℤ := ∑ᶠ c ∈ Cls N P, (idx c.out.1 : ℤ)
def KappaOrbitalIntegral (N : ℕ) (A B : K[X]) : ℤ := ∑ᶠ c ∈ Cls N (A * B), kap A c.out.1 * (idx c.out.1 : ℤ)
def SR (P : K[X]) : Prop := P.Monic ∧ P.coeff 0 ≠ 0 ∧ P.reverse.map (starRingEnd K) = C (star (P.coeff 0)) * P
def ForallUnramifiedQuadratic (P : ∀ (K : Type) [NormedField K] [StarRing K], ℕ → K → Prop) : Prop :=
  ∀ (K : Type) [NormedField K] [StarRing K] (q : ℕ) (ϖ : K), IsUnramifiedQuadratic₂ K q ϖ → P K q ϖ
def UnitOrbitalIntegralBasics : Prop := ForallUnramifiedQuadratic fun K _ _ _ _ => ∀ N : ℕ,
  (∀ g, g ∈ IntegralUnitaryGroup₂ K N ↔ g.valᴴ * g.val = 1 ∧ ∀ i j, ‖g.val i j‖ ≤ 1) ∧
  (∀ γ : GL (Fin N) K, γ.valᴴ * γ.val = 1 → γ.val.charpoly.Separable → idx γ ≠ 0 ∧ IsCompact (T0 γ : Set (GL (Fin N) K)) ∧
    ∀ t, t ∈ T0 γ ↔ t.valᴴ * t.val = 1 ∧ Commute t γ ∧ ∀ n, ‖t.val.charpoly.coeff n‖ ≤ 1) ∧
  (∀ P : K[X], P.Separable → (Cls N P).Finite) ∧
  ∀ P : K[X], SR P → P.natDegree = N → (∀ n, ‖P.coeff n‖ ≤ 1) → ‖P.resultant P.derivative N (N - 1)‖ = 1 →
    ∃ c, Cls N P = {c} ∧ idx c.out.1 = 1 ∧ ∀ A B, SR A → SR B → P = A * B → kap A c.out.1 = 1
def UnitaryFundamentalLemma : Prop := ForallUnramifiedQuadratic fun K _ _ q ϖ => ∀ (a b : ℕ) (A B : K[X]) (m : ℤ), a + b ≤ q → SR A → SR B → A.natDegree = a →
  B.natDegree = b → (A * B).Separable → ‖A.resultant B a b‖ = ‖ϖ‖ ^ m →
  (KappaOrbitalIntegral (a + b) A B : ℚ) = (-(q : ℚ)) ^ m * SO a A * SO b B
end UnitaryTraceFormula
