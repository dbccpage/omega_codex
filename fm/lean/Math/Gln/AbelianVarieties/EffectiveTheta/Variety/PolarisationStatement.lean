import Gln.AbelianVarieties.EffectiveTheta.Variety.TorelliStatement

namespace ThetaBound

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E e : Matrix κ κ ℤ} {N t k g : ℕ}

def endRing (j : Matrix κ κ ℝ) : Subring (Matrix κ κ ℤ) :=
  (Subring.centralizer {j}).comap (Int.castRingHom ℝ).mapMatrix

structure IsPrincipal (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) : Prop where
  square : j * j = -1
  alternating : Eᵀ = -E
  positive : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef
  unimodular : IsUnit E.det

noncomputable def normSq (E T : Matrix κ κ ℤ) : ℤ := (T * (E⁻¹ * Tᵀ * E)).trace

def PrincipalPolarisationCountLe (j : Matrix κ κ ℝ) (N : ℕ) : Prop := ∀ F : Fin (N + 1) → Matrix κ κ ℤ, (∀ i, IsPrincipal j (F i)) →
  ∃ a b, a ≠ b ∧ ∃ U ∈ endRing j, Uᵀ * F a * U = F b

def SpannedBy (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) (t : ℕ) : Prop := ∀ T ∈ endRing j, ∃ n : ℕ, n ≠ 0 ∧
  n • T ∈ AddSubgroup.closure {S | S ∈ endRing j ∧ normSq E S ≤ t}

def FactorPolarised (j : Matrix κ κ ℝ) (e : Matrix κ κ ℤ) (k : ℕ) : Prop := ∃ G : Matrix κ κ ℤ, Gᵀ = -G ∧ G * e = G ∧
  (jᵀ * G.map ((↑) : ℤ → ℝ)).PosSemidef ∧ ∀ (x : κ → ℝ) (y : κ → ℤ), G.map (↑) *ᵥ x = (↑) ∘ y →
    ∃ z : κ → ℤ, k • e.map (↑) *ᵥ x = (↑) ∘ z

def Generators : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ) E N,
  Fintype.card κ ≤ N → IsPrincipal j E → PrincipalPolarisationCountLe (blockDiagonal fun _ : Fin 4 => j) N → SpannedBy j E (H N)

def Factors : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ) E t,
  Fintype.card κ ≤ t → IsPrincipal j E → SpannedBy j E t → ∀ e ∈ endRing j, e * e = e →
    FactorPolarised j e (H t).factorial

abbrev periodMatrix (Ω : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g ⊕ Fin g) ℂ := fromCols Ω 1

def IsPeriod (P : Matrix (Fin g) κ ℂ) (j : Matrix κ κ ℝ) : Prop :=
  P * j.map ((↑) : ℝ → ℂ) = Complex.I • P ∧ Function.Bijective fun x : κ → ℝ => P *ᵥ fun i => (x i : ℂ)

def CoversPrincipal (Λ : AddSubgroup (Fin g → ℂ)) (k : ℕ) : Prop := ∃ Ω N : Matrix (Fin g) (Fin g) ℂ, AnalyticThetaSeries.K.InSiegelHalfSpace₂ Ω ∧
  N.det ≠ 0 ∧ (∀ z, N *ᵥ z ∈ Λ → z ∈ periods Ω) ∧ ∀ z ∈ periods Ω, k • N *ᵥ z ∈ Λ

open AbelianVarietyPoints NumberField in
def ForAllGood (n : ℕ) (P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop) : Prop :=
  ∀ (K : Fld) [NumberField K] (A : AbVar K) (σ : K →+* ℂ) (U : _) (t : Fin (dim A) → _) (u : _ →+ AdditivePoints₂ A σ),
    Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → dim A ≤ n → (∀ (w : FinitePrime₃ K) (E : Emb w), n < E.p → GoodAt A w) →
    IsExp (U := U) t u → P u.ker

def IsFactor {h : ℕ} (Λ : AddSubgroup (Fin g → ℂ)) (Ω : Matrix (Fin h) (Fin h) ℂ) : Prop := AnalyticThetaSeries.K.InSiegelHalfSpace₂ Ω ∧
  ∃ (N : Matrix (Fin h) (Fin g) ℂ) (Q : Matrix (Fin g) (Fin h) ℂ), Q * N = 1 ∧
    (∀ z ∈ periods Ω, Q *ᵥ z ∈ Λ) ∧ ∀ z, z ∈ Λ ↔ N *ᵥ z ∈ periods Ω

def PrincipalCount : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, ForAllGood n fun {g} Λ =>
  ∃ Ω : Matrix (Fin (8 * g)) _ ℂ, IsFactor Λ Ω ∧
    ∀ j, IsPeriod (periodMatrix Ω) j → PrincipalPolarisationCountLe (blockDiagonal fun _ : Fin 4 => j) (H n)

def PolarisationBound : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, ForAllGood n (CoversPrincipal · (H n).factorial)

def AllTorusCount : Prop := ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, ∃ S : ∀ g, Finset (AddSubgroup (Fin g → ℂ)),
  (∀ g, (S g).card ≤ B n) ∧ ForAllGood n fun {g} Λ => ∃ Λ' ∈ S g, SameTorus Λ Λ'

end ThetaBound
