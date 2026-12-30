import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AffineTowerLinear.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AffineTowerLinear.LargeGroup

noncomputable section

namespace PadicSections
namespace G
namespace AddL

open Polynomial

variable {k0 K : Type} [Field k0] [Field K] [Algebra k0 K]

def IsFrobeniusDecompositionBy {q : ℕ} (DU : PsiSemilinearData.Dat K q) (y : K) : Prop :=
  (∀ t, DU.si t = t ^ q) ∧ DU.y = y

def TUw {n q : ℕ} [NeZero q] (DU : PsiSemilinearData.Dat K q) (h : Fin n → K) (u : List (Letter₂ n q)) (t : K) : K :=
  PsiSemilinearData.PsiWordAction DU h (u.map toN) t

def K0s (k0 : Type) [Field k0] [Algebra k0 K] {n : ℕ} (h : Fin n → K) : Set K :=
  {t | ∃ m : ℕ, t ^ (ringChar k0 ^ m) ∈ IntermediateField.adjoin k0 (Set.range h)}

def FixesBaseField {n : ℕ} (h : Fin n → K) (σ : K ≃ₐ[k0] K) : Prop :=
  ∀ t ∈ K0s k0 h, σ t = t

def LevelOneCondition [Finite k0] {n : ℕ} (DU : PsiSemilinearData.Dat K (Nat.card k0)) (h : Fin n → K) (y th : K) (A1 : Subalgebra k0 K)
    (w : List (Letter₂ n (Nat.card k0))) (E : Submodule k0 K) (Hg : Type) [Group Hg]
    (Ag : Hg → List (Letter₂ n (Nat.card k0)) → Prop) (rE : Hg →* (E ≃ₗ[k0] E)) : Prop :=
  (∀ t ∈ A1, PsiSemilinearData.psi DU t ∈ A1) ∧ (∀ σ : K ≃ₐ[k0] K, FixesBaseField h σ → ∀ t ∈ A1, σ t ∈ A1) ∧
  y ∈ A1 ∧ y⁻¹ ∈ A1 ∧ (∀ i, h i ∈ A1 ∧ (h i)⁻¹ ∈ A1) ∧ th ∈ A1 ∧
  IsIntegral (Algebra.adjoin k0 {y}) th ∧ IntermediateField.adjoin k0 {y, th} = ⊤ ∧
  Inner w ∧ FiniteDimensional k0 E ∧ (∀ t, t ∈ E ↔ t ∈ A1 ∧ TUw DU h w t = t) ∧
  (∀ t ∈ A1, ∃ N : ℕ, (TUw DU h w)^[N] t ∈ E) ∧
  ∀ g u, Ag g u → ∀ t : E, (rE g t : K) = TUw DU h (u ++ w) t

def ScaledGenerator {n : ℕ} (a : Fin n → k0) (b : Fin n → Option k0) (h : Fin n → K) (i : Fin n) : RatFunc K :=
  algebraMap K (RatFunc K) (h i) * io K a b i

def Bir [Finite k0] {n : ℕ} (a : Fin n → k0) (b : Fin n → Option k0) (h : Fin n → K) : Prop :=
  ∃ s' : ℕ, ∀ t ∈ IntermediateField.adjoin k0 (algebraMap K (RatFunc K) '' K0s k0 h ∪ {RatFunc.X}),
    t ^ (Nat.card k0 ^ s') ∈ IntermediateField.adjoin k0 (Set.range (ScaledGenerator a b h))

def Epl {q : ℕ} [NeZero q] {n : ℕ} (DU : PsiSemilinearData.Dat K q) (h : Fin n → K) (y th : K) (E : Submodule k0 K) :
    Submodule k0 E :=
  Submodule.comap E.subtype (Submodule.span k0 (⋃ M : ℕ, (PsiSemilinearData.psi DU)^[M] ''
    (Algebra.adjoin k0 (Set.range h ∪ Set.range (fun i => (h i)⁻¹) ∪ {y, y⁻¹, th}) : Set K)))

def IndepK (k0 : Type) {L : Type} [Field k0] [Field L] [Algebra k0 L] (a b : L) : Prop :=
  ∀ i j : ℤ, IsAlgebraic k0 (a ^ i * b ^ j) → i = 0 ∧ j = 0

def ValOut {n : ℕ} (a : Fin n → k0) (b : Fin n → Option k0) (h : Fin n → K) : Prop :=
  ∃ (Z : HE.Cl K) (c : Fin n → HE.Cl K) (ep : ℤ), (ep = 1 ∨ ep = -1) ∧
    ∀ j : Fin n, (j.val = 1 ∨ j.val = 2) → c j ≠ 0 ∧ IsAlgebraic k0 (c j) ∧
      algebraMap K (HE.Cl K) (h j) = c j * (RatFunc.eval (algebraMap k0 (HE.Cl K)) Z (io k0 a b j)) ^ ep

def PlacesAtMarkedPoints {n : ℕ} (a : Fin n → k0) (b : Fin n → Option k0) : Set (ValuationSubring (RatFunc k0)) :=
  {v | v ∈ KummerReductionSourceData.PlacesOverSubfield (K := RatFunc k0) k0 ∧ (v.valuation RatFunc.X ≠ 1 ∨
    ∃ i, v.valuation (lin k0 (some (a i))) ≠ 1 ∨ v.valuation (lin k0 (b i)) ≠ 1)}

def TeichmullerSourceHypothesis [Finite k0] {p : ℕ} [Fact p.Prime] {n : ℕ} (a : Fin n → k0) (b : Fin n → Option k0) (h : Fin n → K)
    (y : K) (Fs : Finset k0) (om : KummerReductionSourceData.TeichmullerMapData k0 p) : Prop :=
  ∃ r B : ℕ, 1 ≤ r ∧ 1 ≤ B ∧ ∀ N : ℕ, 1 ≤ N → ∀ x : Fin n → ZMod (Nat.card k0 ^ N - 1), B • x ≠ 0 →
    ∃ LV LU : Polynomial (PadicAlgCl p), LV.natDegree ≤ r ∧ LU.natDegree ≤ r ∧
      KummerReductionSourceData.Belongs (K := RatFunc k0) k0 om (PlacesAtMarkedPoints a b) (Nat.card k0 ^ N) (∏ i, io k0 a b i ^ (x i).val) LV ∧
      KummerReductionSourceData.Belongs (K := K) k0 om (KummerReductionSourceData.NonUnitPlacesOfTranslates k0 y Fs) (Nat.card k0 ^ N) (∏ i, h i ^ (x i).val) LU ∧
      ∀ al : PadicAlgCl p, ‖al‖ = 1 → LV.eval al⁻¹ = 0 → LU.eval al⁻¹ = 0 ∨ ∃ M : ℕ, 1 ≤ M ∧ al ^ M = 1

end AddL
end G
end PadicSections
