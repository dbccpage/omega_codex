import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
open LocalCorrespondence.LF
noncomputable section
namespace LocalCorrespondence
variable {x : LF} {n m k : ℕ}
def IsLanglandsQuotientOnParameters (r : Rec) {d : Fin k → ℕ} (σ : ∀ i, Irr x (d i)) (π : Irr x n) : Prop :=
  (∃ t : Fin k → ℝ, Antitone t ∧ ∀ i, (r x _ (σ i)).IsEssentiallyDiscreteParameter (t i)) ∧ IsQuotientOfInduced σ 0 π
def Classes (r : Rec) : Prop := ∀ x : LF,
  (∀ k (d : Fin k → ℕ) (σ : ∀ i, Irr x (d i)) z, (∀ i, 0 < d i) → ∃ π : Irr x (∑ i, d i), IsQuotientOfInduced σ z π) ∧
  (∀ n (π : Irr x n), ∃ (k : ℕ) (d : Fin k → ℕ) (σ : ∀ i, Irr x (d i)), IsLanglandsQuotientOnParameters r σ π) ∧
  ∀ n (σ : Irr x n) t, (r x n σ).IsEssentiallyDiscreteParameter t → σ.Generic
def Euler (x : LF) (P : ℂ → ℂ) : Prop := ∃ p : Polynomial ℂ, p.eval 0 = 1 ∧ ∀ s, P s = p.eval ((x.q : ℂ) ^ (-s))
def GenericPairFactors (D : Ms x) (σ : Irr x n) (τ : Irr x m) (P Pd ε : ℂ → ℂ) : Prop :=
  Euler x P ∧ Euler x Pd ∧ HasLocalLAndEpsilonFactors D σ τ P Pd ε ∧ HasLocalLAndEpsilonFactors D τ σ P Pd ε
def Pairs (ε : EpsilonFactorFunction) (r : Rec) : Prop := ∀ (x : LF) (D : Ms x),
  (∀ n m (σ : Irr x n) (τ : Irr x m), 0 < n → 0 < m → σ.Generic → τ.Generic →
    ∃! f : (ℂ → ℂ) × (ℂ → ℂ) × (ℂ → ℂ), GenericPairFactors D σ τ f.1 f.2.1 f.2.2) ∧
  ∀ n m k l (d : Fin k → ℕ) (d' : Fin l → ℕ) (σ : ∀ i, Irr x (d i)) (τ : ∀ j, Irr x (d' j)) (π : Irr x n) (π' : Irr x m)
    (P Pd e : Fin k → Fin l → ℂ → ℂ) (U U' : WD x (n * m)) Φ, IsLanglandsQuotientOnParameters r σ π → IsLanglandsQuotientOnParameters r τ π' →
    (∀ i j, GenericPairFactors D (σ i) (τ j) (P i j) (Pd i j) (e i j)) → (r x n π).IsTensorProductWD (r x m π') U → U.IsDual U' → deg Φ = -1 →
    U.WeilDeligneLFactorInv Φ = ∏ i, ∏ j, P i j ∧ U'.WeilDeligneLFactorInv Φ = ∏ i, ∏ j, Pd i j ∧ U.eps ε Φ D.ψ = ∏ i, ∏ j, e i j
def FunctionalEquationAllIndices : Prop := ∀ (x : LF) (D : Ms x) n m j j' (σ : Irr x n) (τ : Irr x m) ω P Pd ε, m + j + j' + 1 = n → τ.IsCentralCharacter ω →
  HasLocalLAndEpsilonFactors D σ τ P Pd ε → HasLocalFactors x {Ψ | ∃ W ∈ σ.Wh D.ψ, ∃ W' ∈ τ.Wh D.ψ⁻¹,
    Ψ = (RankinSelbergIntegralLowerRank D j W W', RankinSelbergIntegralLowerRank D j' (partialLongWeylTranslate m (tilde W)) (tilde W'))} P Pd fun s => ω (-1) ^ (n - 1) * ε s
def Further : Prop := FunctionalEquationAllIndices ∧ ∀ a ε r, IsLocalLanglandsData a ε r → Classes r ∧ Pairs ε r
end LocalCorrespondence
end
