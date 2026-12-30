import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Functoriality
open NumberField
noncomputable section
namespace LanglandsQuotient
open AutomorphicRepresentation
variable {F : Type} [Field F] [NumberField F] {n r : ℕ} {m : Fin r → ℕ}
def IndIrr (σ : ∀ i, Rep F (m i)) : Prop := ∃ V, IrrSub ⊥ V ∧ ∀ f, f ∈ V ↔ InInd σ f
def MultFree {τ : F →+* ℂ} (a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)) : Prop :=
  ∃ b l s, ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) a b l s ∧ ∀ i j, l i ≠ 0 → l i = l j → s i = s j → i = j
def IsEssTemperedRegularOrCharacterSum {τ : F →+* ℂ} (a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)) : Prop :=
  ∃ b l s, ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) a b l s ∧ (∀ i j, (s i).re = (s j).re) ∧
    ((Function.Injective fun i => s i + (l i : ℂ) / 2) ∨ ∀ i, l i = 0)
abbrev Cond := ∀ {F : Type} [Field F] [NumberField F] {n : ℕ} {τ : F →+* ℂ}, Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ) → Prop
def IndIrrIf (C : Cond) : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (m : Fin r → ℕ)
  (σ : ∀ i, Rep F (m i)) (x : ℝ) (ψ : Fam F (∑ i, m i)), ψ.IsIsobaricSum rec σ (fun _ => x) →
  (∀ τ, ComplexEmbedding.IsReal τ → C (ψ.inf τ)) → IndIrr σ
def IrrComplex : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyComplex F] (r : ℕ) (m : Fin r → ℕ)
  (σ : ∀ i, Rep F (m i)) (x : ℝ), (∀ i, (σ i).Cuspidal ∧ (σ i).HasCentralExponent₃ x) → IndIrr σ
def IrrRegular : Prop := IndIrrIf IsEssTemperedRegularOrCharacterSum
def IrrMultFree : Prop := IndIrrIf MultFree
def IrrAll : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (m : Fin r → ℕ)
  (σ : ∀ i, Rep F (m i)) (x : ℝ), (∀ i, (σ i).Cuspidal ∧ (σ i).HasCentralExponent₃ x) → IndIrr σ
end LanglandsQuotient
