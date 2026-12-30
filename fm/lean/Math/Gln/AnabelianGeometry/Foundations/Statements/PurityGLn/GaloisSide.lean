import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.BoundedDegreeNumbers
noncomputable section
open Classical
namespace PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands
abbrev LadicAlgebraicClosure₂ (l : ℕ) [Fact l.Prime] := PadicAlgCl l
structure Gal (K : Type) [Field K] (l : ℕ) [Fact l.Prime] (r : ℕ) where
  ρ : GK K →* GL (Fin r) (LadicAlgebraicClosure₂ l)
  cont : Continuous fun g => (ρ g).val
  fin : ∃ E : IntermediateField ℚ_[l] (LadicAlgebraicClosure₂ l), FiniteDimensional ℚ_[l] E ∧ ∀ g i j, (ρ g).val i j ∈ E
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {l : ℕ} [Fact l.Prime] {r : ℕ}
def Gal.Unr (σ : Gal K l r) (V : P ka K) : Prop := ∀ s, below s = V.1 → ∀ g, InertAt g s → σ.ρ g = 1
def Gal.HasFrobeniusRootsAt (σ : Gal K l r) (V : P ka K) (a : Multiset (LadicAlgebraicClosure₂ l)) : Prop := σ.Unr V ∧ ∀ s, below s = V.1 → ∀ g, FrobAt g s → (σ.ρ g⁻¹).val.charpoly.roots = a
variable (ka) in
def Gal.Ram (σ : Gal K l r) : ValuationSubringSet K := {V | ∃ x : P ka K, x.1 = V ∧ ¬ σ.Unr x}
variable (ka) in
def Gal.IsIrreducibleFiniteOrderDet (σ : Gal K l r) : Prop := 1 ≤ r ∧ (σ.Ram ka).Finite ∧ Submodule.span (LadicAlgebraicClosure₂ l) (Set.range fun g => (σ.ρ g).val) = ⊤ ∧ IsOfFinOrder (Matrix.GeneralLinearGroup.det.comp σ.ρ)
def Gal.Iso (σ σ' : Gal K l r) : Prop := ∃ Q : GL (Fin r) (LadicAlgebraicClosure₂ l), ∀ g, σ'.ρ g = Q * σ.ρ g * Q⁻¹
def AgreeAlmostEverywhere (A A' : Sat ka K (LadicAlgebraicClosure₂ l)) : Prop := {V | A V ≠ A' V}.Finite
def MatchesAlmostEverywhere₃ (σ : Gal K l r) (A : Sat ka K (LadicAlgebraicClosure₂ l)) : Prop := {V | ¬ σ.HasFrobeniusRootsAt V (A V)}.Finite
def ForAllFunctionFieldsAndRanks (H : (ka K : Type) → [Field ka] → [Field K] → [Algebra ka K] → (l : ℕ) → [Fact l.Prime] → LadicAlgebraicClosure₂ l → ℕ → Prop) : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (l : ℕ) [Fact l.Prime] (sq : LadicAlgebraicClosure₂ l) (r : ℕ), B.IsFunField ka K → (l : ka) ≠ 0 → sq ^ 2 = Nat.card ka → H ka K l sq r
def LC := ForAllFunctionFieldsAndRanks fun ka K _ _ _ l _ sq r =>
  (∀ (S : ValuationSubringSet K) (A : Sat ka K (LadicAlgebraicClosure₂ l)), S.Finite → Cusp r sq S A → ∃ σ : Gal K l r, σ.IsIrreducibleFiniteOrderDet ka ∧ ∀ V : P ka K, V.1 ∉ S → σ.HasFrobeniusRootsAt V (A V)) ∧
  (∀ σ : Gal K l r, σ.IsIrreducibleFiniteOrderDet ka → ∃ A : Sat ka K (LadicAlgebraicClosure₂ l), Cusp r sq (σ.Ram ka) A ∧ ∀ V, σ.Unr V → σ.HasFrobeniusRootsAt V (A V)) ∧
  (∀ (σ σ' : Gal K l r) (A A' : Sat ka K (LadicAlgebraicClosure₂ l)), σ.IsIrreducibleFiniteOrderDet ka → MatchesAlmostEverywhere₃ σ A → MatchesAlmostEverywhere₃ σ' A' → (σ.Iso σ' ↔ AgreeAlmostEverywhere A A')) ∧
  (∀ (S S' : ValuationSubringSet K) (φ φ' : Fam ka K r → LadicAlgebraicClosure₂ l) (A A' : Sat ka K (LadicAlgebraicClosure₂ l)), S.Finite → S'.Finite → Eig sq S φ A → Eig sq S' φ' A' →
    (AgreeAlmostEverywhere A A' ↔ ∃ c : Fam ka K r →₀ LadicAlgebraicClosure₂ l, (∀ h ∈ c.support, IsAdelicFamily h) ∧ ∀ g, IsAdelicFamily g → φ' g = c.sum fun h x => x * φ (g * h))) ∧
  ∀ σ : Gal K l r, σ.IsIrreducibleFiniteOrderDet ka → (∀ V : P ka K, σ.Unr V → ∃! a, σ.HasFrobeniusRootsAt V a) ∧
    (∃ E : IntermediateField ℚ (LadicAlgebraicClosure₂ l), FiniteDimensional ℚ E ∧ ∀ (V : P ka K) a, σ.HasFrobeniusRootsAt V a → (∀ j, a.esymm j ∈ E) ∧ ∀ x ∈ a, (∀ io : LadicAlgebraicClosure₂ l →+* ℂ, ‖io x‖ = 1) ∧
      IsIntegral ℤ (sq ^ ((r - 1) * V.deg) * x) ∧ IsIntegral ℤ (sq ^ ((r - 1) * V.deg) / x)) ∧
    ∀ (l' : ℕ) [Fact l'.Prime] (j : Qb →+* LadicAlgebraicClosure₂ l) (j' : Qb →+* LadicAlgebraicClosure₂ l'), (l' : ka) ≠ 0 → ∃ σ' : Gal K l' r, σ'.IsIrreducibleFiniteOrderDet ka ∧
      ∀ V : P ka K, (σ'.Unr V ↔ σ.Unr V) ∧ ∀ a : Multiset Qb, σ.HasFrobeniusRootsAt V (a.map j) → σ'.HasFrobeniusRootsAt V (a.map j')
def U0 := ForAllFunctionFieldsAndRanks fun ka K _ _ _ l _ _ r => ∀ σ : Gal K l r, (∀ V : P ka K, σ.Unr V → ∃! a, σ.HasFrobeniusRootsAt V a) ∧ ∀ (σ' : Gal K l r) (A : Sat ka K (LadicAlgebraicClosure₂ l)), MatchesAlmostEverywhere₃ σ A → MatchesAlmostEverywhere₃ σ' A →
  (∀ g, (σ.ρ g).val.charpoly = (σ'.ρ g).val.charpoly) ∧ (σ.IsIrreducibleFiniteOrderDet ka → σ.Iso σ')
def U1 := ForAllFunctionFieldsAndRanks fun ka K _ _ _ l _ sq r => ∀ S : ValuationSubringSet K, S.Finite → (∃ V ∈ S, V ≠ ⊤) → ∀ A : Sat ka K (LadicAlgebraicClosure₂ l), (Cusp r sq S A ↔ ∃ σ : Gal K l r, σ.IsIrreducibleFiniteOrderDet ka ∧ ∀ V : P ka K, V.1 ∉ S → σ.HasFrobeniusRootsAt V (A V)) ∧
  (Cusp r sq S A → ∀ V : P ka K, V.1 ∉ S → ∀ x ∈ A V, ∀ io : LadicAlgebraicClosure₂ l →+* ℂ, ‖io x‖ = 1)
def U2 := ForAllFunctionFieldsAndRanks fun ka K _ _ _ l _ sq r => ∀ (S : Finset (P ka K)) (φ φ' : Fam ka K r → LadicAlgebraicClosure₂ l) (A : Sat ka K (LadicAlgebraicClosure₂ l)), Eig sq (B2.sS S) φ A → Eig sq (B2.sS S) φ' A →
  ∃ c : Fam ka K r →₀ LadicAlgebraicClosure₂ l, (∀ h ∈ c.support, B2.IsSupportedOnPlaces₂ S h) ∧ ∀ g, IsAdelicFamily g → φ' g = c.sum fun h x => x * φ (g * h)
def U3 := ForAllFunctionFieldsAndRanks fun ka K _ _ _ l _ sq r => ∀ (S : ValuationSubringSet K) (A : Sat ka K (LadicAlgebraicClosure₂ l)), Cusp r sq S A → ∃ E : IntermediateField ℚ (LadicAlgebraicClosure₂ l), FiniteDimensional ℚ E ∧ ∀ V : P ka K, V.1 ∉ S →
  (∀ j, (A V).esymm j ∈ E) ∧ ∀ x ∈ A V, IsIntegral ℤ (sq ^ ((r - 1) * V.deg) * x) ∧ IsIntegral ℤ (sq ^ ((r - 1) * V.deg) / x)
def ExistsRepresentationInEachRank := ForAllFunctionFieldsAndRanks fun ka K _ _ _ l _ _ r => 1 ≤ r → ∃ σ : Gal K l r, σ.IsIrreducibleFiniteOrderDet ka
def GaloisSideImplications : Prop := (WeakChebotarevFunctionField → U0) ∧ (HCh → HAv → LanglandsCorrespondenceForAll → U0 → U1) ∧ (FunctionFieldLFunctionRoots.WeilDifferentialExists → CuspFormHypothesesConjunction → U2 ∧ U3) ∧ (FunctionFieldLFunctionRoots.WeilDifferentialExists → OmC → CuspFormHypothesesConjunction → B2.CuspidalEigensystemTwoPlaces → U0 → U1 → U2 → U3 → LC)
end PadicSections.G.PurityGeneralLinear
