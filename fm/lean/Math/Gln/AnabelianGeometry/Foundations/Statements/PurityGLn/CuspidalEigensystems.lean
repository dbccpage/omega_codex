import Gln.AnabelianGeometry.Foundations.Statements.PurityGLn.PureRoots
noncomputable section
open Classical Polynomial
namespace PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {l : ℕ} [Fact l.Prime]
def Isb (sq : LadicAlgebraicClosure₂ l) (S : ValuationSubringSet K) (A : Sat ka K (LadicAlgebraicClosure₂ l)) : Prop := ∃ (s : ℕ) (d : Fin s → ℕ) (C : Fin s → Sat ka K (LadicAlgebraicClosure₂ l)), (∀ i, Cusp (d i) sq S (C i)) ∧ ∀ V : P ka K, V.1 ∉ S → A V = ∑ i, C i V
def sym (k : ℕ) (a : Multiset (LadicAlgebraicClosure₂ l)) : Multiset (LadicAlgebraicClosure₂ l) := (Finset.univ : Finset (Sym (Fin a.toList.length) k)).val.map fun m => (m.1.map a.toList.get).prod
def eu (a : Multiset (LadicAlgebraicClosure₂ l)) (n : ℕ) : (LadicAlgebraicClosure₂ l)[X] := (a.map fun x => 1 - C x * X ^ n).prod
def FT := ForAllFunctionFieldsAndRanks fun ka K _ _ _ l _ sq r => ∀ (S : ValuationSubringSet K) (A : Sat ka K (LadicAlgebraicClosure₂ l)), S.Finite →
  (Cusp r sq S A → (∀ r' A', Cusp r' sq S A' → Isb sq S (A.mul A')) ∧ ∀ k, Isb sq S (fun V => ((A V).powersetCard k).map Multiset.prod) ∧ Isb sq S fun V => sym k (A V)) ∧
  ∀ σ : Gal K l r, (Set.range σ.ρ).Finite → (∀ V : P ka K, V.1 ∉ S → σ.HasFrobeniusRootsAt V (A V)) → Isb sq S A
def BaseChangeAndInduction₃ := ForAllFunctionFieldsAndRanks fun ka K _ _ _ l _ sq r => ∀ (ka' K' : Type) [Field ka'] [Finite ka'] [Field K'] [Algebra ka' K'] [Algebra K K'] [FiniteDimensional K K'] [Algebra.IsSeparable K K']
  (sq' : LadicAlgebraicClosure₂ l) (b : P ka' K' → P ka K) (f : P ka' K' → ℕ) (S : ValuationSubringSet K), B.IsFunField ka' K' → sq' ^ 2 = Nat.card ka' → S.Finite →
  (∀ W, W.1.comap (algebraMap K K') = (b W).1 ∧ Nat.card ka' ^ W.deg = (Nat.card ka ^ (b W).deg) ^ f W) → let S' : ValuationSubringSet K' := {W | W.comap (algebraMap K K') ∈ S}
  (∀ A : Sat ka K (LadicAlgebraicClosure₂ l), Cusp r sq S A → Isb sq' S' fun W : P ka' K' => (A (b W)).map (· ^ f W)) ∧
  ∀ A' : Sat ka' K' (LadicAlgebraicClosure₂ l), Cusp r sq' S' A' → (∀ W : P ka' K', W.1 ∉ S' → ∀ t, B.IsUnif (b W) t → B.IsUnif W (algebraMap K K' t)) →
    ∃ A : Sat ka K (LadicAlgebraicClosure₂ l), Isb sq S A ∧ ∀ V : P ka K, V.1 ∉ S → eu (A V) 1 = ∏ᶠ (W : P ka' K') (_ : b W = V), eu (A' W) (f W)
def Pos (z : GK K) : Prop := ∃ p n : ℕ, p.Prime ∧ (p : K) = 0 ∧ 1 ≤ n ∧ ∀ x : Cl K, IsOfFinOrder x → z x = x ^ p ^ n
def Z1 := ForAllFunctionFieldsAndRanks fun ka K _ _ _ l _ _ _ => ∀ (N : ℕ) (d : Fin N → ℕ) (σ : (i : Fin N) → Gal K l (d i)), (∀ i, (σ i).IsIrreducibleFiniteOrderDet ka) → ∃ z, Pos z ∧ ∀ i, (σ i).ρ z = 1
def Z2 := ForAllFunctionFieldsAndRanks fun ka K _ _ _ l _ sq r => ∀ (S : ValuationSubringSet K) (A : Sat ka K (LadicAlgebraicClosure₂ l)) (σ : Gal K l r) z, S.Finite → Pos z → (∀ x ∈ (σ.ρ z).val.charpoly.roots, IsOfFinOrder x) →
  (∀ V : P ka K, V.1 ∉ S → σ.HasFrobeniusRootsAt V (A V)) → Isb sq S A
def ExistsPowerRepresentations := ForAllFunctionFieldsAndRanks fun _ K _ _ _ l _ _ r => ∀ (σ : Gal K l r) (k : ℕ), (∃ (n : ℕ) (τ : Gal K l n), ∀ g, (σ.ρ g = 1 → τ.ρ g = 1) ∧ (τ.ρ g).val.charpoly.roots = ((σ.ρ g).val.charpoly.roots.powersetCard k).map Multiset.prod) ∧
  ∃ (n : ℕ) (τ : Gal K l n), ∀ g, (σ.ρ g = 1 → τ.ρ g = 1) ∧ (τ.ρ g).val.charpoly.roots = sym k (σ.ρ g).val.charpoly.roots
def CuspidalEigensystemImplications : Prop := (LocalSystemEquidistribution.Cen → Z1) ∧ (CuspFormHypothesesConjunction → LC → K0 → Z2) ∧ (LC → K0 → Z1 → Z2 → ExistsPowerRepresentations → FT) ∧ (ProductFormulaTraceTheory.E1 → ProductFormulaTraceTheory.FieldOfCoverExists → InducedMatrixStatement → LC → K0 → Z1 → Z2 → BaseChangeAndInduction₃)
end PadicSections.G.PurityGeneralLinear
