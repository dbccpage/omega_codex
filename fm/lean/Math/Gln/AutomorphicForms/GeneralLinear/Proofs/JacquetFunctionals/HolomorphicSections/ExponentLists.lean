import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.IwasawaFlatSections

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetExponentLists
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

lemma getD_ofFn {m : ℕ} (f : Fin m → CharacterEntry) (i : ℕ) (h : i < m) : (List.ofFn f).getD i 0 = f ⟨i, h⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_ofFn]

theorem main : ExponentListShiftRules := by
  intro n L z z' e e'
  have B : ∀ (X : List CharacterEntry) (z : Fin n → ℂ) (i : Fin n), (auxiliaryItem₄ X z).getD i 0 = ((X.getD i 0).1, (X.getD i 0).2 + z i) := by
    intro X z i
    unfold auxiliaryItem₄
    rw [getD_ofFn _ i i.2]
  have D : ∀ (X : List CharacterEntry) (e : CharacterEntry), (sh1 X n e).getD n 0 = X.getD n 0 + e := by
    intro X e
    unfold sh1
    rw [getD_ofFn _ n (Nat.lt_succ_self n)]
    simp
  have E : ∀ (X : List CharacterEntry) (e : CharacterEntry), ∀ i < n, (sh1 X n e).getD i 0 = X.getD i 0 := by
    intro X e i hi
    unfold sh1
    rw [getD_ofFn _ i (Nat.lt_succ_of_lt hi)]
    simp [hi.ne]
  refine ⟨?_, B L z, ?_, D L e, E L e, ?_, ?_⟩
  · show List.ofFn (fun i : Fin n => (((auxiliaryItem₄ L z).getD i 0).1, ((auxiliaryItem₄ L z).getD i 0).2 + z' i)) = List.ofFn (fun i : Fin n => ((L.getD i 0).1, (L.getD i 0).2 + (z + z') i))
    congr 1
    funext i
    rw [B L z i]
    simp [add_assoc]
  · show List.ofFn (fun i : Fin n => (((sh1 L n e).getD i 0).1, ((sh1 L n e).getD i 0).2 + z i)) = List.ofFn (fun i : Fin n => ((L.getD i 0).1, (L.getD i 0).2 + z i))
    congr 1
    funext i
    rw [E L e i i.2]
  · show List.ofFn (fun i : Fin (n + 1) => (sh1 L n e).getD i 0 + if i.val = n then e' else 0) = List.ofFn (fun i : Fin (n + 1) => L.getD i 0 + if i.val = n then e + e' else 0)
    congr 1
    funext i
    by_cases hi : i.val = n
    · rw [hi, D L e]; simp [add_assoc]
    · have : i.val < n := by have := i.2; omega
      rw [E L e i this]; simp [hi]
  · intro 𝕜 _ L' h
    unfold NormalisedPrincipalSeries
    have : ∀ i : Fin n, L'.getD i 0 = L.getD i 0 := fun i => h i i.2
    simp only [this]

end GeneralLinearForms.Proofs₂.JacquetExponentLists
