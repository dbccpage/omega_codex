import Gln.AutomorphicForms.GeneralLinear.LocalIntertwining.WhittakerFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TorusPointOfList
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining

def tb {n : ℕ} (L : List ℂ) : Fin n → ℂ := fun j => L.getD j.val 1

theorem ofFn_torusPointOfList {n : ℕ} {L : List ℂ} (h : L.length = n) : List.ofFn (tb (n := n) L) = L := by
  subst h
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [tb, List.getElem?_eq_getElem h2]

theorem g0 (A C : List ℂ) (a : ℂ) : (A ++ a :: C).getD A.length 1 = a := by
  rw [List.getD_append_right _ _ _ _ le_rfl]; simp

theorem g1 (A C : List ℂ) (a b : ℂ) : (A ++ a :: b :: C).getD (A.length + 1) 1 = b := by
  rw [List.getD_append_right _ _ _ _ (Nat.le_add_right _ _)]; simp

theorem gx (A C : List ℂ) (a b : ℂ) {j : ℕ} (h0 : j ≠ A.length) (h1 : j ≠ A.length + 1) :
    (A ++ a :: b :: C).getD j 1 = (A ++ b :: a :: C).getD j 1 := by
  by_cases hj : j < A.length
  · rw [List.getD_append _ _ _ _ hj, List.getD_append _ _ _ _ hj]
  · obtain ⟨e, rfl⟩ : ∃ e, j = A.length + (e + 2) := ⟨j - A.length - 2, by omega⟩
    rw [List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), List.getD_append_right _ _ _ _ (Nat.le_add_right _ _)]
    simp

theorem torusPointOfList_comp_swap {n : ℕ} (A C : List ℂ) (a b : ℂ) {ia ib : Fin n} (ha : ia.val = A.length) (hb : ib.val = A.length + 1) :
    tb (A ++ b :: a :: C) ∘ Equiv.swap ia ib = tb (A ++ a :: b :: C) := by
  funext j
  simp only [Function.comp, tb]
  by_cases h0 : j = ia
  · subst h0; rw [Equiv.swap_apply_left, hb, ha, g1, g0]
  · by_cases h1 : j = ib
    · subst h1; rw [Equiv.swap_apply_right, hb, ha, g1, g0]
    · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
      exact gx A C b a (fun h => h0 (Fin.ext (h.trans ha.symm))) fun h => h1 (Fin.ext (h.trans hb.symm))

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

end GeneralLinearForms.Proofs₂.TorusPointOfList
