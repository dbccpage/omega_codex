import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.TorusPointOfList
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.WhittakerFunctions.FunctionalLemmas
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.BigCell.LevelsAndContinuity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IntertwiningTorusParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.TorusPointOfList

variable {n : ℕ}

theorem toTuple_ofFn (β : Fin n → ℂ) : tb (List.ofFn β) = β := by
  funext j
  simp [tb, List.getD_eq_getElem?_getD]

theorem split (β : Fin n → ℂ) (a b : Fin n) (hab : a.val + 1 = b.val) : ∃ A C : List ℂ, A.length = a.val ∧
    List.ofFn β = A ++ β a :: β b :: C ∧ List.ofFn (β ∘ Equiv.swap a b) = A ++ β b :: β a :: C := by
  have hl : (List.ofFn β).length = n := List.length_ofFn
  have ha : a.val < (List.ofFn β).length := by rw [hl]; exact a.2
  have hb : a.val + 1 < (List.ofFn β).length := by rw [hl, hab]; exact b.2
  have hA : ((List.ofFn β).take a.val).length = a.val := by rw [List.length_take]; omega
  have e : List.ofFn β = (List.ofFn β).take a.val ++ β a :: β b :: (List.ofFn β).drop (a.val + 1 + 1) := by
    conv_lhs => rw [← List.take_append_drop a.val (List.ofFn β), List.drop_eq_getElem_cons ha, List.drop_eq_getElem_cons hb]
    rw [List.getElem_ofFn, List.getElem_ofFn]
    have : (⟨a.val + 1, by rw [hab]; exact b.2⟩ : Fin n) = b := Fin.ext hab
    simp only [Fin.eta, this]
  refine ⟨_, _, hA, e, ?_⟩
  have h2 := torusPointOfList_comp_swap (n := n) ((List.ofFn β).take a.val) ((List.ofFn β).drop (a.val + 1 + 1)) (β b) (β a) (ia := a) (ib := b) hA.symm (by rw [hA, hab])
  rw [← e, toTuple_ofFn] at h2
  rw [h2, ofFn_torusPointOfList]
  have := congrArg List.length e
  simp only [List.length_append, List.length_cons] at this ⊢
  omega

theorem comp_perm_mem_torus {β : Fin n → ℂ} (hβ : β ∈ Tor n) (σ : Equiv.Perm (Fin n)) : β ∘ σ ∈ Tor n := fun i => hβ (σ i)

theorem nz {β : Fin n → ℂ} (hβ : β ∈ Tor n) : (0 : ℂ) ∉ List.ofFn β := by
  intro h
  obtain ⟨i, hi⟩ := (List.mem_ofFn' _ _).1 h
  exact hβ i hi

end GeneralLinearForms.Proofs₂.IntertwiningTorusParameters
