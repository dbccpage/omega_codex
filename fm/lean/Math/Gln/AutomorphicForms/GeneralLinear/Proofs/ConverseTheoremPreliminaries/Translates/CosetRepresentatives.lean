import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.SimpleSupercuspidalTypes

open scoped ComplexConjugate

namespace GeneralLinearForms.Proofs₂.ScalarMatricesCentral

theorem reps {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (J U : Subgroup H)
    (hJ : IsCompact (J : Set H)) (hU : IsOpen (U : Set H)) :
    ∃ (N : ℕ) (x : Fin N → H), 0 < N ∧ (∀ j, x j ∈ J) ∧ ∀ F : H → ℂ, (∀ a ∈ J, ∀ b ∈ U, F (a * b) = F a) →
      ∀ y ∈ J, ∑ j, F (y * x j) = ∑ j, F (x j) := by
  have : CompactSpace J := isCompact_iff_compactSpace.mp hJ
  have hfin : Finite (J ⧸ U.subgroupOf J) := Subgroup.quotient_finite_of_isOpen _ (hU.preimage continuous_subtype_val)
  have := Fintype.ofFinite (J ⧸ U.subgroupOf J)
  let e := Fintype.equivFin (J ⧸ U.subgroupOf J)
  refine ⟨Fintype.card (J ⧸ U.subgroupOf J), fun j => ((e.symm j).out : J), Fintype.card_pos, fun j => (e.symm j).out.2,
    fun F hF y hy => ?_⟩
  let F' : J ⧸ U.subgroupOf J → ℂ := fun q => F (q.out : J)
  have h1 : ∀ a : J, F' (a : J ⧸ U.subgroupOf J) = F a := by
    intro a
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (U.subgroupOf J) a
    show F ((a : J ⧸ U.subgroupOf J).out : J) = F a
    rw [hh]
    exact hF a a.2 h h.2
  have h2 : ∀ q : J ⧸ U.subgroupOf J, F (y * (q.out : J)) = F' ((⟨y, hy⟩ : J) • q) := by
    intro q
    conv_rhs => rw [← q.out_eq']
    exact (h1 (⟨y, hy⟩ * q.out)).symm
  rw [e.symm.sum_comp (fun q => F (y * (q.out : J))), e.symm.sum_comp (fun q => F (q.out : J))]
  simp_rw [h2]
  exact Equiv.sum_comp (MulAction.toPerm (⟨y, hy⟩ : J)) F'

end GeneralLinearForms.Proofs₂.ScalarMatricesCentral
