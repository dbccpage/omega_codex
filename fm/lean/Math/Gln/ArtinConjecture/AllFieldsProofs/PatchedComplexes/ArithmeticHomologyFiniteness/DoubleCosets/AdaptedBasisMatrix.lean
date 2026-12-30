import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.DoubleCosets.BlockTriangularClassNumber
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.NeatLevelResolution.ParabolicClassNumber

open Matrix ArtinAllFields.Cx ArtinAllFields.Ch Module

section adapt
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem adapt_fin (t : Finset (Submodule K V)) : IsChain (· ≤ ·) (t : Set (Submodule K V)) → ∀ W : Submodule K V,
    (∀ F ∈ t, F ≤ W) → ∃ s : Set V, s ⊆ W ∧ LinearIndepOn K id s ∧ Submodule.span K s = W ∧
      ∀ F ∈ t, F = Submodule.span K (s ∩ F) := by
  refine Finset.induction_on_max_value (fun F : Submodule K V => finrank K F) t ?_ ?_
  · intro _ W _
    obtain ⟨s, sW, -, hs, li⟩ := exists_linearIndepOn_extension (K := K) (v := (id : V → V)) (s := ∅)
      (t := (W : Set V)) (linearIndepOn_empty K id) (Set.empty_subset _)
    refine ⟨s, sW, li, le_antisymm (Submodule.span_le.2 sW) ?_, by simp⟩
    intro x hx
    simpa using hs ⟨x, hx, rfl⟩
  · intro a t' ha hmax ih ch W hW
    have le_a : ∀ F ∈ t', F ≤ a := by
      intro F hF
      rcases eq_or_ne F a with rfl | _
      · exact absurd hF ha
      rcases ch.total (show F ∈ ((insert a t' : Finset _) : Set (Submodule K V)) by simp [hF])
        (show a ∈ ((insert a t' : Finset _) : Set (Submodule K V)) by simp) with h | h
      · exact h
      · rw [Submodule.eq_of_le_of_finrank_le h (hmax F hF)]
    obtain ⟨s', s'a, li', sp', ad'⟩ := ih (IsChain.mono (Finset.coe_subset.2 (Finset.subset_insert _ _)) ch) a le_a
    obtain ⟨s, sW, s's, hs, li⟩ := exists_linearIndepOn_extension (K := K) (v := (id : V → V)) li'
      (s'a.trans (hW a (by simp)))
    have spW : Submodule.span K s = W :=
      le_antisymm (Submodule.span_le.2 sW) (fun x hx => by simpa using hs ⟨x, hx, rfl⟩)
    refine ⟨s, sW, li, spW, ?_⟩
    intro F hF
    obtain rfl | hF := Finset.mem_insert.1 hF
    · exact le_antisymm (sp'.symm.le.trans (Submodule.span_mono (Set.subset_inter s's s'a)))
        (Submodule.span_le.2 Set.inter_subset_right)
    · exact le_antisymm ((ad' F hF).le.trans (Submodule.span_mono (Set.inter_subset_inter_left _ s's)))
        (Submodule.span_le.2 Set.inter_subset_right)

theorem chain_finite {σ : Set (Submodule K V)} (ch : IsChain (· ≤ ·) σ) : σ.Finite := by
  have inj : Set.InjOn (fun F : Submodule K V => finrank K F) σ := by
    intro F hF G hG e
    rcases ch.total hF hG with h | h
    · exact Submodule.eq_of_le_of_finrank_eq h e
    · exact (Submodule.eq_of_le_of_finrank_eq h e.symm).symm
  refine Set.Finite.of_finite_image ((Set.finite_Iic (finrank K V)).subset ?_) inj
  rintro _ ⟨F, -, rfl⟩
  exact Submodule.finrank_le F

theorem adapted {σ : Set (Submodule K V)} (ch : IsChain (· ≤ ·) σ) :
    ∃ s : Set V, LinearIndepOn K id s ∧ Submodule.span K s = ⊤ ∧ ∀ F ∈ σ, F = Submodule.span K (s ∩ F) := by
  have hf := chain_finite ch
  obtain ⟨s, -, li, sp, ad⟩ := adapt_fin hf.toFinset (by simpa using ch) ⊤ (fun _ _ => le_top)
  exact ⟨s, li, sp, fun F hF => ad F (hf.mem_toFinset.2 hF)⟩

end adapt

section basis
variable {K : Type} [Field K] {N : ℕ}

theorem adapted_basis {σ : Set (Submodule K (Fin N → K))} (ch : IsChain (· ≤ ·) σ) :
    ∃ B : Module.Basis (Fin N) K (Fin N → K), ∀ F ∈ σ, F = Submodule.span K (B '' {k | B k ∈ F}) := by
  obtain ⟨s, li, sp, ad⟩ := adapted ch
  let bs : Module.Basis s K (Fin N → K) := Module.Basis.mk (v := ((↑) : s → (Fin N → K))) li
    (by rw [Subtype.range_coe, sp])
  let e := bs.indexEquiv (Pi.basisFun K (Fin N))
  let B := bs.reindex e
  have hB : ∀ i, B i = ((e.symm i : s) : Fin N → K) := fun i => by simp only [B, Module.Basis.reindex_apply]; exact Module.Basis.mk_apply _ _ _
  refine ⟨B, fun F hF => ?_⟩
  conv_lhs => rw [ad F hF]
  congr 1
  ext x
  constructor
  · rintro ⟨hxs, hxF⟩
    refine ⟨e ⟨x, hxs⟩, ?_, ?_⟩
    · show B (e ⟨x, hxs⟩) ∈ F
      rw [hB, Equiv.symm_apply_apply]; exact hxF
    · rw [hB, Equiv.symm_apply_apply]
  · rintro ⟨i, hi, rfl⟩
    exact ⟨by rw [hB]; exact (e.symm i).2, hi⟩

def gOf (B : Module.Basis (Fin N) K (Fin N → K)) : GL (Fin N) K :=
  @unitOfInvertible _ _ ((Pi.basisFun K (Fin N)).toMatrix B) (Module.Basis.invertibleToMatrix _ _)

theorem gOf_mulVec (B : Module.Basis (Fin N) K (Fin N → K)) (y : Fin N → K) :
    ((gOf B : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) *ᵥ y = ∑ i, y i • B i := by
  ext a
  simp [gOf, mulVec, dotProduct, Module.Basis.toMatrix_apply, Finset.sum_apply, mul_comm]

theorem gOf_single (B : Module.Basis (Fin N) K (Fin N → K)) (k : Fin N) :
    ((gOf B : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) *ᵥ Pi.single k 1 = B k := by
  rw [gOf_mulVec]
  simp [Pi.single_apply]

theorem gOf_inv_B (B : Module.Basis (Fin N) K (Fin N → K)) (k : Fin N) :
    (((gOf B)⁻¹ : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) *ᵥ B k = Pi.single k 1 := by
  rw [← gOf_single B k, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]

end basis

end ArtinAllFieldsProofs.NeatLevelResolution.ParabolicClassNumber
