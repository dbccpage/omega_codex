import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.Presentations.HeisenbergFree

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.Presentations₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.MM Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def standardSymplecticMatrix (g : ℕ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ_[p] := fromBlocks 0 1 (-1) 0

theorem standardSymplecticMatrix_mul_self (g : ℕ) : standardSymplecticMatrix p g * standardSymplecticMatrix p g = -1 := by
  rw [standardSymplecticMatrix, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]
  simp

theorem presJ_transpose (g : ℕ) : (standardSymplecticMatrix p g).transpose = -standardSymplecticMatrix p g := by
  rw [standardSymplecticMatrix, fromBlocks_transpose, fromBlocks_neg]
  simp

theorem dotProduct_standardSymplecticMatrix_mulVec (g : ℕ) (C C' : Fin g ⊕ Fin g → ℤ_[p]) :
    C ⬝ᵥ standardSymplecticMatrix p g *ᵥ C' = ∑ i, (C (.inl i) * C' (.inr i) - C (.inr i) * C' (.inl i)) := by
  rw [standardSymplecticMatrix, fromBlocks_mulVec]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mulVec,
    one_mulVec, neg_mulVec, zero_add, add_zero, Pi.add_apply, Pi.neg_apply, Function.comp_apply]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

theorem pres_heis_surf [IsTopologicalGroup F] [CompactSpace F] {V : Subgroup F}
    (hV : IsOpen (V : Set F)) (hSu : Surf p V) : Heis p V := by
  classical
  obtain ⟨g, a, b, hS⟩ := hSu
  have hG := gen_of_surf p hS
  obtain ⟨π, hπ, he, hrep⟩ := exists_dual_homs p hG
  let eqv : Fin g ⊕ Fin g ≃ Fin (g + g) := finSumFinEquiv
  refine ⟨g + g, fun i => π (eqv.symm i), reindex eqv eqv (standardSymplecticMatrix p g),
    ⟨fun i => hπ _, fun c => ?_, fun lam hlam => ⟨fun i => lam ((Sum.elim a b (eqv.symm i) : V) : F),
      fun x hx => ?_⟩⟩, Or.inr ⟨by have := hS.1; omega, ?_, ?_⟩, fun c c' hcc k => ?_⟩
  · obtain ⟨x, hx, hxc⟩ := exists_coords_eq_of_dual_homs p hV π hπ he (fun j => c (eqv j))
    exact ⟨x, hx, fun i => by simp only [hxc, Equiv.apply_symm_apply]⟩
  · rw [hrep lam hlam x hx]
    exact (Equiv.sum_comp eqv.symm (fun j => lam ((Sum.elim a b j : V) : F) * π j x)).symm
  · rw [transpose_reindex, presJ_transpose]
    ext i j
    simp
  · rw [det_reindex_self]
    apply isUnit_det_of_left_inverse (B := -standardSymplecticMatrix p g)
    rw [neg_mul, standardSymplecticMatrix_mul_self, neg_neg]
  · set C : Fin g ⊕ Fin g → ℤ_[p] := fun j => c (eqv j) with hC
    set C' : Fin g ⊕ Fin g → ℤ_[p] := fun j => c' (eqv j) with hC'
    have hform : ∑ i, (C (.inl i) * C' (.inr i) - C (.inr i) * C' (.inl i)) = 0 := by
      rw [← dotProduct_standardSymplecticMatrix_mulVec]
      rw [reindex_apply, submatrix_mulVec_equiv, dotProduct_comp_equiv_symm, Equiv.symm_symm]
        at hcc
      exact hcc
    obtain ⟨Θ, ⟨hΘl, hΘa, hΘb⟩, -⟩ := hS.2.2 (heisenbergZModPow₂ p k) (Hs_pgroup p k)
      (fun i => ⟨PadicInt.toZModPow k (C (.inl i)), PadicInt.toZModPow k (C' (.inl i)), 0⟩)
      (fun i => ⟨PadicInt.toZModPow k (C (.inr i)), PadicInt.toZModPow k (C' (.inr i)), 0⟩)
      (by
        simp only [heisenbergZModPow_commutator]
        rw [heisenbergZModPow_prod_central]
        have h5 : PadicInt.toZModPow k
            (∑ i, (C (.inl i) * C' (.inr i) - C (.inr i) * C' (.inl i))) = 0 := by
          rw [hform, map_zero]
        simp only [map_sum, map_sub, map_mul] at h5
        ext <;> simp [h5])
    obtain ⟨T, hTl, hTa⟩ := pres_T_of_Theta p hG π hπ he C C' k Θ hΘl (fun i => by
      cases i with
      | inl i => exact hΘa i
      | inr i => exact hΘb i)
    refine ⟨T, hTl, fun x hx y hy => ?_⟩
    have hs : ∀ (d : Fin (g + g) → ℤ_[p]) (z : F),
        ∑ i, d i * π (eqv.symm i) z = ∑ j, d (eqv j) * π j z := fun d z => by
      rw [← Equiv.sum_comp eqv]
      simp
    rw [hs, hs]
    exact hTa x hx y hy

end Group
end
end AbsoluteGrothendieck.ScaledProcyclicMoments.Presentations₂
