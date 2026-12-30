import Gln.AnabelianGeometry.Foundations.Curves.PlaneNets.InfiniteZeroLocus

namespace PadicSections
namespace G

theorem exists_bidegree_of_isBihomogeneousForm {k : Type} [Field k] (H : MvPolynomial (Fin 3 ⊕ Fin 3) k) (hH : IsBihomogeneousForm H) :
    ∃ a b : ℕ, H.IsHomogeneous (a + b) ∧
      ∀ d ∈ H.support, (∑ i : Fin 3, d (Sum.inl i)) = a ∧ (∑ i : Fin 3, d (Sum.inr i)) = b := by
  obtain ⟨a, b, hab⟩ := hH
  refine ⟨a, b, ?_, hab⟩
  intro m hm
  obtain ⟨h1, h2⟩ := hab m (MvPolynomial.mem_support_iff.mpr hm)
  rw [Pi.one_def, ← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum, Fintype.sum_sum_type, h1, h2]

theorem bihomogDiagonalZerosInfinite_holds (k : Type) [Field k] [IsAlgClosed k] : BihomogDiagonalZerosInfinite k := by
  intro H hH hnu
  obtain ⟨a, b, hhom, -⟩ := exists_bidegree_of_isBihomogeneousForm H hH
  let G : MvPolynomial (Fin 3) k := MvPolynomial.rename (Sum.elim (fun i => i) (fun i => i)) H
  have hGh : G.IsHomogeneous (a + b) := hhom.rename_isHomogeneous
  have hset : {s : NetPlanePoint k | ProductFormVanishesAt H s s} = {s : NetPlanePoint k | TernaryFormVanishesAt G s} := by
    ext s
    simp only [Set.mem_ofPred_eq, ProductFormVanishesAt, TernaryFormVanishesAt, G, MvPolynomial.eval_rename, Sum.comp_elim]
    rfl
  rw [hset]
  by_cases hG0 : G = 0
  · have hX := infinite_ternaryFormVanishesAt (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) k) 1 le_rfl
      (MvPolynomial.isHomogeneous_X _ _) (MvPolynomial.X_ne_zero _)
    refine hX.mono (fun s _ => ?_)
    simp [TernaryFormVanishesAt, hG0]
  · rcases Nat.eq_zero_or_pos (a + b) with h0 | hpos
    · exfalso
      rw [h0] at hhom
      have hC : H = MvPolynomial.C (H.coeff 0) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hhom.totalDegree_le)
      have hc : H.coeff 0 ≠ 0 := by
        intro hc
        apply hG0
        simp only [G]
        rw [hC, hc, map_zero, map_zero]
      exact hnu (hC ▸ ((IsUnit.mk0 _ hc).map MvPolynomial.C))
    · exact infinite_ternaryFormVanishesAt G (a + b) hpos hGh hG0

end G
end PadicSections
