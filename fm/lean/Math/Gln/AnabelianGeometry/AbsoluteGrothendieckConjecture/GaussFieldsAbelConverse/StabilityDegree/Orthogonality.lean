import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.StabilityDegree.GaussFieldOrthogonality

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.StabilityDegree

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.CyclicTowerValuations AbsoluteGrothendieck.GaussFieldAbelConverse

theorem orthonormal_basis_of_independent_residues : OrthonormalBasisOfIndependentResidues := by
  intro p _ CC _ _ _ _ _ S x F hP b hbm hb
  classical
  have hnorm : ∀ i, ‖b i‖ = 1 := by
    intro i
    refine le_antisymm (hb.1 i) (not_lt.mp fun hlt => ?_)
    have hs : ∑ k, ev S (if k = i then (1 : MvPolynomial (Fin S.g) S.C') else 0) * b k = b i := by
      rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]; simp
    have h := hb.2 (fun k => if k = i then (1 : MvPolynomial (Fin S.g) S.C') else 0)
      (fun k => by split_ifs <;> simp) (by rw [hs]; exact hlt) i
    simp at h
  let K := S.FF0
  have hevK : ∀ P : MvPolynomial (Fin S.g) S.C', ev S P ∈ K := by
    intro P
    have h1 : ev S P ∈ Subfield.closure ((S.C' : Set CC) ∪ Set.range S.y) := by
      unfold ev; rw [MvPolynomial.coe_eval₂Hom]
      exact MvPolynomial.eval₂_mem (s := Subfield.closure ((S.C' : Set CC) ∪ Set.range S.y))
        (fun m _ => Subfield.subset_closure (Or.inl (P.coeff m).2))
        (fun i => Subfield.subset_closure (Or.inr ⟨i, rfl⟩))
    show ev S P ∈ (S.FF0 : Set CC)
    rw [S.FF0_eq]; exact subset_closure h1
  let ev0 : MvPolynomial (Fin S.g) S.C' →+* K := (ev S).codRestrict K hevK
  have hc : (algebraMap K CC).comp ev0 = ev S := RingHom.ext fun _ => rfl
  have hFk : (F.map ev0).Monic := hP.1.map ev0
  have hFkx : Polynomial.aeval x (F.map ev0) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc]; exact hP.2.1
  have hint : IsIntegral K x := ⟨F.map ev0, hFk, by rw [← Polynomial.aeval_def]; exact hFkx⟩
  have hdeg : (minpoly K x).natDegree = F.natDegree := by
    apply le_antisymm
    · rw [← hP.1.natDegree_map ev0]
      exact Polynomial.natDegree_le_natDegree (minpoly.min K x hFk hFkx)
    · have hm := minpoly.monic hint
      have h := hP.2.2 ((minpoly K x).map (algebraMap K CC)) (hm.map _).ne_zero
        (fun n => by rw [Polynomial.coeff_map]; exact ((minpoly K x).coeff n).2)
        (by rw [Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval])
      rwa [hm.natDegree_map] at h
  let Ex := IntermediateField.adjoin K ({x} : Set CC)
  have hsub : Subfield.closure ((K : Set CC) ∪ {x}) ≤ Ex.toSubfield := by
    rw [Subfield.closure_le]
    rintro t (ht | ht)
    · exact Ex.algebraMap_mem (⟨t, ht⟩ : K)
    · rw [Set.mem_singleton_iff.mp ht]; exact IntermediateField.mem_adjoin_simple_self K x
  have : FiniteDimensional K Ex := IntermediateField.adjoin.finiteDimensional hint
  let bb : Fin F.natDegree → Ex := fun i => ⟨b i, hsub (hbm i)⟩
  have hli : LinearIndependent K bb := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hg' : ∑ k, ((g k : K) : CC) * b k = 0 := by
      have := congrArg (fun w : Ex => (w : CC)) hg
      simpa [bb, Algebra.smul_def, Subfield.algebraMap_ofSubfield] using this
    have h := norm_le_norm_sum_of_resInd_of_mem_FF0 S b hb (fun k => ((g k : K) : CC)) (fun k => (g k).2) i
    rw [hg', norm_zero] at h
    exact Subtype.ext (norm_le_zero_iff.mp h)
  have hcard : Fintype.card (Fin F.natDegree) = Module.finrank K Ex := by
    rw [Fintype.card_fin, IntermediateField.adjoin.finrank hint, hdeg]
  let B := basisOfLinearIndependentOfCardEqFinrank' bb hli hcard
  refine ⟨hnorm, fun z hz => ?_⟩
  let c := B.repr ⟨z, hsub hz⟩
  have hcz : ∑ i, c i • bb i = ⟨z, hsub hz⟩ := by
    have := B.sum_repr ⟨z, hsub hz⟩
    rwa [coe_basisOfLinearIndependentOfCardEqFinrank'] at this
  have hz' : z = ∑ i, ((c i : K) : CC) * b i := by
    have := congrArg (fun w : Ex => (w : CC)) hcz
    simpa [bb, Algebra.smul_def, Subfield.algebraMap_ofSubfield] using this.symm
  refine ⟨fun i => ((c i : K) : CC), fun i => ⟨(c i).2, ?_⟩, hz'⟩
  have h := norm_le_norm_sum_of_resInd_of_mem_FF0 S b hb (fun k => ((c k : K) : CC)) (fun k => (c k).2) i
  rw [← hz'] at h; exact h

end AbsoluteGrothendieck.GaussFieldAbelConverse.StabilityDegree

end
