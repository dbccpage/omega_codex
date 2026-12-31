import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaussHyperplaneBound.EquivalentPoints

namespace AbsoluteGrothendieck.CrossedProductTowers.GaussHyperplaneBound
open AbsoluteGrothendieck.L0 MvPolynomial

noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω]

def generalHyperplaneThrough (x : Fin n → Ω) (k : Fin n) : Fin n → MvPolynomial (Fin n) Ω :=
  Function.update X k (-∑ j ∈ Finset.univ.erase k, X j * C (x j))

theorem aeval_eq_zero_of_transcendental_neg_sum (x : Fin n → Ω) (k : Fin n) (Q : MvPolynomial (Fin n) ℂ_[p]) (hQ : aeval (generalHyperplaneThrough x k) Q = 0)
    (t : Fin n → ℂ_[p])
    (ht : Transcendental ℂ_[p] (-∑ j ∈ Finset.univ.erase k, algebraMap ℂ_[p] Ω (t j) * x j)) :
    aeval t Q = 0 := by
  set z := -∑ j ∈ Finset.univ.erase k, algebraMap ℂ_[p] Ω (t j) * x j with hz
  set S : Polynomial ℂ_[p] := aeval (Function.update (fun i => Polynomial.C (t i)) k Polynomial.X) Q with hS
  have h1 : Polynomial.aeval z S = 0 := by
    have h2 := congrArg ((aeval fun i => algebraMap ℂ_[p] Ω (t i) : MvPolynomial (Fin n) Ω →ₐ[Ω] Ω).restrictScalars
      ℂ_[p]) hQ
    rw [map_zero, ← AlgHom.comp_apply, comp_aeval] at h2
    rw [hS, ← AlgHom.comp_apply, comp_aeval, ← h2]
    refine congrArg (fun f => aeval f Q) (funext fun i => ?_)
    by_cases hi : i = k
    · subst hi; simp [generalHyperplaneThrough, hz]
    · simp [generalHyperplaneThrough, Function.update_of_ne hi]
  have h3 : S = 0 := by
    by_contra h; exact ht ⟨S, h, h1⟩
  have h4 := congrArg (Polynomial.aeval (t k)) h3
  rw [map_zero, hS, ← AlgHom.comp_apply, comp_aeval] at h4
  rw [← h4]
  refine congrArg (fun f => aeval f Q) (funext fun i => ?_)
  by_cases hi : i = k
  · subst hi; simp
  · simp [Function.update_of_ne hi]

theorem algebraicIndependent_generalHyperplaneThrough (x : Fin n → Ω) (k j0 : Fin n) (hjk : j0 ≠ k) (hx : Transcendental ℂ_[p] (x j0)) :
    AlgebraicIndependent ℂ_[p] (generalHyperplaneThrough x k) := by
  rw [algebraicIndependent_iff]
  intro Q hQ
  refine MvPolynomial.funext fun b => ?_
  rw [map_zero]
  change aeval b Q = 0
  by_cases hb : Transcendental ℂ_[p] (-∑ j ∈ Finset.univ.erase k, algebraMap ℂ_[p] Ω (b j) * x j)
  · exact aeval_eq_zero_of_transcendental_neg_sum x k Q hQ b hb
  have hb' : IsAlgebraic ℂ_[p] (-∑ j ∈ Finset.univ.erase k, algebraMap ℂ_[p] Ω (b j) * x j) := not_not.mp hb
  set S : Polynomial ℂ_[p] :=
    aeval (fun i => Polynomial.C (b i) + if i = j0 then Polynomial.X else 0) Q with hS
  have hev : ∀ c : ℂ_[p], S.eval c = aeval (fun i => b i + if i = j0 then c else 0) Q := fun c => by
    change Polynomial.aeval c S = _
    rw [hS, ← AlgHom.comp_apply, comp_aeval]
    refine congrArg (fun f => aeval f Q) (funext fun i => ?_)
    by_cases hi : i = j0 <;> simp [hi]
  have h0 : S = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot S ((Set.finite_singleton (0 : ℂ_[p])).infinite_compl.mono ?_)
    intro c hc
    have hc' : c ≠ 0 := hc
    change S.eval c = 0
    rw [hev]
    refine aeval_eq_zero_of_transcendental_neg_sum x k Q hQ _ fun ha => hx ?_
    have e : (-∑ j ∈ Finset.univ.erase k, algebraMap ℂ_[p] Ω (b j) * x j) -
        (-∑ j ∈ Finset.univ.erase k, algebraMap ℂ_[p] Ω (b j + if j = j0 then c else 0) * x j) =
        algebraMap ℂ_[p] Ω c * x j0 := by
      simp only [map_add, add_mul, Finset.sum_add_distrib]
      rw [Finset.sum_eq_single j0 (f := fun j => algebraMap ℂ_[p] Ω (if j = j0 then c else 0) * x j)]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ _⟩) h
    have h5 := (hb'.sub ha).mul (isAlgebraic_algebraMap (A := Ω) c⁻¹)
    rw [e, mul_right_comm, ← map_mul, mul_inv_cancel₀ hc', map_one, one_mul] at h5
    exact h5
  have := hev 0
  rw [h0, Polynomial.eval_zero] at this
  simpa using this.symm

theorem isAlgebraic_coord_of_mem_general_hyperplane (θ x : Fin n → Ω) (k : Fin n) (hk : x k = 1) (hθ : AlgebraicIndependent ℂ_[p] θ)
    (hx : Algebra.trdeg ℂ_[p] (L0.Rat p x) = 1) (h0 : ∑ j, θ j * x j = 0) (j : Fin n) :
    IsAlgebraic (Algebra.adjoin ℂ_[p] (Set.range θ)) (x j) := by
  set M := AlgebraicIndependent.matroid ℂ_[p] Ω with hM
  have hI : M.Indep (Set.range θ) := AlgebraicIndependent.matroid_indep_iff.mpr hθ.to_subtype_range
  have hcl : ∀ (s : Set Ω) (a : Ω), a ∈ M.closure s ↔ IsAlgebraic (Algebra.adjoin ℂ_[p] s) a := fun s a => by
    rw [hM, AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure]
  rw [← hcl]
  by_contra hn
  obtain ⟨hI', hnm⟩ := (hI.notMem_closure_iff (Set.mem_univ _)).mp hn
  have hx1 : M.eRk (Set.range x) ≤ 1 := by
    refine Matroid.eRk_le_iff.mpr fun I hIx hIi => ?_
    have hmem : ∀ a : I, (a : Ω) ∈ L0.Rat p x := fun a => by
      obtain ⟨i, hi⟩ := hIx a.2
      exact IntermediateField.subset_adjoin _ _ ⟨i, k, by rw [hk, div_one, hi]⟩
    have hi2 : AlgebraicIndependent ℂ_[p] fun a : I => (⟨a, hmem a⟩ : L0.Rat p x) :=
      AlgebraicIndependent.of_comp (L0.Rat p x).val (AlgebraicIndependent.matroid_indep_iff.mp hIi)
    have h3 := hi2.cardinalMk_le_trdeg
    rw [hx, Cardinal.le_one_iff_subsingleton] at h3
    exact Set.encard_le_one_iff_subsingleton.mpr (Set.subsingleton_coe I |>.mp h3)
  set S : Set Ω := Set.range x ∪ θ '' (Finset.univ.erase k : Finset (Fin n)) with hS
  have hin : ∀ a ∈ Algebra.adjoin ℂ_[p] S, a ∈ M.closure S := fun a ha =>
    (hcl S a).mpr (isAlgebraic_algebraMap (⟨a, ha⟩ : Algebra.adjoin ℂ_[p] S))
  have hxS : ∀ i, x i ∈ Algebra.adjoin ℂ_[p] S := fun i => Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)
  have htS : ∀ i ∈ Finset.univ.erase k, θ i ∈ Algebra.adjoin ℂ_[p] S := fun i hi =>
    Algebra.subset_adjoin (Or.inr ⟨i, hi, rfl⟩)
  have hsub : insert (x j) (Set.range θ) ⊆ M.closure S := by
    rintro a (rfl | ⟨i, rfl⟩)
    · exact hin _ (hxS j)
    · refine hin _ ?_
      by_cases hi : i = k
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hk, mul_one] at h0
        rw [hi, eq_neg_of_add_eq_zero_left h0]
        exact neg_mem (sum_mem fun l hl => mul_mem (htS l hl) (hxS l))
      · exact htS i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
  have h4 := hI'.encard_le_eRk_of_subset hsub
  rw [Matroid.eRk_closure_eq] at h4
  have h5 := (h4.trans (M.eRk_union_le_eRk_add_encard _ _)).trans
    (add_le_add hx1 (Set.encard_image_le _ _))
  rw [Set.encard_insert_of_notMem hnm, ← Set.image_univ, hθ.injective.encard_image, Set.encard_coe_eq_coe_finsetCard,
    Finset.card_erase_of_mem (Finset.mem_univ k), ← Finset.coe_univ, Set.encard_coe_eq_coe_finsetCard,
    Finset.card_fin] at h5
  have h6 : n + 1 ≤ 1 + (n - 1) := by exact_mod_cast h5
  have := k.pos
  omega

end
end AbsoluteGrothendieck.CrossedProductTowers.GaussHyperplaneBound
