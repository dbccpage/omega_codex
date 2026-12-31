import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.SolutionDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CayleyHamiltonChart
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal
variable {n : ℕ}

theorem exists_smul {R : Type} [CommRing R] {x : R} {A e : Mat n R}
    (he : e ∈ Ideal.span {x} • (Algebra.adjoin R {A}).toSubmodule) : ∃ b ∈ Algebra.adjoin R {A}, e = x • b := by
  refine Submodule.smul_induction_on he (fun r hr b hb => ?_) fun a b ha hb => ?_
  · obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    exact ⟨s • b, Subalgebra.smul_mem _ hb s, by rw [smul_smul, mul_comm]⟩
  · obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    exact ⟨a' + b', add_mem ha' hb', (smul_add _ _ _).symm⟩
theorem exists_poly {R : Type} [CommRing R] {A b : Mat n R} (hb : b ∈ Algebra.adjoin R {A}) :
    ∃ q : Polynomial R, Polynomial.aeval (A - 1) q = b := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hb
  obtain ⟨q, rfl⟩ := hb
  refine ⟨q.comp (Polynomial.X + 1), ?_⟩
  rw [Polynomial.aeval_comp]
  simp
theorem natDegree_lt {R : Type} [CommRing R] [Nontrivial R] (A : Mat n R) (q : Polynomial R) :
    (q %ₘ A.charpoly).natDegree < n + 1 := by
  have hd : A.charpoly.natDegree = n + 1 := by simp
  have h := Polynomial.natDegree_modByMonic_lt q (Matrix.charpoly_monic A) (fun h => by rw [h, Polynomial.natDegree_one] at hd; omega)
  omega
theorem smul_aeval {R : Type} [CommRing R] [Nontrivial R] (A : Mat n R) (x : R) (q : Polynomial R) :
    x • Polynomial.aeval A q = ∑ i : Fin (n + 1), (x * (q %ₘ A.charpoly).coeff i) • A ^ i.1 := by
  rw [← Polynomial.aeval_modByMonic_eq_self_of_root (Matrix.aeval_self_charpoly A) (p := q),
    Polynomial.aeval_eq_sum_range' (natDegree_lt A q), Finset.smul_sum, Finset.sum_range]
  simp only [mul_smul]

theorem exists_chart {R : Type} [CommRing R] [Nontrivial R] {x : R} {A e : Mat n R}
    (he : e ∈ Ideal.span {x} • (Algebra.adjoin R {A}).toSubmodule) :
    ∃ a : Fin (n + 1) → R, e = ∑ i, (x * a i) • (A - 1) ^ i.1 := by
  obtain ⟨b, hb, rfl⟩ := exists_smul he
  obtain ⟨q, rfl⟩ := exists_poly hb
  exact ⟨_, smul_aeval (A - 1) x q⟩

end ArtinAllFieldsProofs.CayleyHamiltonChart
