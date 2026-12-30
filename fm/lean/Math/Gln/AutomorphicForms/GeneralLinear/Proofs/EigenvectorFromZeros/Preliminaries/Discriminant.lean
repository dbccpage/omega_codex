import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AlgebraicAnalyticLemmas

open MvPolynomial

noncomputable section
namespace GeneralLinearForms.Proofs₂.EigenvectorDiscriminant

variable (m : ℕ)

abbrev E (i : Fin m) : MvPolynomial (Fin m) ℂ := esymm (Fin m) ℂ (i.val + 1)

abbrev w (i : Fin m) : ℕ := i.val + 1

def D : MvPolynomial (Fin m) ℂ := ∏ i : Fin m, ∏ j ∈ Finset.univ.erase i, (X i - X j)

lemma esymm_hom (n : ℕ) : (esymm (Fin m) ℂ n).IsHomogeneous n := by
  rw [esymm]
  refine IsHomogeneous.sum _ _ _ fun t ht => ?_
  have h := IsHomogeneous.prod t (fun i => (X i : MvPolynomial (Fin m) ℂ)) (fun _ => 1)
    (fun i _ => isHomogeneous_X ℂ i)
  simpa [(Finset.mem_powersetCard.1 ht).2] using h

lemma D_hom : (D m).IsHomogeneous (∑ i : Fin m, ∑ _j ∈ Finset.univ.erase i, 1) := by
  refine IsHomogeneous.prod _ _ _ fun i _ => IsHomogeneous.prod _ _ _ fun j _ => ?_
  exact (isHomogeneous_X ℂ i).sub (isHomogeneous_X ℂ j)

lemma D_ne : D m ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j hj => ?_
  rw [sub_ne_zero]
  exact fun h => (Finset.ne_of_mem_erase hj) (X_injective h).symm

lemma D_symm : (D m).IsSymmetric := by
  intro e
  simp only [D, map_prod, map_sub, rename_X]
  refine Fintype.prod_equiv e _ _ fun i => ?_
  refine Finset.prod_bij (fun j _ => e j) ?_ ?_ ?_ ?_
  · intro j hj
    simpa using Finset.ne_of_mem_erase hj
  · intro a _ b _ h
    exact e.injective h
  · intro b hb
    refine ⟨e.symm b, ?_, by simp⟩
    have := Finset.ne_of_mem_erase hb
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    intro h
    exact this (by rw [← h]; simp)
  · intro j _
    rfl

lemma mono_hom (s : Fin m →₀ ℕ) (c : ℂ) :
    (aeval (E m) (monomial s c)).IsHomogeneous (Finsupp.weight (w m) s) := by
  rw [aeval_monomial]
  have h1 : (algebraMap ℂ (MvPolynomial (Fin m) ℂ) c).IsHomogeneous 0 := isHomogeneous_C _ c
  have h2 : (s.prod fun i k => E m i ^ k).IsHomogeneous (Finsupp.weight (w m) s) := by
    rw [Finsupp.weight_apply, Finsupp.prod, Finsupp.sum]
    refine IsHomogeneous.prod _ _ _ fun i _ => ?_
    have := (esymm_hom m (i.val + 1)).pow (s i)
    simpa [mul_comm] using this
  simpa using h1.mul h2

lemma comp_comm (d : ℕ) (Q : MvPolynomial (Fin m) ℂ) :
    homogeneousComponent d (aeval (E m) Q) = aeval (E m) (weightedHomogeneousComponent (w m) d Q) := by
  induction Q using MvPolynomial.induction_on' with
  | monomial s c =>
    have h1 := mono_hom m s c
    have h2 : (monomial s c : MvPolynomial (Fin m) ℂ).IsWeightedHomogeneous (w m)
        (Finsupp.weight (w m) s) := isWeightedHomogeneous_monomial _ _ _ rfl
    rw [weightedHomogeneousComponent_of_mem h2, homogeneousComponent_of_mem h1]
    split_ifs <;> simp
  | add p q hp hq => simp only [map_add, hp, hq]

theorem main : GeneralLinearForms.EigenvectorFromZeros.St_disc := by
  intro m
  obtain ⟨Q, hQ⟩ := esymmAlgHom_surjective (σ := Fin m) (n := m) ℂ (by simp) ⟨D m, D_symm m⟩
  have hQ' : aeval (E m) Q = D m := by
    rw [← esymmAlgHom_apply, hQ]
  set d := ∑ i : Fin m, ∑ _j ∈ Finset.univ.erase i, 1 with hd
  have hP : aeval (E m) (weightedHomogeneousComponent (w m) d Q) = D m := by
    rw [← comp_comm, hQ', homogeneousComponent_of_mem (D_hom m), if_pos rfl]
  refine ⟨weightedHomogeneousComponent (w m) d Q, d, ?_,
    weightedHomogeneousComponent_isWeightedHomogeneous _ _, fun β => ?_⟩
  · intro h
    rw [h, map_zero] at hP
    exact D_ne m hP.symm
  · have h1 : eval (fun i : Fin m => (Finset.univ.val.map β).esymm (i.val + 1))
        (weightedHomogeneousComponent (w m) d Q) = eval β (D m) := by
      rw [← hP]
      have : (fun i : Fin m => (Finset.univ.val.map β).esymm (i.val + 1)) =
          fun i => aeval β (E m i) := by
        funext i
        rw [aeval_esymm_eq_multiset_esymm]
      rw [this, ← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
      simp only [RingHom.coe_coe]
      rw [← comp_aeval_apply]
    rw [h1]
    simp only [D, map_prod, map_sub, eval_X, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true, sub_eq_zero, Function.Injective]
    push Not
    constructor
    · rintro ⟨i, j, hne, h⟩
      exact ⟨i, j, h, hne.symm⟩
    · rintro ⟨i, j, h, hne⟩
      exact ⟨i, j, hne.symm, h⟩

end GeneralLinearForms.Proofs₂.EigenvectorDiscriminant
