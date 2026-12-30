import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.PrincipalSeriesInjectivity
open _root_.ArtinAllFields.EF.Sh MvPolynomial

theorem aeval_symm {B : Type} [CommRing B] {N : ℕ} {a b : Fin N → B} (h : ∀ i, esym a i = esym b i)
    {P : MvPolynomial (Fin N) B} (hP : P.IsSymmetric) : MvPolynomial.eval a P = MvPolynomial.eval b P := by
  obtain ⟨Q, hQ⟩ := esymmAlgHom_surjective (σ := Fin N) (R := B) (n := N) (by simp) ⟨P, hP⟩
  have e : P = aeval (fun i : Fin N => esymm (Fin N) B (i + 1)) Q := by
    have := congrArg Subtype.val hQ
    rwa [esymmAlgHom_apply, eq_comm] at this
  have ev : ∀ c : Fin N → B, MvPolynomial.eval c P = MvPolynomial.eval (fun i => esym c i) Q := fun c => by
    rw [e]
    clear hQ e
    induction Q using MvPolynomial.induction_on with
    | C r => simp
    | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
    | mul_X f i hf => rw [map_mul, map_mul, map_mul, hf, aeval_X, eval_X]; congr 1; simp [esymm, esym]
  rw [ev a, ev b]
  exact congrArg (fun f => MvPolynomial.eval f Q) (funext h)

variable {R A ι : Type} [CommRing R] [CommRing A] [Algebra R A] [Fintype ι] {N : ℕ} (X : ι → Fin N → A) (x : ι → Fin N → R)

def symIdeal : Ideal A := Ideal.span (Set.range fun a : ι × Fin N => esym (X a.1) a.2 - algebraMap R A (esym (x a.1) a.2))

def semiDisc : A := ∏ j, ∏ i ∈ (Finset.univ : Finset (Fin N)).offDiag, (algebraMap R A (x j i.1) - X j i.2)

theorem esym_map {B : Type} [CommRing B] (f : A →+* B) (a : Fin N → A) (i : Fin N) : esym (fun k => f (a k)) i = f (esym a i) := by
  simp [esym, map_sum, map_prod]

theorem mk_symm (j : ι) {P : MvPolynomial (Fin N) (A ⧸ symIdeal X x)} (hP : P.IsSymmetric) :
    MvPolynomial.eval (fun i => Ideal.Quotient.mk _ (X j i)) P = MvPolynomial.eval (fun i => Ideal.Quotient.mk _ (algebraMap R A (x j i))) P := by
  refine aeval_symm (fun i => ?_) hP
  rw [esym_map, esym_map]
  refine Ideal.Quotient.eq.2 ?_
  rw [esym_map]
  exact Ideal.subset_span ⟨(j, i), rfl⟩

theorem sum_semiDisc : (∑ σ : ι → Equiv.Perm (Fin N), semiDisc (fun j => X j ∘ σ j) x) - algebraMap R A (disc x) ∈ symIdeal X x := by
  rw [← Ideal.Quotient.eq]
  have e : (∑ σ : ι → Equiv.Perm (Fin N), semiDisc (fun j => X j ∘ σ j) x) =
      ∏ j, ∑ σ : Equiv.Perm (Fin N), ∏ i ∈ (Finset.univ : Finset (Fin N)).offDiag, (algebraMap R A (x j i.1) - X j (σ i.2)) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]; rfl
  rw [e, disc]
  simp only [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  let q : A →+* A ⧸ symIdeal X x := Ideal.Quotient.mk _
  let P : MvPolynomial (Fin N) (A ⧸ symIdeal X x) :=
    ∑ σ : Equiv.Perm (Fin N), ∏ i ∈ (Finset.univ : Finset (Fin N)).offDiag, (C (q (algebraMap R A (x j i.1))) - MvPolynomial.X (σ i.2))
  have hP : P.IsSymmetric := fun τ => by
    simp only [P, map_sum, map_prod, map_sub, rename_C, rename_X]
    exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => rfl
  have h := mk_symm X x j hP
  simp only [P, map_sum, map_prod, map_sub, eval_C, eval_X, q] at h
  simp only [map_sum, map_prod, map_sub]
  rw [h, Finset.sum_eq_single 1]
  · rfl
  · intro σ _ hσ
    obtain ⟨k, hk⟩ : ∃ k, σ k ≠ k := by
      by_contra! c; exact hσ (Equiv.ext c)
    exact Finset.prod_eq_zero (i := (σ k, k)) (by simp [hk]) (sub_self _)
  · simp

theorem semiDisc_kill (j : ι) (l : Fin N) : semiDisc X x * (X j l - algebraMap R A (x j l)) ∈ symIdeal X x := by
  have h0 : ∏ k, (algebraMap R A (x j l) - X j k) ∈ symIdeal X x := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    let q : A →+* A ⧸ symIdeal X x := Ideal.Quotient.mk _
    let P : MvPolynomial (Fin N) (A ⧸ symIdeal X x) := ∏ k, (C (q (algebraMap R A (x j l))) - MvPolynomial.X k)
    have hP : P.IsSymmetric := fun τ => by
      simp only [P, map_prod, map_sub, rename_C, rename_X]
      exact Fintype.prod_equiv τ _ _ fun k => rfl
    have h := mk_symm X x j hP
    simp only [P, map_prod, map_sub, eval_C, eval_X, q] at h
    simp only [map_prod, map_sub]
    rw [h]
    exact Finset.prod_eq_zero (Finset.mem_univ l) (sub_self _)
  refine Ideal.mem_of_dvd _ ?_ h0
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l), mul_comm (semiDisc X x), show X j l - algebraMap R A (x j l) =
    (algebraMap R A (x j l) - X j l) * (-1) by ring, mul_assoc]
  refine mul_dvd_mul_left _ (dvd_mul_of_dvd_right ?_ _)
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
  rw [show (∏ k ∈ Finset.univ.erase l, (algebraMap R A (x j l) - X j k)) =
    ∏ i ∈ (Finset.univ.erase l).image (fun k => (l, k)), (algebraMap R A (x j i.1) - X j i.2) from
      (Finset.prod_image (f := fun i : Fin N × Fin N => algebraMap R A (x j i.1) - X j i.2) (g := fun k => (l, k))
        fun a _ b _ e => congrArg Prod.snd e).symm]
  refine Finset.prod_dvd_prod_of_subset _ _ _ fun i hi => ?_
  simp only [Finset.mem_image, Finset.mem_erase] at hi
  obtain ⟨k, ⟨hk, -⟩, rfl⟩ := hi
  simp [hk.symm]

end ArtinAllFieldsProofs.PrincipalSeriesInjectivity
