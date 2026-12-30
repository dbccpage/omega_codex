import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TrisecantLemma.LinearDisjointness

noncomputable section

open TensorProduct

namespace PadicSections.G.ThirdPlaceNotInSpan

theorem swap_inj {k R S L : Type} [CommRing k] [CommRing R] [Algebra k R] [CommRing S]
    [Algebra k S] [CommRing L] [Algebra k L] (f : R →ₐ[k] L) (g : S →ₐ[k] L)
    (h : Function.Injective (Algebra.TensorProduct.productMap f g)) :
    Function.Injective (Algebra.TensorProduct.productMap g f) := by
  have e : ∀ z, Algebra.TensorProduct.productMap g f z =
      Algebra.TensorProduct.productMap f g (Algebra.TensorProduct.comm k S R z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [Algebra.TensorProduct.productMap_apply_tmul, mul_comm]
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  intro z w hzw
  rw [e, e] at hzw
  exact (Algebra.TensorProduct.comm k S R).injective (h hzw)

theorem nin {k F L : Type} [Field k] [Field F] [Algebra k F] [Field L] [Algebra k L]
    (h0 h1 : F →ₐ[k] L) (hinj : Function.Injective (Algebra.TensorProduct.productMap h0 h1))
    (dr : Derivation k F F) {n : ℕ} (b : Fin n → F) (hb : LinearIndependent k b) (hn : 3 ≤ n)
    (j1 j2 : Fin n) (hW : b j1 * dr (b j2) ≠ b j2 * dr (b j1)) :
    (fun j => h0 (b j)) ∉
      Submodule.span L {(fun j => h1 (b j)), (fun j => h1 (dr (b j)))} := by
  intro hm
  obtain ⟨x, y, hxy⟩ := Submodule.mem_span_pair.1 hm
  have hj12 : j1 ≠ j2 := by rintro rfl; exact hW rfl
  obtain ⟨j3, h31, h32⟩ : ∃ j3, j3 ≠ j1 ∧ j3 ≠ j2 := by
    by_contra hcon
    push Not at hcon
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ {j1, j2} := by
      intro j _
      by_cases h : j = j1
      · simp [h]
      · simp [hcon j h]
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have := h1.trans Finset.card_le_two
    omega
  have e : ∀ j, h0 (b j) = x * h1 (b j) + y * h1 (dr (b j)) := fun j => by
    have := congrFun hxy j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  let a : Fin 3 → F := ![b j1, b j2, b j3]
  have ha : LinearIndependent k a := by
    have h21 := hj12.symm
    have h13 := h31.symm
    have h23 := h32.symm
    have hinjf : Function.Injective (![j1, j2, j3] : Fin 3 → Fin n) := by
      intro i i' hii
      fin_cases i <;> fin_cases i' <;> simp_all
    have := hb.comp _ hinjf
    convert this using 1
    funext i
    fin_cases i <;> rfl
  let s : Fin 3 → F := ![b j2 * dr (b j3) - b j3 * dr (b j2), b j3 * dr (b j1) - b j1 * dr (b j3),
    b j1 * dr (b j2) - b j2 * dr (b j1)]
  have hsum : ∑ i, h0 (a i) * h1 (s i) = 0 := by
    simp only [Fin.sum_univ_three, a, s, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_sub, map_mul]
    rw [e j1, e j2, e j3]
    ring
  have := PadicSections.G.LinearRelationDescent.eq_zero_of_linearIndependent_of_sum_mul_eq_zero h0 h1 hinj a ha s hsum 2
  apply hW
  simp only [s, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at this
  exact sub_eq_zero.1 this

theorem nin2 {k F K L : Type} [Field k] [Field F] [Algebra k F] [Field K] [Algebra k K] [Field L]
    [Algebra k L] (ψ : K →ₐ[k] L) (g : F →ₐ[k] L)
    (hinj : Function.Injective (Algebra.TensorProduct.productMap ψ g))
    {n : ℕ} (b : Fin n → F) (hb : LinearIndependent k b) (hn : 4 ≤ n)
    (v : Fin 4 → Fin n → K) (c : Fin 4 → K) (hc : c ≠ 0) (hrel : ∀ j, ∑ r, c r * v r j = 0)
    (lam : Fin 4 → L) (hP : ∀ j, g (b j) = ∑ r, lam r * ψ (v r j)) : False := by
  have hdep : ¬ LinearIndependent K v := by
    intro hli
    apply hc
    have := Fintype.linearIndependent_iff.1 hli c (by
      funext j
      simpa [Finset.sum_apply, smul_eq_mul] using hrel j)
    funext r
    exact this r
  have hlt : Submodule.span K (Set.range v) ≠ ⊤ := by
    intro htop
    have h1 : (Set.range v).finrank K < 4 := by
      have := finrank_range_le_card (R := K) v
      rw [Fintype.card_fin] at this
      rcases this.lt_or_eq with h | h
      · exact h
      · exact absurd (linearIndependent_iff_card_eq_finrank_span.2
          (by rw [Fintype.card_fin]; exact h.symm)) hdep
    have h2 : (Set.range v).finrank K = n := by
      unfold Set.finrank
      rw [htop, finrank_top, Module.finrank_fin_fun]
    omega
  obtain ⟨f, hf0, hfk⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hlt)
  let μ : Fin n → K := fun j => f (fun i => if j = i then 1 else 0)
  have hfx : ∀ x, f x = ∑ j, x j * μ j := fun x => by
    rw [LinearMap.pi_apply_eq_sum_univ f x]
    rfl
  have hfv : ∀ r, ∑ j, v r j * μ j = 0 := fun r => by
    rw [← hfx]
    exact hfk (Submodule.subset_span ⟨r, rfl⟩)
  have hsum : ∑ j, g (b j) * ψ (μ j) = 0 := by
    simp only [hP, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro r _
    have : ∑ j, lam r * ψ (v r j) * ψ (μ j) = lam r * ψ (∑ j, v r j * μ j) := by
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]
      ring
    rw [this, hfv r, map_zero, mul_zero]
  have hμ := PadicSections.G.LinearRelationDescent.eq_zero_of_linearIndependent_of_sum_mul_eq_zero g ψ (swap_inj ψ g hinj) b hb μ hsum
  refine hf0 (LinearMap.ext fun x => ?_)
  rw [hfx, LinearMap.zero_apply]
  simp [hμ]

end PadicSections.G.ThirdPlaceNotInSpan
