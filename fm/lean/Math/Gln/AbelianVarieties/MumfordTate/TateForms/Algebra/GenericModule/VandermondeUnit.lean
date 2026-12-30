import Mathlib

open Matrix
noncomputable section
namespace MumfordTateTateForms.LU

theorem blockDiagonal_mulVec_apply₂ {K β G : Type} [CommRing K] [Fintype β] [Fintype G] [DecidableEq G]
    (F : G → Matrix β β K) (w : β × G → K) (i : β) (s : G) :
    (Matrix.blockDiagonal F *ᵥ w) (i, s) = ∑ j, F s i j * w (j, s) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single s]
  · simp
  · intro s' _ hs'
    simp [Ne.symm hs']
  · simp

theorem isUnit_block_vandermonde {K V β : Type} [Field K] [CharZero K] [Fintype V] [DecidableEq V] [Fintype β]
    [DecidableEq β] (e : V → ℕ) (a : V → K)
    (M : Matrix (β × ∀ v, Fin (e v)) (β × ∀ v, Fin (e v)) K)
    (hM : ∀ i s x m, M (i, s) (x, m) = if i = x then MvPolynomial.eval (fun v => a v + ((s v : ℕ) : K))
      (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun v => (m v : ℕ)) 1) else 0) :
    IsUnit M := by
  classical
  rw [← Matrix.mulVec_injective_iff_isUnit]
  have key : ∀ d, M *ᵥ d = 0 → d = 0 := by
    intro d hd
    funext ⟨i, m⟩
    let mf : (∀ v, Fin (e v)) → (V →₀ ℕ) := fun m => Finsupp.equivFunOnFinite.symm fun v => (m v : ℕ)
    have hmf : ∀ m₁ m₂, mf m₁ = mf m₂ ↔ m₁ = m₂ := by
      intro m₁ m₂
      constructor
      · intro h
        funext v
        apply Fin.ext
        have := congrArg (fun g : V →₀ ℕ => g v) h
        simpa [mf] using this
      · rintro rfl; rfl
    let P : MvPolynomial V K := ∑ m', MvPolynomial.monomial (mf m') (d (i, m'))
    have hMd : ∀ s, (M *ᵥ d) (i, s) = ∑ m', MvPolynomial.eval (fun v => a v + ((s v : ℕ) : K))
        (MvPolynomial.monomial (mf m') 1) * d (i, m') := by
      intro s
      simp only [Matrix.mulVec, dotProduct]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
      · simp [hM, mf]
      · intro x _ hx
        simp [hM, Ne.symm hx]
      · simp
    have hPe : ∀ s, MvPolynomial.eval (fun v => a v + ((s v : ℕ) : K)) P = (M *ᵥ d) (i, s) := by
      intro s
      rw [hMd, map_sum]
      refine Finset.sum_congr rfl fun m' _ => ?_
      rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, one_mul, mul_comm]
    have hP : P = 0 := by
      refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P
        (fun v => (Finset.range (e v)).image fun n : ℕ => a v + (n : K)) ?_ ?_
      · intro v
        rw [Finset.card_image_of_injective _ (fun n n' h => by simpa using h), Finset.card_range]
        rw [MvPolynomial.degreeOf_lt_iff ((Nat.zero_le _).trans_lt (m v).isLt)]
        intro mm hmm
        have h5 := MvPolynomial.support_sum hmm
        rw [Finset.mem_biUnion] at h5
        obtain ⟨m', -, hm'⟩ := h5
        have h6 := MvPolynomial.support_monomial_subset hm'
        rw [Finset.mem_singleton] at h6
        subst h6
        simp [mf]
      · intro x hx
        choose n hn hxn using fun v => Finset.mem_image.mp (hx v)
        have hx' : x = fun v => a v + (((⟨n v, Finset.mem_range.mp (hn v)⟩ : Fin (e v)) : ℕ) : K) := by
          funext v; exact (hxn v).symm
        rw [hx']
        refine (hPe fun v => ⟨n v, Finset.mem_range.mp (hn v)⟩).trans ?_
        rw [hd]; rfl
    have hc := congrArg (fun q : MvPolynomial V K => q.coeff (mf m)) hP
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hmf] at hc
    simpa using hc
  intro d d' h
  have := key (d - d') (by rw [Matrix.mulVec_sub, h, sub_self])
  exact sub_eq_zero.mp this

end MumfordTateTateForms.LU
