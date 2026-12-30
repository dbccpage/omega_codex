import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.HeckeOperators.BidegreeShift

open Finset
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeOperatorTranslateSum
open GeneralLinearForms.EigenvectorFromZeros

variable {m : ℕ}

abbrev MonomialShiftOperator (m : ℕ) (n : Fin m ⊕ Fin m →₀ ℕ) (F : ExponentVectorPair m → ℂ) : ExponentVectorPair m → ℂ := (L2 m).foldr (fun i G => (BidegreeShiftOperator m i)^[n i] G) F

theorem monomialShiftOperator_eq_zero (n : Fin m ⊕ Fin m →₀ ℕ) (F : ExponentVectorPair m → ℂ) (l : ExponentVectorPair m) (h : ∀ x, deg x = deg l - WW (L2 m) n → F x = 0) : MonomialShiftOperator m n F l = 0 := by
  have L := loc_fold (BidegreeShiftOperator m) loc_E n (L2 m)
  have := L.2 F 0 l h
  rw [L.1] at this
  exact this

theorem pure_ne (hp : St_p2n) (P : MvPolynomial (Fin m ⊕ Fin m) ℂ) (hP : P ≠ 0) (s : ExponentVectorPair m → ℂ) (h0 : s 0 = 1)
    (hng : ∀ x : ExponentVectorPair m, ((∃ i, x.1 i < 0) ∨ ∃ i, x.2 i < 0) → s x = 0) : ∃ l, peL (L2 m) (BidegreeShiftOperator m) P s l ≠ 0 := by
  have hne : P.support.Nonempty := by rwa [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]
  obtain ⟨n₀, hn₀, hmin⟩ := exists_min_image P.support (fun n : Fin m ⊕ Fin m →₀ ℕ => toLex (WW (L2 m) n)) hne
  set J := P.support.filter fun n : Fin m ⊕ Fin m →₀ ℕ => WW (L2 m) n = WW (L2 m) n₀ with hJ
  set P₀ : MvPolynomial (Fin m ⊕ Fin m) ℂ := ∑ n ∈ J, MvPolynomial.monomial n (P.coeff n) with hP₀
  have co : ∀ n, P₀.coeff n = if n ∈ J then P.coeff n else 0 := fun n => by
    rw [hP₀, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [sum_ite_eq' J n]
  have sp : P₀.support = J := by
    ext n
    rw [MvPolynomial.mem_support_iff, co]
    constructor
    · intro h; by_contra h'; exact h (if_neg h')
    · intro h; rw [if_pos h]; exact MvPolynomial.mem_support_iff.1 (mem_filter.1 h).1
  have ne0 : P₀ ≠ 0 := fun h => by
    have : n₀ ∈ P₀.support := by rw [sp]; exact mem_filter.2 ⟨hn₀, rfl⟩
    rw [h] at this; simp at this
  obtain ⟨l, hl⟩ := hp m P₀ ne0
  refine ⟨l, ?_⟩
  have e0 : peL (L2 m) (BidegreeShiftOperator m) P₀ (dd m) l = ∑ n ∈ J, P.coeff n * MonomialShiftOperator m n (dd m) l := by
    unfold peL; rw [sp]
    exact sum_congr rfl fun n hn => by rw [co, if_pos hn]
  have dl : deg l = WW (L2 m) n₀ := by
    by_contra h
    apply hl
    show peL (L2 m) (BidegreeShiftOperator m) P₀ (dd m) l = 0
    rw [e0]
    refine sum_eq_zero fun n hn => ?_
    rw [monomialShiftOperator_eq_zero n (dd m) l fun x hx => ?_, mul_zero]
    rw [(mem_filter.1 hn).2] at hx
    have : x ≠ 0 := fun e => h (by rw [e] at hx; have h2 : deg (0 : ExponentVectorPair m) = 0 := by simp [deg]
                                   rw [h2] at hx; exact (sub_eq_zero.1 hx.symm))
    by_cases h1 : x.1 = 0
    · have h2 : x.2 ≠ 0 := fun e => this (Prod.ext h1 e)
      simp [d0, h2]
    · simp [d0, h1]
  have e1 : peL (L2 m) (BidegreeShiftOperator m) P s l = ∑ n ∈ J, P.coeff n * MonomialShiftOperator m n (dd m) l := by
    unfold peL
    rw [hJ, sum_filter]
    refine sum_congr rfl fun n hn => ?_
    split_ifs with hw
    · congr 1
      refine (loc_fold (BidegreeShiftOperator m) loc_E n (L2 m)).2 s (dd m) l fun x hx => ?_
      rw [hw, dl, sub_self] at hx
      by_cases hx' : (∃ i, x.1 i < 0) ∨ ∃ i, x.2 i < 0
      · rw [hng x hx']
        have : x.1 ≠ 0 ∨ x.2 ≠ 0 := by
          rcases hx' with ⟨i, hi⟩ | ⟨i, hi⟩
          · exact Or.inl fun e => by rw [e] at hi; simp at hi
          · exact Or.inr fun e => by rw [e] at hi; simp at hi
        rcases this with h | h <;> simp [d0, h]
      · push Not at hx'
        have a1 : x.1 = 0 := zero_of hx'.1 (congrArg Prod.fst hx)
        have a2 : x.2 = 0 := zero_of hx'.2 (congrArg Prod.snd hx)
        have : x = 0 := Prod.ext a1 a2
        rw [this, h0]; show (1 : ℂ) = d0 (0 : Fin m → ℤ) * d0 (0 : Fin m → ℤ); simp [d0]
    · refine mul_eq_zero_of_right _ (monomialShiftOperator_eq_zero n s l fun x hx => ?_)
      rw [dl] at hx
      have hlt : toLex (WW (L2 m) n₀) < toLex (WW (L2 m) n) := lt_of_le_of_ne (hmin n hn) fun e => hw (toLex.injective e).symm
      rcases Prod.Lex.toLex_lt_toLex.1 hlt with h | ⟨h, h'⟩
      · refine hng x (Or.inl (neg_of ?_))
        have := congrArg Prod.fst hx
        simp only [deg, Prod.fst_sub] at this
        rw [this]; linarith
      · refine hng x (Or.inr (neg_of ?_))
        have := congrArg Prod.snd hx
        simp only [deg, Prod.snd_sub] at this
        rw [this]; linarith
  rw [e1, ← e0]
  exact hl

end GeneralLinearForms.Proofs₂.HeckeOperatorTranslateSum
