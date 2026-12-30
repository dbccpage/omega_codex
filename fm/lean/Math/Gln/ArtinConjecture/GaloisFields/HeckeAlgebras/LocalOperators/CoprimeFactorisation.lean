import Mathlib
set_option autoImplicit false
open Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BlockSymmetricOperators
variable {R : Type} [CommRing R]

abbrev CoefficientPairIndex (b : ℕ) : Type := Fin (b + 1) ⊕ Fin (b + 1)

def pp (R : Type) [CommRing R] (b : ℕ) : R[X] := (1 - X) ^ (b + 1)
def mm (R : Type) [CommRing R] (b : ℕ) : R[X] := (1 + X) ^ b
def col (R : Type) [CommRing R] (b : ℕ) : CoefficientPairIndex b → R[X] :=
  Sum.elim (fun j => mm R b * X ^ (j.val + 1)) (fun k => pp R b * X ^ k.val)

lemma div_deg (b : ℕ) (h2 : IsUnit (2 : R)) (G : R[X]) (hG : G.natDegree ≤ 2 * b + 1) :
    ∃ r y : R[X], r.natDegree ≤ b ∧ y.natDegree ≤ b ∧ r * (X * mm R b) + y * pp R b = G := by
  nontriviality R
  set m : R[X] := (X - C 1) ^ (b + 1) with hm
  have hmon : m.Monic := (monic_X_sub_C 1).pow _
  have hdm : m.natDegree = b + 1 := by
    rw [hm, (monic_X_sub_C (1 : R)).natDegree_pow, natDegree_X_sub_C, mul_one]
  have hc : IsCoprime m (X * mm R b) := by
    refine IsCoprime.pow_left (IsCoprime.mul_right ⟨-1, 1, by rw [C_1]; ring⟩ (IsCoprime.pow_right ?_))
    obtain ⟨v, hv⟩ := h2
    refine ⟨-C (↑v⁻¹ : R), C (↑v⁻¹ : R), ?_⟩
    have : C (↑v⁻¹ : R) * 2 = 1 := by
      rw [show (2 : R[X]) = C (2 : R) from (map_ofNat C 2).symm, ← C_mul, ← hv, Units.inv_mul, C_1]
    linear_combination (norm := (rw [C_1]; ring)) this
  obtain ⟨a, c, hac⟩ := hc
  have h1 := modByMonic_add_div (c * G) m
  have hr : ((c * G) %ₘ m).natDegree ≤ b := by
    have := natDegree_modByMonic_lt (c * G) hmon (fun h => by rw [h, natDegree_one] at hdm; omega)
    omega
  set r := (c * G) %ₘ m
  set d := (c * G) /ₘ m
  set y := a * G + d * (X * mm R b) with hy
  have he : r * (X * mm R b) + y * m = G := by
    rw [hy]
    linear_combination (norm := ring) (X * mm R b) * h1 + G * hac
  have hyd : y.natDegree ≤ b := by
    by_cases h0 : y = 0
    · simp [h0]
    have e : y * m = G - r * (X * mm R b) := by rw [← he]; ring
    have hd : (y * m).natDegree ≤ 2 * b + 1 := by
      rw [e]
      refine (natDegree_sub_le _ _).trans (max_le hG (natDegree_mul_le.trans ?_))
      have : (X * mm R b).natDegree ≤ b + 1 := by
        refine natDegree_mul_le.trans ?_
        have : (mm R b).natDegree ≤ b := by
          refine natDegree_pow_le.trans ?_
          have : (1 + X : R[X]).natDegree ≤ 1 := by
            refine (natDegree_add_le _ _).trans ?_
            simp
          calc b * (1 + X : R[X]).natDegree ≤ b * 1 := Nat.mul_le_mul_left _ this
            _ = b := mul_one b
        have := natDegree_X_le (R := R)
        omega
      omega
    rw [mul_comm, hmon.natDegree_mul' h0, hdm] at hd
    omega
  refine ⟨r, C ((-1 : R) ^ (b + 1)) * y, hr, (natDegree_C_mul_le _ _).trans hyd, ?_⟩
  have hp : C ((-1 : R) ^ (b + 1)) * pp R b = m := by
    rw [hm, pp, map_pow, ← mul_pow]
    congr 1
    simp
  rw [← he]
  linear_combination (norm := ring) y * hp

lemma sum_split (b : ℕ) (r : R[X]) (hr : r.natDegree ≤ b) (f : ℕ → R[X]) (q : R[X])
    (hf : ∀ a, f a = X ^ a * q) : r * q = ∑ j : Fin (b + 1), C (r.coeff j.val) * f j.val := by
  conv_lhs => rw [r.as_sum_range_C_mul_X_pow' (show r.natDegree < b + 1 by omega), Finset.sum_range, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [hf, mul_assoc]

lemma left_inv (b : ℕ) (h2 : IsUnit (2 : R)) : ∃ F : CoefficientPairIndex b → Fin (2 * b + 2) → R,
    ∀ u v, ∑ k, F u k * (col R b v).coeff k.val = if u = v then 1 else 0 := by
  have h : ∀ k : Fin (2 * b + 2), ∃ g : CoefficientPairIndex b → R, ∑ u, C (g u) * col R b u = X ^ k.val := by
    intro k
    obtain ⟨r, y, hr, hy, he⟩ := div_deg b h2 (X ^ k.val) ((natDegree_X_pow_le _).trans (by omega))
    refine ⟨Sum.elim (fun j => r.coeff j.val) (fun j => y.coeff j.val), ?_⟩
    rw [Fintype.sum_sum_type]
    simp only [col, Sum.elim_inl, Sum.elim_inr]
    rw [← he, sum_split b r hr (fun a => mm R b * X ^ (a + 1)) (X * mm R b) (fun a => by ring),
      sum_split b y hy (fun a => pp R b * X ^ a) (pp R b) (fun a => by ring)]
  choose g hg using h
  let E : Matrix (Fin (2 * b + 2)) (CoefficientPairIndex b) R := fun k u => (col R b u).coeff k.val
  let Gm : Matrix (CoefficientPairIndex b) (Fin (2 * b + 2)) R := fun u k => g k u
  have h1 : E * Gm = 1 := by
    ext k k'
    have := congrArg (fun P : R[X] => P.coeff k.val) (hg k')
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow] at this
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Fin.ext_iff]
    rw [← this]
    exact Finset.sum_congr rfl fun u _ => mul_comm _ _
  have h3 : Gm * E = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv ((finCongr (by omega)).trans finSumFinEquiv.symm)).mp h1
  refine ⟨Gm, fun u v => ?_⟩
  have := congrFun (congrFun h3 u) v
  rwa [Matrix.mul_apply, Matrix.one_apply] at this

variable {A : Type} [CommRing A] [Algebra R A]

lemma unknown_mem (b : ℕ) (h2 : IsUnit (2 : R)) (T : Submodule R A) (z : CoefficientPairIndex b → A)
    (h : ∀ k, (∑ u, C (z u) * (col R b u).map (algebraMap R A)).coeff k ∈ T) (u : CoefficientPairIndex b) : z u ∈ T := by
  obtain ⟨F, hF⟩ := left_inv b h2
  have e : z u = ∑ k : Fin (2 * b + 2), F u k •
      (∑ v, C (z v) * (col R b v).map (algebraMap R A)).coeff k.val := by
    have e1 : ∀ k : ℕ, (∑ v, C (z v) * (col R b v).map (algebraMap R A)).coeff k = ∑ v, (col R b v).coeff k • z v :=
      fun k => by
        rw [finsetSum_coeff]
        exact Finset.sum_congr rfl fun v _ => by rw [coeff_C_mul, coeff_map, Algebra.smul_def, mul_comm]
    simp only [e1, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, hF, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [e]
  exact T.sum_mem fun k _ => T.smul_mem _ (h _)

def pc (R : Type) [CommRing R] (b : ℕ) (j : ℕ) : R := (-1) ^ j * ((b + 1).choose j : R)

lemma modelPolynomial_coeff (b j : ℕ) : (pp R b).coeff j = pc R b j := by
  have : (1 - X : R[X]) = 1 + C (-1 : R) * X := by simp [sub_eq_add_neg]
  rw [pp, this, show (1 + C (-1 : R) * X) ^ (b + 1) = ((1 + X : R[X]) ^ (b + 1)).comp (C (-1 : R) * X) from by simp,
    comp_C_mul_X_coeff, coeff_one_add_X_pow, pc, mul_comm]

lemma map_sum_coeff (f : R[X]) (m : ℕ) (hf : f.natDegree < m) :
    f.map (algebraMap R A) = ∑ j : Fin m, C (algebraMap R A (f.coeff j.val)) * X ^ j.val := by
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow' hf, Finset.sum_range, Polynomial.map_sum]
  exact Finset.sum_congr rfl fun j _ => by simp

theorem gen_core (b : ℕ) (h2 : IsUnit (2 : R)) (S : Subalgebra R A) (p : Fin (b + 2) → A) (r : Fin (b + 1) → A)
    (hp0 : p 0 = 1) (z : CoefficientPairIndex b → A)
    (hz : z = Sum.elim (fun j => p j.succ - algebraMap R A (pc R b (j.val + 1))) (fun k => r k - algebraMap R A (b.choose k.val : R)))
    (hgen : Algebra.adjoin R (Set.range z) = ⊤) (hnil : ∀ u, IsNilpotent (z u))
    (hS : ∀ l, (∑ j, ∑ k, if j.val + k.val = l then p j * r k else 0) ∈ S) : ∀ u, z u ∈ S := by
  set Xp : A[X] := ∑ j : Fin (b + 1), C (z (Sum.inl j)) * X ^ (j.val + 1)
  set Yp : A[X] := ∑ k : Fin (b + 1), C (z (Sum.inr k)) * X ^ k.val
  set P : A[X] := ∑ j : Fin (b + 2), C (p j) * X ^ j.val
  set Q : A[X] := ∑ k : Fin (b + 1), C (r k) * X ^ k.val
  have hP : P = (pp R b).map (algebraMap R A) + Xp := by
    have hd : (pp R b).natDegree < b + 2 := by
      refine Nat.lt_succ_of_le (natDegree_pow_le.trans ?_)
      calc (b + 1) * (1 - X : R[X]).natDegree ≤ (b + 1) * 1 :=
            Nat.mul_le_mul_left _ ((natDegree_sub_le _ _).trans (by simp [natDegree_X_le]))
        _ = b + 1 := mul_one _
    rw [map_sum_coeff _ _ hd, Fin.sum_univ_succ]
    simp only [P, Xp, hz, Sum.elim_inl, modelPolynomial_coeff, Fin.val_zero, Fin.val_succ]
    rw [Fin.sum_univ_succ, hp0]
    simp [pc, sub_mul, Finset.sum_sub_distrib]
  have hQ : Q = (mm R b).map (algebraMap R A) + Yp := by
    have hd : (mm R b).natDegree < b + 1 := by
      refine Nat.lt_succ_of_le (natDegree_pow_le.trans ?_)
      calc b * (1 + X : R[X]).natDegree ≤ b * 1 :=
            Nat.mul_le_mul_left _ ((natDegree_add_le _ _).trans (by simp [natDegree_X_le]))
        _ = b := mul_one _
    rw [map_sum_coeff _ _ hd]
    simp only [Q, Yp, hz, Sum.elim_inr, mm, coeff_one_add_X_pow]
    simp [sub_mul, Finset.sum_sub_distrib]
  have hPQ : ∀ l, (P * Q).coeff l ∈ S := fun l => by
    convert hS l using 1
    simp only [P, Q, Finset.sum_mul_sum, finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [show C (p j) * X ^ j.val * (C (r k) * X ^ k.val) = C (p j * r k) * X ^ (j.val + k.val) by rw [C_mul, pow_add]; ring,
      coeff_C_mul_X_pow]
    simp only [eq_comm]
  have hΔ : ∑ u, C (z u) * (col R b u).map (algebraMap R A) = P * Q - (pp R b * mm R b).map (algebraMap R A) - Xp * Yp := by
    rw [Fintype.sum_sum_type, hP, hQ]
    simp only [col, Sum.elim_inl, Sum.elim_inr, Polynomial.map_mul, Polynomial.map_pow, map_X]
    have e1 : ∑ j : Fin (b + 1), C (z (Sum.inl j)) * ((mm R b).map (algebraMap R A) * X ^ (j.val + 1)) =
        (mm R b).map (algebraMap R A) * Xp := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    have e2 : ∑ k : Fin (b + 1), C (z (Sum.inr k)) * ((pp R b).map (algebraMap R A) * X ^ k.val) =
        (pp R b).map (algebraMap R A) * Yp := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1, e2]; ring
  set I : Ideal A := Ideal.span (Set.range z)
  have hzI : ∀ u, z u ∈ I := fun u => Ideal.subset_span ⟨u, rfl⟩
  let T : ℕ → Subalgebra R A := fun m => (S.map (Ideal.Quotient.mkₐ R (I ^ m))).comap (Ideal.Quotient.mkₐ R (I ^ m))
  have memT : ∀ m a, a ∈ T m ↔ ∃ s ∈ S, a - s ∈ I ^ m := fun m a => by
    simp only [T, Subalgebra.mem_comap, Subalgebra.mem_map, Ideal.Quotient.mkₐ_eq_mk]
    refine exists_congr fun s => and_congr_right fun _ => ?_
    rw [eq_comm, Ideal.Quotient.eq]
  have topT : ∀ m, (∀ u, z u ∈ T m) → ∀ a, a ∈ T m := fun m h a => by
    have : Algebra.adjoin R (Set.range z) ≤ T m := Algebra.adjoin_le (by rintro _ ⟨u, rfl⟩; exact h u)
    exact this (by rw [hgen]; trivial)
  have key : ∀ m, ∀ u, z u ∈ T (m + 1) := by
    intro m
    induction m with
    | zero => exact fun u => (memT _ _).mpr ⟨0, S.zero_mem, by simpa using hzI u⟩
    | succ m ih =>
      have hall := topT _ ih
      have sq : ∀ a ∈ I * I, a ∈ T (m + 1 + 1) := by
        intro a ha
        refine Submodule.mul_induction_on ha (fun x hx y hy => ?_) (fun x y hx hy => (T (m + 1 + 1)).add_mem hx hy)
        obtain ⟨s, hs, hs'⟩ := (memT _ _).mp (hall x)
        obtain ⟨t, ht, ht'⟩ := (memT _ _).mp (hall y)
        refine (memT _ _).mpr ⟨s * t, S.mul_mem hs ht, ?_⟩
        have hsI : s ∈ I := by
          have := I.sub_mem hx (Ideal.pow_le_self (Nat.succ_ne_zero m) hs')
          simpa using this
        rw [show x * y - s * t = (x - s) * y + (y - t) * s by ring]
        exact Ideal.add_mem _ (by rw [pow_succ]; exact Ideal.mul_mem_mul hs' hy)
          (by rw [pow_succ]; exact Ideal.mul_mem_mul ht' hsI)
      refine fun u => unknown_mem b h2 (Subalgebra.toSubmodule (T (m + 1 + 1))) z (fun k => ?_) u
      rw [hΔ, coeff_sub, coeff_sub, coeff_map]
      refine Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) ?_
      · exact (memT _ _).mpr ⟨_, hPQ k, by rw [sub_self]; exact zero_mem _⟩
      · exact (T (m + 1 + 1)).algebraMap_mem _
      · refine sq _ ?_
        simp only [Xp, Yp, Finset.sum_mul_sum, finsetSum_coeff]
        refine Ideal.sum_mem _ fun i _ => Ideal.sum_mem _ fun j _ => ?_
        rw [show C (z (Sum.inl i)) * X ^ (i.val + 1) * (C (z (Sum.inr j)) * X ^ j.val) =
          C (z (Sum.inl i) * z (Sum.inr j)) * X ^ (i.val + 1 + j.val) by rw [C_mul, pow_add]; ring, coeff_C_mul_X_pow]
        split_ifs
        · exact Ideal.mul_mem_mul (hzI _) (hzI _)
        · exact zero_mem _
  obtain ⟨k, hk⟩ : IsNilpotent I := by
    refine (Ideal.FG.isNilpotent_iff_le_nilradical (Submodule.fg_span (Set.finite_range z))).mpr (Ideal.span_le.mpr ?_)
    rintro _ ⟨u, rfl⟩
    exact hnil u
  intro u
  obtain ⟨s, hs, hd⟩ := (memT _ _).mp (key k u)
  rw [pow_succ, hk, Submodule.zero_eq_bot, Ideal.bot_mul, Submodule.mem_bot, sub_eq_zero] at hd
  exact hd ▸ hs

theorem core (b : ℕ) (h2 : IsUnit (2 : R)) (S : Subalgebra R A) (p : Fin (b + 2) → A) (r : Fin (b + 1) → A)
    (hp0 : p 0 = 1) (hnp : ∀ j : Fin (b + 1), IsNilpotent (p j.succ - algebraMap R A (pc R b (j.val + 1))))
    (hnr : ∀ k : Fin (b + 1), IsNilpotent (r k - algebraMap R A (b.choose k.val : R)))
    (hS : ∀ l, (∑ j, ∑ k, if j.val + k.val = l then p j * r k else 0) ∈ S) : (∀ j, p j ∈ S) ∧ ∀ k, r k ∈ S := by
  let z : CoefficientPairIndex b → A := Sum.elim (fun j => p j.succ - algebraMap R A (pc R b (j.val + 1))) (fun k => r k - algebraMap R A (b.choose k.val : R))
  set A' := Algebra.adjoin R (Set.range z)
  have hzA : ∀ u, z u ∈ A' := fun u => Algebra.subset_adjoin ⟨u, rfl⟩
  have hp : ∀ j, p j ∈ A' := by
    refine Fin.cases (by rw [hp0]; exact A'.one_mem) fun j => ?_
    simpa [z] using A'.add_mem (hzA (Sum.inl j)) (A'.algebraMap_mem (pc R b (j.val + 1)))
  have hr : ∀ k, r k ∈ A' := fun k => by
    simpa [z] using A'.add_mem (hzA (Sum.inr k)) (A'.algebraMap_mem (b.choose k.val : R))
  have h := gen_core b h2 (S.comap A'.val) (fun j => ⟨p j, hp j⟩) (fun k => ⟨r k, hr k⟩) (Subtype.ext hp0)
    (fun u => ⟨z u, hzA u⟩) (by funext u; rcases u with j | k <;> rfl)
    (by
      refine Subalgebra.map_injective (f := A'.val) Subtype.val_injective ?_
      rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val, ← Set.range_comp]
      rfl)
    (fun u => by
      rcases u with j | k
      · obtain ⟨e, he⟩ := hnp j; exact ⟨e, Subtype.ext (by simpa [z] using he)⟩
      · obtain ⟨e, he⟩ := hnr k; exact ⟨e, Subtype.ext (by simpa [z] using he)⟩)
    (fun l => by
      rw [Subalgebra.mem_comap, map_sum]
      convert hS l using 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [apply_ite A'.val, map_zero]
      rfl)
  refine ⟨fun j => ?_, fun k => ?_⟩
  · induction j using Fin.cases with
    | zero => rw [hp0]; exact S.one_mem
    | succ j => simpa [z] using S.add_mem (h (Sum.inl j)) (S.algebraMap_mem (pc R b (j.val + 1)))
  · simpa [z] using S.add_mem (h (Sum.inr k)) (S.algebraMap_mem (b.choose k.val : R))

end ArtinGaloisProofs.BlockSymmetricOperators
