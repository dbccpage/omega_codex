import Gln.ForMathlib.NumberTheory.SphericalFunctions.Laurent
import Gln.ForMathlib.Compatibility.MemLp

open Finset MvPolynomial

namespace Science.SphericalFunctions

variable {A : Type*} [CommRing A] {n : ℕ} (t : A) {x : Fin n → (AddMonoidAlgebra A (Fin n → ℤ))ˣ}

theorem prod_zpow_eq_single (hx : ∀ i, (x i).1 = AddMonoidAlgebra.single (Pi.single i 1) 1)
    (m : Fin n → ℤ) : (∏ i, x i ^ m i).1 = AddMonoidAlgebra.single m 1 := by
  let φ := (AddMonoidAlgebra.of A (Fin n → ℤ)).toHomUnits
  have h (i) : x i = φ (Multiplicative.ofAdd (Pi.single i 1)) := Units.ext (hx i)
  simp only [h, ← map_zpow, ← map_prod, ← ofAdd_zsmul, ← ofAdd_sum, ← Pi.single_smul, smul_eq_mul,
    mul_one, univ_sum_single]
  rfl

private theorem coeff_shift (hx : ∀ i, (x i).1 = AddMonoidAlgebra.single (Pi.single i 1) 1)
    (N : ℤ) (p : MvPolynomial (Fin n) A) (m : Fin n → ℤ) :
    (((∏ i, x i) ^ (-N)).1 * eval (fun i => (x i).1) (map (algebraMap A _) p)).coeff m =
      if ∀ i, 0 ≤ m i + N then p.coeff (Finsupp.equivFunOnFinite.symm fun i => (m i + N).toNat)
      else 0 := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
    split_ifs <;> simp
  | monomial d a =>
    have h : ((∏ i, x i) ^ (-N)).1 * eval (fun i => (x i).1) (map (algebraMap A _) (monomial d a)) =
        AddMonoidAlgebra.single (fun i => d i - N) a := by
      rw [map_monomial, eval_monomial, Finsupp.prod_fintype _ _ (by simp), mul_left_comm,
        ← Algebra.smul_def, ← mul_one a, ← smul_eq_mul, ← AddMonoidAlgebra.smul_single,
        ← prod_zpow_eq_single hx, smul_eq_mul, mul_one]
      congr 1
      simp only [sub_eq_neg_add, zpow_add, prod_mul_distrib, Units.val_mul, prod_zpow, zpow_natCast,
        Units.coe_prod, Units.val_pow_eq_pow_val]
    rw [h, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, CompatibilityTheory.MvPolynomial.coeff_monomial, ← ite_and]
    congr 1
    simp only [funext_iff, Finsupp.ext_iff, Finsupp.equivFunOnFinite_symm_apply_apply, ← forall_and]
    exact propext (forall_congr' fun i => by omega)

private theorem coeff_eq (hx : ∀ i, (x i).1 = AddMonoidAlgebra.single (Pi.single i 1) 1)
    {l : Fin n → ℤ} (hl : Antitone l) {N : ℤ} (hN : ∀ i, 0 ≤ l i + N) (m : Fin n → ℤ) :
    (hallLittlewoodLaurent (algebraMap A _ t) l x).coeff m =
      if ∀ i, 0 ≤ m i + N then (hallLittlewood t fun i => (l i + N).toNat).coeff
        (Finsupp.equivFunOnFinite.symm fun i => (m i + N).toNat) else 0 := by
  rw [hallLittlewoodLaurent_eq _ hl _ hN, ← map_hallLittlewood, coeff_shift hx]

private theorem antitone_toNat {l : Fin n → ℤ} (hl : Antitone l) (N : ℤ) :
    Antitone fun i => (l i + N).toNat :=
  fun _ _ h => Int.toNat_le_toNat (add_le_add_left (hl h) N)

private theorem coeff_hallLittlewoodLaurent_self
    (hx : ∀ i, (x i).1 = AddMonoidAlgebra.single (Pi.single i 1) 1) {l : Fin n → ℤ}
    (hl : Antitone l) : (hallLittlewoodLaurent (algebraMap A _ t) l x).coeff l = 1 := by
  obtain ⟨N, hN⟩ := exists_shift l
  rw [coeff_eq t hx hl hN, if_pos hN, coeff_hallLittlewood_self t (antitone_toNat hl N)]

private theorem coeff_hallLittlewoodLaurent_perm
    (hx : ∀ i, (x i).1 = AddMonoidAlgebra.single (Pi.single i 1) 1) {l : Fin n → ℤ}
    (hl : Antitone l) (w : Equiv.Perm (Fin n)) (m : Fin n → ℤ) :
    (hallLittlewoodLaurent (algebraMap A _ t) l x).coeff (m ∘ w) =
      (hallLittlewoodLaurent (algebraMap A _ t) l x).coeff m := by
  obtain ⟨N, hN⟩ := exists_shift l
  rw [coeff_eq t hx hl hN, coeff_eq t hx hl hN]
  refine if_congr (w.forall_congr_right (q := fun i => 0 ≤ m i + N)) ?_ rfl
  conv_rhs => rw [← hallLittlewood_isSymmetric t (antitone_toNat hl N) w]
  rw [← CompatibilityTheory.MvPolynomial.coeff_rename_mapDomain w w.injective]
  congr 1
  ext i
  simp

private theorem toLex_le_of_coeff_hallLittlewoodLaurent
    (hx : ∀ i, (x i).1 = AddMonoidAlgebra.single (Pi.single i 1) 1) {l : Fin n → ℤ}
    (hl : Antitone l) {m : Fin n → ℤ}
    (hm : (hallLittlewoodLaurent (algebraMap A _ t) l x).coeff m ≠ 0) : toLex m ≤ toLex l := by
  obtain ⟨N, hN⟩ := exists_shift l
  rw [coeff_eq t hx hl hN, ite_ne_right_iff] at hm
  rcases (toLex_le_of_coeff_hallLittlewood t (antitone_toNat hl N) hm.2).eq_or_lt with h | h
  · refine le_of_eq (funext fun i => ?_)
    have : (m i + N).toNat = (l i + N).toNat := congrFun h i
    have := hm.1 i
    have := hN i
    change m i = l i
    omega
  · obtain ⟨i, h₁, h₂⟩ := h
    refine le_of_lt ⟨i, fun j hj => ?_, ?_⟩
    · have : (m j + N).toNat = (l j + N).toNat := h₁ j hj
      have := hm.1 j
      have := hN j
      change m j = l j
      omega
    · have : (m i + N).toNat < (l i + N).toNat := h₂
      change m i < l i
      omega

theorem coeff_hallLittlewoodLaurent_rev
    (hx : ∀ i, (x i).1 = AddMonoidAlgebra.single (Pi.single i 1) 1) {l : Fin n → ℤ}
    (hl : Antitone l) :
    (hallLittlewoodLaurent (algebraMap A _ t) l x).coeff (l ∘ Fin.rev) = 1 :=
  (coeff_hallLittlewoodLaurent_perm t hx hl Fin.revPerm l).trans
    (coeff_hallLittlewoodLaurent_self t hx hl)

theorem linearIndependent_hallLittlewoodLaurent
    (hx : ∀ i, (x i).1 = AddMonoidAlgebra.single (Pi.single i 1) 1) :
    LinearIndependent A fun l : {l : Fin n → ℤ // Antitone l} =>
      hallLittlewoodLaurent (algebraMap A _ t) l.1 x := by
  classical
  refine linearIndependent_iff'.2 fun s g h => ?_
  by_contra! h'
  obtain ⟨l, hl, hmax⟩ := exists_max_image {l ∈ s | g l ≠ 0} (fun l => toLex l.1)
    (h'.imp fun _ => mem_filter.2)
  rw [mem_filter] at hl
  have := congrArg (fun f => f.coeff l.1) h
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_smul_apply] at this
  rw [sum_eq_single l (fun l' hl' hne => ?_) (fun h => absurd hl.1 h),
    coeff_hallLittlewoodLaurent_self t hx l.2] at this
  · exact hl.2 (by simpa using this)
  by_cases hg : g l' = 0
  · simp [hg]
  by_contra hc
  exact hne (Subtype.ext (le_antisymm (hmax l' (mem_filter.2 ⟨hl', hg⟩))
    (toLex_le_of_coeff_hallLittlewoodLaurent t hx l'.2 (right_ne_zero_of_smul hc)) :))

private theorem exists_step (hx : ∀ i, (x i).1 = AddMonoidAlgebra.single (Pi.single i 1) 1)
    {f : AddMonoidAlgebra A (Fin n → ℤ)} (h₀ : f ≠ 0)
    (hf : ∀ (w : Equiv.Perm (Fin n)) m, f.coeff (m ∘ w) = f.coeff m) :
    ∃ l, Antitone l ∧ f.coeff l ≠ 0 ∧ ∀ m,
      (f - f.coeff l • hallLittlewoodLaurent (algebraMap A _ t) l x).coeff m ≠ 0 →
        toLex m < toLex l := by
  obtain ⟨l, hl, hmax⟩ := exists_max_image f.coeff.support toLex
    (Finsupp.support_nonempty_iff.2 (AddMonoidAlgebra.coeff_eq_zero.not.2 h₀))
  simp only [Finsupp.mem_support_iff] at hl hmax
  have ha : Antitone l := by
    intro i j hij
    by_contra! h
    refine (hmax _ ((hf (Equiv.swap i j) l).trans_ne hl)).not_gt ⟨i, fun k hk => ?_, ?_⟩
    · change l k = l (Equiv.swap i j k)
      rw [Equiv.swap_apply_of_ne_of_ne hk.ne (hk.trans_le hij).ne]
    · change l i < l (Equiv.swap i j i)
      rwa [Equiv.swap_apply_left]
  refine ⟨l, ha, hl, fun m hm => ?_⟩
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_smul_apply] at hm
  refine lt_of_le_of_ne ?_ ?_
  · by_cases h : f.coeff m = 0
    · refine toLex_le_of_coeff_hallLittlewoodLaurent t hx ha fun h' => hm ?_
      rw [h, h', smul_zero, sub_zero]
    · exact hmax m h
  · rintro (rfl : m = l)
    rw [coeff_hallLittlewoodLaurent_self t hx ha] at hm
    simp at hm

theorem mem_span_hallLittlewoodLaurent
    (hx : ∀ i, (x i).1 = AddMonoidAlgebra.single (Pi.single i 1) 1)
    (f : AddMonoidAlgebra A (Fin n → ℤ)) :
    f ∈ Submodule.span A (Set.range fun l : {l : Fin n → ℤ // Antitone l} =>
      hallLittlewoodLaurent (algebraMap A _ t) l.1 x) ↔
      ∀ (w : Equiv.Perm (Fin n)) m, f.coeff (m ∘ w) = f.coeff m := by
  constructor
  · intro h w m
    induction h using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨l, rfl⟩ := h
      exact coeff_hallLittlewoodLaurent_perm t hx l.2 w m
    | zero => rfl
    | add _ _ _ _ h h' => simp [h, h']
    | smul _ _ _ h => simp [h]
  intro hf
  obtain ⟨N, hN⟩ : ∃ N, ∀ m, f.coeff m ≠ 0 → ∀ i, 0 ≤ m i + N := by
    obtain ⟨b, hb⟩ := f.coeff.support.bddBelow
    obtain ⟨N, hN⟩ := exists_shift b
    exact ⟨N, fun m hm i => (hN i).trans
      (add_le_add_left (hb (mem_coe.2 (Finsupp.mem_support_iff.2 hm)) i) N)⟩
  obtain ⟨a, ha⟩ : ∃ a : WithTop (Lex (Fin n → ℕ)), ∀ m, f.coeff m ≠ 0 →
      (toLex fun i => (m i + N).toNat :) < a := ⟨⊤, fun _ _ => WithTop.coe_lt_top _⟩
  induction a using WellFoundedLT.induction generalizing f with
  | ind a ih =>
    by_cases h₀ : f = 0
    · exact h₀ ▸ zero_mem _
    obtain ⟨l, hl, hl', h⟩ := exists_step t hx h₀ hf
    have hN' (m) (hm : (f - f.coeff l • hallLittlewoodLaurent (algebraMap A _ t) l x).coeff m ≠ 0) :
        ∀ i, 0 ≤ m i + N := by
      by_contra h'
      apply hm
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_smul_apply,
        coeff_eq t hx hl (hN l hl'), if_neg h', of_not_not (mt (hN m) h'), smul_zero, sub_zero]
    rw [← sub_add_cancel f (f.coeff l • hallLittlewoodLaurent (algebraMap A _ t) l x)]
    refine add_mem (ih _ (ha l hl') _ (fun w m => ?_) hN' fun m hm => ?_)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨l, hl⟩, rfl⟩))
    · simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_smul_apply, hf,
        coeff_hallLittlewoodLaurent_perm t hx hl]
    · obtain ⟨i, h₁, h₂⟩ := h m hm
      refine WithTop.coe_lt_coe.2 ⟨i, fun j hj => congrArg (fun a => (a + N).toNat) (h₁ j hj), ?_⟩
      have : m i < l i := h₂
      have := hN' m hm i
      change (m i + N).toNat < (l i + N).toNat
      omega

end Science.SphericalFunctions
