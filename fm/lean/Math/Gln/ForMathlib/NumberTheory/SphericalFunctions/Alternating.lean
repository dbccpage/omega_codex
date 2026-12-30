import Gln.ForMathlib.NumberTheory.SphericalFunctions.AltBasic
import Gln.ForMathlib.Compatibility.ReindexedBasis

open Finset MvPolynomial Matrix

noncomputable section

namespace Science.SphericalFunctions

variable {A B : Type*} [CommRing A] [CommRing B] {n m : ℕ}

theorem prod_X_pow_eq_monomial_equiv {σ : Type*} [Fintype σ] (ν : σ → ℕ) :
    (∏ i, X i ^ ν i : MvPolynomial σ A) = monomial (Finsupp.equivFunOnFinite.symm ν) 1 := by
  rw [prod_X_pow]
  congr 2
  ext
  exact Finsupp.indicator_of_mem (mem_univ _) _

theorem alt_add (f g : MvPolynomial (Fin n) A) : alt (f + g) = alt f + alt g := by
  simp [alt, sum_add_distrib]

theorem alt_mul {s : MvPolynomial (Fin n) A} (hs : s.IsSymmetric) (f : MvPolynomial (Fin n) A) :
    alt (s * f) = s * alt f := by
  simp [alt, mul_sum, hs _, Units.smul_def, mul_left_comm s]

theorem alt_C_mul (a : A) (f : MvPolynomial (Fin n) A) : alt (C a * f) = C a * alt f :=
  alt_mul (IsSymmetric.C a) f

theorem alt_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n) A) :
    alt (∑ i ∈ s, f i) = ∑ i ∈ s, alt (f i) := by
  simp only [alt, map_sum, smul_sum]
  exact sum_comm

theorem alt_sign_smul (u : ℤˣ) (f : MvPolynomial (Fin n) A) : alt (u • f) = u • alt f := by
  simp only [alt, smul_sum, Units.smul_def, map_zsmul]
  exact sum_congr rfl fun _ _ => smul_comm _ _ _

theorem rename_alt (σ : Equiv.Perm (Fin n)) (f : MvPolynomial (Fin n) A) :
    rename σ (alt f) = Equiv.Perm.sign σ • alt f := by
  simp only [alt, map_sum, smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun w => ?_
  rw [Equiv.coe_mulLeft, Equiv.Perm.sign_mul, smul_smul, ← mul_assoc, Int.units_mul_self, one_mul,
    Units.smul_def, map_zsmul, rename_rename]
  rfl

theorem alt_rename (σ : Equiv.Perm (Fin n)) (f : MvPolynomial (Fin n) A) :
    alt (rename σ f) = Equiv.Perm.sign σ • alt f := by
  simp only [alt, smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun w => ?_
  rw [Equiv.coe_mulRight, Equiv.Perm.sign_mul, smul_smul, mul_left_comm, Int.units_mul_self,
    mul_one, rename_rename]
  rfl

theorem alt_eq_zero {i j : Fin n} (hij : i ≠ j) {f : MvPolynomial (Fin n) A}
    (hf : rename (Equiv.swap i j) f = f) : alt f = 0 := by
  refine sum_involution (fun w _ => w * Equiv.swap i j) (fun w _ => ?_) (fun w _ _ h => ?_)
    (fun _ _ => mem_univ _) fun w _ => by simp [mul_assoc]
  · rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij, Equiv.Perm.coe_mul, ← rename_rename, hf]
    simp
  · exact hij (Equiv.swap_eq_one_iff.1 (mul_eq_left.1 h))

theorem map_alt (φ : A →+* B) (f : MvPolynomial (Fin n) A) : map φ (alt f) = alt (map φ f) := by
  simp only [alt, map_sum, Units.smul_def, map_zsmul, map_rename]

theorem map_vdm (φ : A →+* B) : map φ (vdm A n) = vdm B n := by
  simp [vdm]

theorem map_kernel (φ : A →+* B) (t : A) : map φ (kernel n t) = kernel n (φ t) := by
  simp [kernel]

theorem rename_vdm (σ : Equiv.Perm (Fin n)) :
    rename σ (vdm A n) = Equiv.Perm.sign σ • vdm A n := by
  simp only [vdm, map_prod, map_sub, rename_X]
  rw [σ.prod_Ioi_comp_eq_sign_mul_prod (f := fun i j => (X i - X j : MvPolynomial (Fin n) A))
    fun i j => by ring, Units.smul_def, zsmul_eq_mul]

theorem alt_prod_X_pow (k : Fin n → ℕ) :
    alt (∏ i, X i ^ k i) = (of fun i j => (X i : MvPolynomial (Fin n) A) ^ k j).det := by
  simp [alt, det_apply]

private theorem prod_sub_dvd_det (z : Fin n → A) (k : Fin n → ℕ) :
    ∏ i, ∏ j ∈ Ioi i, (z i - z j) ∣ (of fun i j => z i ^ k j).det := by
  nontriviality A
  set P : Polynomial A := ∏ i, (Polynomial.X - Polynomial.C (z i))
  have hP : P.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
  have hdeg : P.natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]; simp
  have h : (of fun i j => z i ^ k j) = vandermonde z *
      of fun (a j : Fin n) => (Polynomial.X ^ k j %ₘ P).coeff a := by
    ext i j
    have hne : P ≠ 1 := fun h => by
      have := i.pos
      rw [h] at hdeg; simp at hdeg; omega
    have hlt := Polynomial.natDegree_modByMonic_lt (Polynomial.X ^ k j) hP hne
    rw [hdeg] at hlt
    have h := congrArg (Polynomial.eval (z i)) (Polynomial.modByMonic_add_div
      (Polynomial.X ^ k j) P)
    have h0 : P.eval (z i) = 0 := by
      rw [Polynomial.eval_prod]
      exact prod_eq_zero (mem_univ i) (by simp)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, h0, zero_mul, add_zero,
      Polynomial.eval_pow, Polynomial.eval_X] at h
    rw [of_apply, mul_apply, ← h, Polynomial.eval_eq_sum_range' hlt, sum_range]
    simp [vandermonde_apply, mul_comm]
  rw [h, det_mul, det_vandermonde]
  refine Dvd.dvd.mul_right (prod_dvd_prod_of_dvd _ _ fun i _ =>
    prod_dvd_prod_of_dvd _ _ fun j _ => ⟨-1, by ring⟩) _

theorem vdm_dvd_alt (f : MvPolynomial (Fin n) A) : vdm A n ∣ alt f := by
  induction f using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [monomial_eq, alt_C_mul, Finsupp.prod_fintype _ _ (by simp), alt_prod_X_pow]
    exact (prod_sub_dvd_det _ _).mul_left _
  | add f g hf hg => rw [alt_add]; exact dvd_add hf hg

open scoped MonomialOrder

private theorem coeff_prod_of_degree_le {σ ι : Type*} (o : MonomialOrder σ) (s : Finset ι)
    {P : ι → MvPolynomial σ A} {d : ι → σ →₀ ℕ} (h : ∀ i ∈ s, o.degree (P i) ≼[o] d i) :
    o.degree (∏ i ∈ s, P i) ≼[o] ∑ i ∈ s, d i ∧
      (∏ i ∈ s, P i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (P i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨h₁, h₂⟩ := ih fun i hi => h i (mem_insert_of_mem hi)
    have h₀ := h a (mem_insert_self _ _)
    (first | (unfold MvPolynomial.coeff at *; (rw [prod_insert ha, sum_insert ha, prod_insert ha, o.coeff_mul_of_add_of_degree_le h₀ h₁, h₂])) | ((repeat rewrite [← MvPolynomial.coeff]); (rw [prod_insert ha, sum_insert ha, prod_insert ha, o.coeff_mul_of_add_of_degree_le h₀ h₁, h₂])) | ((first | rewrite [prod_insert ha] | (unfold MvPolynomial.coeff; rewrite [prod_insert ha]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [prod_insert ha]) | (have hh_ := prod_insert ha; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @prod_insert ha; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [prod_insert ha] | simp only [prod_insert ha] | skip); (first | rewrite [sum_insert ha] | (unfold MvPolynomial.coeff; rewrite [sum_insert ha]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [sum_insert ha]) | (have hh_ := sum_insert ha; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @sum_insert ha; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [sum_insert ha] | simp only [sum_insert ha] | skip); (first | rewrite [prod_insert ha] | (unfold MvPolynomial.coeff; rewrite [prod_insert ha]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [prod_insert ha]) | (have hh_ := prod_insert ha; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @prod_insert ha; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [prod_insert ha] | simp only [prod_insert ha] | skip); (first | rewrite [o.coeff_mul_of_add_of_degree_le h₀ h₁] | (unfold MvPolynomial.coeff; rewrite [o.coeff_mul_of_add_of_degree_le h₀ h₁]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [o.coeff_mul_of_add_of_degree_le h₀ h₁]) | (have hh_ := o.coeff_mul_of_add_of_degree_le h₀ h₁; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @o.coeff_mul_of_add_of_degree_le h₀ h₁; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [o.coeff_mul_of_add_of_degree_le h₀ h₁] | simp only [o.coeff_mul_of_add_of_degree_le h₀ h₁] | skip); (first | rewrite [h₂] | (unfold MvPolynomial.coeff; rewrite [h₂]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [h₂]) | (have hh_ := h₂; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @h₂; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [h₂] | simp only [h₂] | skip); (try with_reducible rfl)))
    refine ⟨o.degree_mul_le.trans ?_, rfl⟩
    rw [map_add, map_add]
    exact add_le_add h₀ h₁

private theorem degree_X_sub {a b : Fin n} (hab : a ≠ b) (c : A) :
    MonomialOrder.lex.degree (X a - C c * X b : MvPolynomial (Fin n) A) ≼[MonomialOrder.lex]
      Finsupp.single (min a b) 1 ∧
    (X a - C c * X b : MvPolynomial (Fin n) A).coeff (Finsupp.single (min a b) 1) =
      if a < b then 1 else -c := by
  have hs {x y : Fin n} (h : x ≤ y) :
      Finsupp.single y 1 ≼[MonomialOrder.lex] Finsupp.single x 1 := by
    rw [MonomialOrder.lex_le_iff]
    exact (Finsupp.Lex.single_strictAnti (α := Fin n)).antitone h
  constructor
  · rw [MonomialOrder.degree_le_iff]
    intro d hd
    rw [mem_support_iff, coeff_sub, coeff_C_mul, coeff_X, coeff_X] at hd
    by_cases h₁ : Finsupp.single a 1 = d
    · exact h₁ ▸ hs (min_le_left _ _)
    by_cases h₂ : Finsupp.single b 1 = d
    · exact h₂ ▸ hs (min_le_right _ _)
    simp [h₁, h₂] at hd
  · (first | (unfold MvPolynomial.coeff at *; (rw [coeff_sub, coeff_C_mul, coeff_X, coeff_X])) | ((repeat rewrite [← MvPolynomial.coeff]); (rw [coeff_sub, coeff_C_mul, coeff_X, coeff_X])) | ((first | rewrite [coeff_sub] | (unfold MvPolynomial.coeff; rewrite [coeff_sub]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [coeff_sub]) | (have hh_ := coeff_sub; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @coeff_sub; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [coeff_sub] | simp only [coeff_sub] | skip); (first | rewrite [coeff_C_mul] | (unfold MvPolynomial.coeff; rewrite [coeff_C_mul]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [coeff_C_mul]) | (have hh_ := coeff_C_mul; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @coeff_C_mul; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [coeff_C_mul] | simp only [coeff_C_mul] | skip); (first | rewrite [coeff_X] | (unfold MvPolynomial.coeff; rewrite [coeff_X]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [coeff_X]) | (have hh_ := coeff_X; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @coeff_X; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [coeff_X] | simp only [coeff_X] | skip); (first | rewrite [coeff_X] | (unfold MvPolynomial.coeff; rewrite [coeff_X]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [coeff_X]) | (have hh_ := coeff_X; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @coeff_X; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [coeff_X] | simp only [coeff_X] | skip); (try with_reducible rfl)))
    rcases lt_or_gt_of_ne hab with h | h <;>
      simp [h, h.le, h.not_gt, Finsupp.single_left_inj, hab, hab.symm]

theorem degree_rename_prod (τ : Fin n → Fin n → A) (w : Equiv.Perm (Fin n)) :
    MonomialOrder.lex.degree (∏ i, ∏ j ∈ Ioi i, (X (w i) - C (τ i j) * X (w j)) :
      MvPolynomial (Fin n) A) ≼[MonomialOrder.lex] staircase n ∧
    (∏ i, ∏ j ∈ Ioi i, (X (w i) - C (τ i j) * X (w j)) : MvPolynomial (Fin n) A).coeff
      (staircase n) = ∏ i, ∏ j ∈ Ioi i, if w i < w j then 1 else -τ i j := by
  have h : staircase n = ∑ p : Fin n × Fin n with p.1 < p.2,
      Finsupp.single (min (w p.1) (w p.2)) 1 := by
    rw [sum_finset_product' (f := fun i j => Finsupp.single (min (w i) (w j)) 1) _ univ Ioi (by simp),
      sum_pairs_comp (g := fun a b => Finsupp.single (min a b) 1) fun a b => by rw [min_comm],
      sum_congr rfl fun i _ => sum_congr rfl fun j hj => by rw [min_eq_left (mem_Ioi.1 hj).le]]
    ext i
    simp only [staircase, WeylIntegration.delta, sum_const, Fin.card_Ioi, Finsupp.smul_single,
      Finsupp.finsetSum_apply, Finsupp.single_apply, sum_ite_eq', mem_univ, if_true,
      Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul]
    omega
  have hne (p : Fin n × Fin n) (hp : p ∈ univ.filter fun p : Fin n × Fin n => p.1 < p.2) :
      w p.1 ≠ w p.2 := w.injective.ne (mem_filter.1 hp).2.ne
  obtain ⟨h₁, h₂⟩ := coeff_prod_of_degree_le MonomialOrder.lex _
    fun p hp => (degree_X_sub (hne p hp) (τ p.1 p.2)).1
  rw [h, ← prod_finset_product' (univ.filter fun p => p.1 < p.2) univ Ioi (by simp),
    ← prod_finset_product' (univ.filter fun p => p.1 < p.2) univ Ioi (by simp)]
  exact ⟨h₁, h₂.trans (prod_congr rfl fun p hp => (degree_X_sub (hne p hp) _).2)⟩

theorem degree_vdm [Nontrivial A] : MonomialOrder.lex.degree (vdm A n) = staircase n ∧
    MonomialOrder.lex.Monic (vdm A n) := by
  obtain ⟨h₁, h₂⟩ := degree_rename_prod (fun _ _ : Fin n => (1 : A)) 1
  replace h₂ := h₂.trans (prod_eq_one fun i _ => prod_eq_one fun j hj => if_pos (mem_Ioi.1 hj))
  simp only [Equiv.Perm.coe_one, id, map_one, one_mul] at h₁ h₂
  have h : MonomialOrder.lex.degree (vdm A n) = staircase n :=
    MonomialOrder.lex.toSyn.injective (le_antisymm h₁
      (MonomialOrder.lex.le_degree (mem_support_iff.2 (by ((first | rewrite [vdm] | erw [vdm] | simp only [vdm] | skip); (first | rewrite [h₂] | erw [h₂] | simp only [h₂] | skip); (try with_reducible rfl)); exact one_ne_zero))))
  exact ⟨h, by rw [MonomialOrder.Monic, MonomialOrder.leadingCoeff, h]; exact h₂⟩

theorem isRegular_vdm : IsRegular (vdm A n) := by
  rcases subsingleton_or_nontrivial A with h | h
  · exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩
  rw [← isLeftRegular_iff_isRegular, isLeftRegular_iff_right_eq_zero_of_mul]
  intro g hg
  have h := MonomialOrder.lex.coeff_mul_of_degree_add (f := vdm A n) (g := g)
  rw [hg, degree_vdm.2.leadingCoeff_eq_one, one_mul, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h
  exact MonomialOrder.leadingCoeff_eq_zero_iff.1 h.symm

end Science.SphericalFunctions
