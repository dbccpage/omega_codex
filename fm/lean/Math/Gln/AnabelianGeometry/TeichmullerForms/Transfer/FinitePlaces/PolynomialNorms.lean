import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.SpectralNorm

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Spectral
open MvPolynomial

variable {K σ : Type} [Field K] {v : AbsoluteValue K ℝ} {c : ℝ} {Q : MvPolynomial σ K}

def gaussNorm (v : AbsoluteValue K ℝ) (Q : MvPolynomial σ K) : ℝ := ⨆ α, v (Q.coeff α)

theorem finite_range_coeff (v : AbsoluteValue K ℝ) (Q : MvPolynomial σ K) :
    (Set.range fun α => v (Q.coeff α)).Finite := by
  rw [Set.range_comp' v]
  exact (Finsupp.finite_range _).image _

theorem gaussNorm_le_iff : gaussNorm v Q ≤ c ↔ ∀ α, v (Q.coeff α) ≤ c :=
  ciSup_le_iff (finite_range_coeff v Q).bddAbove

theorem le_gaussNorm (α : σ →₀ ℕ) : v (Q.coeff α) ≤ gaussNorm v Q := gaussNorm_le_iff.1 le_rfl α

theorem gaussNorm_nonneg : 0 ≤ gaussNorm v Q := (v.nonneg _).trans (le_gaussNorm 0)

theorem exists_eq_gaussNorm (v : AbsoluteValue K ℝ) (Q : MvPolynomial σ K) :
    ∃ α, v (Q.coeff α) = gaussNorm v Q := (Set.range_nonempty _).csSup_mem (finite_range_coeff v Q)

theorem gaussNorm_eq_zero : gaussNorm v Q = 0 ↔ Q = 0 := by
  simp [← gaussNorm_nonneg.ge_iff_eq', gaussNorm_le_iff, MvPolynomial.ext_iff]

@[simp] theorem gaussNorm_C (a : K) : gaussNorm v (C a : MvPolynomial σ K) = v a := by
  classical
  refine le_antisymm (gaussNorm_le_iff.2 fun α => ?_) (by simpa using le_gaussNorm (v := v) (Q := C (σ := σ) a) 0)
  rw [coeff_C]
  split_ifs <;> simp

theorem eval_le_gaussNorm (hv : IsNonarchimedean v) {a : σ → K} (ha : ∀ i, v (a i) ≤ 1) :
    v (eval a Q) ≤ gaussNorm v Q := by
  rw [eval_eq]
  refine sum_le hv gaussNorm_nonneg fun α _ => ?_
  rw [map_mul]
  refine (mul_le_of_le_one_right (v.nonneg _) ?_).trans (le_gaussNorm α)
  refine Finset.prod_induction _ (v · ≤ 1) (fun x y hx hy => ?_) (by simp) fun i _ => ?_
  · simpa using mul_le_mul hx hy (v.nonneg _) zero_le_one
  · simpa using pow_le_one₀ (v.nonneg _) (ha i)

def unitBall (hv : IsNonarchimedean v) : Subring K where
  carrier := {c | v c ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by simp
  add_mem' ha hb := (hv _ _).trans (max_le ha hb)
  mul_mem' {a b} ha hb := (v.map_mul a b).trans_le ((mul_le_of_le_one_left (v.nonneg b) ha).trans hb)

def openBall (hv : IsNonarchimedean v) : Ideal (unitBall hv) where
  carrier := {c | v c < 1}
  zero_mem' := by simp
  add_mem' ha hb := (hv _ _).trans_lt (max_lt ha hb)
  smul_mem' a b hb := (v.map_mul a b).trans_lt ((mul_le_of_le_one_left (v.nonneg b) a.2).trans_lt hb)

instance instIsPrimeSubtypeMemSubringUnitBallOpenBall (hv : IsNonarchimedean v) : (openBall hv).IsPrime where
  ne_top' := by simp [Ideal.eq_top_iff_one, openBall]
  mem_or_mem' {a b} h := by
    by_contra! hc
    exact (one_le_mul_of_one_le_of_one_le (not_lt.1 hc.1) (not_lt.1 hc.2)).not_gt
      ((v.map_mul a b).symm.trans_lt h)

theorem mem_unitBall_of_isIntegral (hv : IsNonarchimedean v) {b : K} (h : IsIntegral (unitBall hv) b) :
    b ∈ unitBall hv := by
  obtain ⟨f, hf, h⟩ := h
  exact root_le hv zero_le_one hf h fun i => (f.coeff i).2.trans (one_pow _).ge

theorem exists_map_eq {O : Subring K} (h : ∀ α, Q.coeff α ∈ O) :
    ∃ Q' : MvPolynomial σ O, map (algebraMap O K) Q' = Q :=
  ⟨∑ α ∈ Q.support, monomial α ⟨_, h α⟩, by
    simp only [map_sum, map_monomial]; exact Q.as_sum.symm⟩

theorem exists_reduction (hv : IsNonarchimedean v) (Q : MvPolynomial σ K) :
    ∃ P : MvPolynomial σ (unitBall hv ⧸ openBall hv), P ≠ 0 ∧ P.totalDegree ≤ Q.totalDegree ∧
      ∀ a : σ → unitBall hv, eval (Ideal.Quotient.mk _ ∘ a) P ≠ 0 →
        v (eval (fun i => (a i : K)) Q) = gaussNorm v Q := by
  by_cases h0 : Q = 0
  · exact ⟨1, one_ne_zero, by simp, by simp [h0, gaussNorm]⟩
  obtain ⟨α, hα⟩ := exists_eq_gaussNorm v Q
  have hp : 0 < gaussNorm v Q := gaussNorm_nonneg.lt_of_ne' (gaussNorm_eq_zero.not.2 h0)
  obtain ⟨P, hP⟩ := exists_map_eq (O := unitBall hv) (Q := C (Q.coeff α)⁻¹ * Q) fun β => by
    change v _ ≤ 1
    rw [coeff_C_mul, map_mul, map_inv₀, hα, inv_mul_le_one₀ hp]
    exact le_gaussNorm β
  have hc (β) : (P.coeff β).1 = (Q.coeff α)⁻¹ * Q.coeff β := by
    rw [← coeff_C_mul, ← hP, coeff_map]; rfl
  refine ⟨map (Ideal.Quotient.mk _) P, ne_zero_iff.2 ⟨α, ?_⟩, Finset.sup_mono fun β hβ => ?_, fun a ha => ?_⟩
  · rw [coeff_map, show P.coeff α = 1 from Subtype.ext ((hc α).trans (inv_mul_cancel₀ (v.pos_iff.1 (hα ▸ hp))))]
    simp
  · exact mem_support_iff.2 fun h => mem_support_iff.1 (support_map_subset _ _ hβ)
      (Subtype.ext (by simp [hc, h]))
  refine (eval_le_gaussNorm hv fun i => (a i).2).antisymm ?_
  rw [← map_eval, Ne, Ideal.Quotient.eq_zero_iff_mem] at ha
  have : 1 ≤ v (algebraMap (unitBall hv) K (eval a P)) := not_lt.1 ha
  rwa [map_eval, hP, map_mul, eval_C, map_mul, map_inv₀, hα, one_le_inv_mul₀ hp] at this

section closed
variable [IsAlgClosed K] [Fintype σ]

instance instInfiniteQuotientSubtypeMemSubringUnitBallIdealOpenBall (hv : IsNonarchimedean v) : Infinite (unitBall hv ⧸ openBall hv) := by
  refine Infinite.of_not_fintype fun _ => ?_
  classical
  let κ := unitBall hv ⧸ openBall hv
  have h1 : 1 < Fintype.card κ := Fintype.one_lt_card
  have hpow (a : κ) : a ^ Fintype.card κ = a := by
    let _ := Fintype.fieldOfDomain κ
    exact FiniteField.pow_card a
  let f : Polynomial (unitBall hv) := .X ^ Fintype.card κ - (.X + .C 1)
  have hd : (.X + .C 1 : Polynomial (unitBall hv)).degree < Fintype.card κ := by
    rw [Polynomial.degree_X_add_C]; exact_mod_cast h1
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_eval₂_eq_zero_of_injective (algebraMap (unitBall hv) K)
    Subtype.val_injective f (by
      rw [Polynomial.degree_sub_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow])]; simp)
  lift b to unitBall hv using mem_unitBall_of_isIntegral hv ⟨f, Polynomial.monic_X_pow_sub hd, hb⟩
  have : b ^ Fintype.card κ - (b + 1) = 0 := Subtype.ext (by simpa [f, Polynomial.eval₂_sub] using hb)
  have := congrArg (Ideal.Quotient.mk (openBall hv)) this
  rw [map_sub, map_pow, hpow] at this
  simp at this

theorem exists_grid (hv : IsNonarchimedean v) (D : ℕ) : ∃ T : Finset (σ → K),
    ∀ P Q : MvPolynomial σ K, P.totalDegree + Q.totalDegree ≤ D → ∃ a ∈ T, (∀ i, v (a i) ≤ 1) ∧
      v (eval a P) = gaussNorm v P ∧ v (eval a Q) = gaussNorm v Q := by
  classical
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq (unitBall hv ⧸ openBall hv) (D + 1)
  choose l hl using Ideal.Quotient.mk_surjective (I := openBall hv)
  refine ⟨Fintype.piFinset fun _ => S.image fun a => (l a).1, fun P Q hD => ?_⟩
  obtain ⟨P', hP0, hPd, hP⟩ := exists_reduction hv P
  obtain ⟨Q', hQ0, hQd, hQ⟩ := exists_reduction hv Q
  have := mt (eq_zero_of_eval_zero_at_prod_finset (P' * Q') (fun _ => S) fun i => by
    have := (degreeOf_le_totalDegree (P' * Q') i).trans (totalDegree_mul _ _); omega) (mul_ne_zero hP0 hQ0)
  push Not at this
  obtain ⟨a, ha, hne⟩ := this
  rw [map_mul, mul_ne_zero_iff, ← show Ideal.Quotient.mk _ ∘ l ∘ a = a from funext fun i => hl _] at hne
  exact ⟨fun i => l (a i), Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ (ha i),
    fun i => (l _).2, hP _ hne.1, hQ _ hne.2⟩

theorem exists_eval_eq_gaussNorm (hv : IsNonarchimedean v) (P Q : MvPolynomial σ K) : ∃ a : σ → K,
    (∀ i, v (a i) ≤ 1) ∧ v (eval a P) = gaussNorm v P ∧ v (eval a Q) = gaussNorm v Q :=
  (exists_grid hv _).elim fun _ h => (h P Q le_rfl).imp fun _ => And.right

theorem isNonarchimedean_gaussNorm (hv : IsNonarchimedean v) : IsNonarchimedean (gaussNorm (σ := σ) v) := by
  intro P Q
  obtain ⟨a, ha, h, -⟩ := exists_eval_eq_gaussNorm hv (P + Q) 0
  rw [← h, map_add]
  exact (hv _ _).trans (max_le_max (eval_le_gaussNorm hv ha) (eval_le_gaussNorm hv ha))

def gaussAbs (hv : IsNonarchimedean v) : AbsoluteValue (MvPolynomial σ K) ℝ where
  toFun := gaussNorm v
  nonneg' _ := gaussNorm_nonneg
  eq_zero' _ := gaussNorm_eq_zero
  add_le' P Q :=
    (isNonarchimedean_gaussNorm hv P Q).trans (max_le_add_of_nonneg gaussNorm_nonneg gaussNorm_nonneg)
  map_mul' P Q := by
    apply le_antisymm
    · obtain ⟨a, ha, h, -⟩ := exists_eval_eq_gaussNorm hv (P * Q) 0
      rw [← h, map_mul, map_mul]
      exact mul_le_mul (eval_le_gaussNorm hv ha) (eval_le_gaussNorm hv ha) (v.nonneg _) gaussNorm_nonneg
    · obtain ⟨a, ha, hP, hQ⟩ := exists_eval_eq_gaussNorm hv P Q
      rw [← hP, ← hQ, ← map_mul, ← map_mul]
      exact eval_le_gaussNorm hv ha

@[simp] theorem gaussAbs_apply (hv : IsNonarchimedean v) : gaussAbs hv Q = gaussNorm v Q := rfl

theorem isNonarchimedean_gaussAbs (hv : IsNonarchimedean v) : IsNonarchimedean (gaussAbs (σ := σ) hv) :=
  isNonarchimedean_gaussNorm hv

end closed

open scoped Classical in
def degreeNorm (Q : MvPolynomial σ K) : ℝ := if Q = 0 then 0 else 2 ^ Q.totalDegree

theorem degreeNorm_nonneg : 0 ≤ degreeNorm Q := by unfold degreeNorm; positivity

theorem isNonarchimedean_degreeNorm : IsNonarchimedean (degreeNorm (σ := σ) (K := K)) := fun P Q => by
  by_cases hP : P = 0
  · simp [hP]
  by_cases hQ : Q = 0
  · simp [hQ]
  by_cases h : P + Q = 0
  · simp [degreeNorm, h, hP]
  simpa [degreeNorm, h, hP, hQ, pow_le_pow_iff_right₀ (one_lt_two (α := ℝ))] using totalDegree_add P Q

def degreeAbs : AbsoluteValue (MvPolynomial σ K) ℝ where
  toFun := degreeNorm
  nonneg' _ := degreeNorm_nonneg
  eq_zero' _ := by simp [degreeNorm]
  add_le' P Q :=
    (isNonarchimedean_degreeNorm P Q).trans (max_le_add_of_nonneg degreeNorm_nonneg degreeNorm_nonneg)
  map_mul' P Q := by
    by_cases hP : P = 0
    · simp [hP, degreeNorm]
    by_cases hQ : Q = 0
    · simp [hQ, degreeNorm]
    simp [degreeNorm, hP, hQ, totalDegree_mul_of_isDomain hP hQ, pow_add]

theorem isNonarchimedean_degreeAbs : IsNonarchimedean (degreeAbs (σ := σ) (K := K)) :=
  isNonarchimedean_degreeNorm

theorem degreeAbs_of_ne_zero (h : Q ≠ 0) : degreeAbs Q = 2 ^ Q.totalDegree := by
  simp [degreeAbs, degreeNorm, h]

theorem degreeAbs_le_iff {n : ℕ} : degreeAbs Q ≤ 2 ^ n ↔ Q.totalDegree ≤ n := by
  by_cases h : Q = 0
  · simp [h]
  rw [degreeAbs_of_ne_zero h, pow_le_pow_iff_right₀ one_lt_two]

end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Spectral
