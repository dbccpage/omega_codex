import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.Existence.GaussFieldDerivations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.AlgebraicDensity

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.LogDerivativeLimits

open AbsoluteGrothendieck.GaussFields.HyodoTheorem

variable {p : ℕ} [hp : Fact p.Prime] {CC : Type} [NontriviallyNormedField CC]
  [IsUltrametricDist CC] [CompleteSpace CC]

theorem closureEulerDeriv_eq (S : gaussFieldSetting p CC) (i : Fin S.g) (a : S.FF0) :
    closureEulerDeriv S i a = eulerDerivExtension S i a := by
  unfold closureEulerDeriv; rw [dif_pos a.2]

theorem closureEulerDeriv_mem (S : gaussFieldSetting p CC) (i : Fin S.g) {a : CC} (ha : a ∈ S.FF0) :
    closureEulerDeriv S i a ∈ S.FF0 := by
  rw [closureEulerDeriv_eq S i ⟨a, ha⟩]
  refine (adjoinInclusionClosure_dense S).induction_on (p := fun z => eulerDerivExtension S i z ∈ S.FF0) ⟨a, ha⟩
    ((gaussFieldSetting_isClosed_baseField S).preimage (eulerDerivExtension_cont S i)) (fun w => ?_)
  rw [eulerDerivExtension_ι]; exact gaussRationalFunctionField_subset_FF0 S (eulerDerivOnAdjoin_mem S i w)

theorem closureEulerDeriv_add (S : gaussFieldSetting p CC) (i : Fin S.g) {a b : CC} (ha : a ∈ S.FF0)
    (hb : b ∈ S.FF0) : closureEulerDeriv S i (a + b) = closureEulerDeriv S i a + closureEulerDeriv S i b := by
  rw [closureEulerDeriv_eq S i ⟨a, ha⟩, closureEulerDeriv_eq S i ⟨b, hb⟩, closureEulerDeriv_eq S i ⟨a + b, add_mem ha hb⟩]
  exact (adjoinInclusionClosure_dense S).induction_on₂
    (p := fun u v => eulerDerivExtension S i (u + v) = eulerDerivExtension S i u + eulerDerivExtension S i v)
    (isClosed_eq ((eulerDerivExtension_cont S i).comp continuous_add)
      (((eulerDerivExtension_cont S i).comp continuous_fst).add ((eulerDerivExtension_cont S i).comp continuous_snd)))
    (fun w w' => by
      rw [show adjoinInclusionClosure S w + adjoinInclusionClosure S w' = adjoinInclusionClosure S (w + w') from rfl, eulerDerivExtension_ι, eulerDerivExtension_ι,
        eulerDerivExtension_ι, eulerDerivOnAdjoin_add])
    ⟨a, ha⟩ ⟨b, hb⟩

theorem closureEulerDeriv_mul (S : gaussFieldSetting p CC) (i : Fin S.g) {a b : CC} (ha : a ∈ S.FF0)
    (hb : b ∈ S.FF0) : closureEulerDeriv S i (a * b) = a * closureEulerDeriv S i b + b * closureEulerDeriv S i a := by
  rw [closureEulerDeriv_eq S i ⟨a, ha⟩, closureEulerDeriv_eq S i ⟨b, hb⟩, closureEulerDeriv_eq S i ⟨a * b, mul_mem ha hb⟩]
  exact (adjoinInclusionClosure_dense S).induction_on₂
    (p := fun u v => eulerDerivExtension S i (u * v) = (u : CC) * eulerDerivExtension S i v + (v : CC) * eulerDerivExtension S i u)
    (isClosed_eq ((eulerDerivExtension_cont S i).comp continuous_mul)
      (((continuous_subtype_val.comp continuous_fst).mul
        ((eulerDerivExtension_cont S i).comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_snd).mul
          ((eulerDerivExtension_cont S i).comp continuous_fst))))
    (fun w w' => by
      rw [show adjoinInclusionClosure S w * adjoinInclusionClosure S w' = adjoinInclusionClosure S (w * w') from rfl, eulerDerivExtension_ι, eulerDerivExtension_ι,
        eulerDerivExtension_ι, eulerDerivOnAdjoin_mul]
      rfl)
    ⟨a, ha⟩ ⟨b, hb⟩

theorem closureEulerDeriv_zero (S : gaussFieldSetting p CC) (i : Fin S.g) : closureEulerDeriv S i 0 = 0 := by
  have h := closureEulerDeriv_add S i (zero_mem S.FF0) (zero_mem S.FF0)
  rw [add_zero] at h
  linear_combination -h

theorem closureEulerDeriv_sum (S : gaussFieldSetting p CC) (i : Fin S.g) {ι : Type*} (s : Finset ι)
    (f : ι → CC) (hf : ∀ j ∈ s, f j ∈ S.FF0) :
    closureEulerDeriv S i (∑ j ∈ s, f j) = ∑ j ∈ s, closureEulerDeriv S i (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [closureEulerDeriv_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      closureEulerDeriv_add S i (hf a (Finset.mem_insert_self a s))
        (sum_mem fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

theorem closureEulerDeriv_norm (S : gaussFieldSetting p CC) (i : Fin S.g) {a : CC} (ha : a ∈ S.FF0) :
    ‖closureEulerDeriv S i a‖ ≤ ‖a‖ := by
  rw [closureEulerDeriv_eq S i ⟨a, ha⟩]
  exact (adjoinInclusionClosure_dense S).induction_on (p := fun z => ‖eulerDerivExtension S i z‖ ≤ ‖(z : CC)‖) ⟨a, ha⟩
    (isClosed_le (eulerDerivExtension_cont S i).norm continuous_subtype_val.norm)
    (fun w => by rw [eulerDerivExtension_ι]; exact eulerDerivOnAdjoin_norm S i w)

def coeffwiseEulerDeriv (S : gaussFieldSetting p CC) (i : Fin S.g) (P : Polynomial CC) : Polynomial CC :=
  ∑ n ∈ Finset.range (P.natDegree + 1), Polynomial.C (closureEulerDeriv S i (P.coeff n)) * Polynomial.X ^ n

theorem coeffwiseEulerDeriv_coeff (S : gaussFieldSetting p CC) (i : Fin S.g) (P : Polynomial CC) (m : ℕ) :
    (coeffwiseEulerDeriv S i P).coeff m = closureEulerDeriv S i (P.coeff m) := by
  unfold coeffwiseEulerDeriv
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), closureEulerDeriv_zero]


theorem coeffwiseEulerDeriv_add (S : gaussFieldSetting p CC) (i : Fin S.g) {P Q : Polynomial CC}
    (hP : ∀ n, P.coeff n ∈ S.FF0) (hQ : ∀ n, Q.coeff n ∈ S.FF0) :
    coeffwiseEulerDeriv S i (P + Q) = coeffwiseEulerDeriv S i P + coeffwiseEulerDeriv S i Q := by
  ext m
  rw [Polynomial.coeff_add, coeffwiseEulerDeriv_coeff, coeffwiseEulerDeriv_coeff, coeffwiseEulerDeriv_coeff, Polynomial.coeff_add,
    closureEulerDeriv_add S i (hP m) (hQ m)]

theorem coeffwiseEulerDeriv_mul (S : gaussFieldSetting p CC) (i : Fin S.g) {P Q : Polynomial CC}
    (hP : ∀ n, P.coeff n ∈ S.FF0) (hQ : ∀ n, Q.coeff n ∈ S.FF0) :
    coeffwiseEulerDeriv S i (P * Q) = coeffwiseEulerDeriv S i P * Q + P * coeffwiseEulerDeriv S i Q := by
  ext m
  rw [Polynomial.coeff_add, coeffwiseEulerDeriv_coeff, Polynomial.coeff_mul, Polynomial.coeff_mul,
    Polynomial.coeff_mul, closureEulerDeriv_sum S i _ _ (fun q _ => mul_mem (hP _) (hQ _)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [closureEulerDeriv_mul S i (hP _) (hQ _), coeffwiseEulerDeriv_coeff, coeffwiseEulerDeriv_coeff]
  ring

theorem coeffwiseEulerDeriv_C (S : gaussFieldSetting p CC) (i : Fin S.g) (c : CC) :
    coeffwiseEulerDeriv S i (Polynomial.C c) = Polynomial.C (closureEulerDeriv S i c) := by
  ext m
  rw [coeffwiseEulerDeriv_coeff, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs
  · rfl
  · exact closureEulerDeriv_zero S i

theorem coeff_mul_mem_subfield₂ (K : Subfield CC) {P Q : Polynomial CC} (hP : ∀ n, P.coeff n ∈ K)
    (hQ : ∀ n, Q.coeff n ∈ K) (n : ℕ) : (P * Q).coeff n ∈ K := by
  rw [Polynomial.coeff_mul]
  exact sum_mem fun q _ => mul_mem (hP _) (hQ _)

variable [CharZero CC]

def eulerDerivOfRoot (S : gaussFieldSetting p CC) (i : Fin S.g) : CC :=
  -(coeffwiseEulerDeriv S i S.F).eval S.x / S.F.derivative.eval S.x

def eulerDerivOfPolyEval (S : gaussFieldSetting p CC) (i : Fin S.g) (P : Polynomial CC) : CC :=
  (coeffwiseEulerDeriv S i P).eval S.x + P.derivative.eval S.x * eulerDerivOfRoot S i

theorem eulerDerivOfPolyEval_add (S : gaussFieldSetting p CC) (i : Fin S.g) {P Q : Polynomial CC}
    (hP : ∀ n, P.coeff n ∈ S.FF0) (hQ : ∀ n, Q.coeff n ∈ S.FF0) :
    eulerDerivOfPolyEval S i (P + Q) = eulerDerivOfPolyEval S i P + eulerDerivOfPolyEval S i Q := by
  unfold eulerDerivOfPolyEval
  rw [coeffwiseEulerDeriv_add S i hP hQ, Polynomial.derivative_add, Polynomial.eval_add,
    Polynomial.eval_add]
  ring

theorem eulerDerivOfPolyEval_mul (S : gaussFieldSetting p CC) (i : Fin S.g) {P Q : Polynomial CC}
    (hP : ∀ n, P.coeff n ∈ S.FF0) (hQ : ∀ n, Q.coeff n ∈ S.FF0) :
    eulerDerivOfPolyEval S i (P * Q) = P.eval S.x * eulerDerivOfPolyEval S i Q + Q.eval S.x * eulerDerivOfPolyEval S i P := by
  unfold eulerDerivOfPolyEval
  rw [coeffwiseEulerDeriv_mul S i hP hQ, Polynomial.derivative_mul, Polynomial.eval_add,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_mul]
  ring

theorem eulerDerivOfPolyEval_F (S : gaussFieldSetting p CC) (i : Fin S.g) : eulerDerivOfPolyEval S i S.F = 0 := by
  unfold eulerDerivOfPolyEval eulerDerivOfRoot
  have hde : S.F.derivative.eval S.x ≠ 0 := de_ne_zero_of_charZero S
  field_simp
  ring

theorem eulerDerivOfPolyEval_C (S : gaussFieldSetting p CC) (i : Fin S.g) (c : CC) :
    eulerDerivOfPolyEval S i (Polynomial.C c) = closureEulerDeriv S i c := by
  unfold eulerDerivOfPolyEval
  rw [coeffwiseEulerDeriv_C, Polynomial.derivative_C, Polynomial.eval_C, Polynomial.eval_zero, zero_mul,
    add_zero]

theorem exists_eq_F_mul_of_eval_x_eq_zero (S : gaussFieldSetting p CC) {P : Polynomial CC} (hP : ∀ n, P.coeff n ∈ S.FF0)
    (hPx : P.eval S.x = 0) :
    ∃ H : Polynomial CC, (∀ n, H.coeff n ∈ S.FF0) ∧ P = S.F * H := by
  classical
  have hc : ∀ Q : Polynomial CC, (∀ n, Q.coeff n ∈ S.FF0) →
      (↑Q.coeffs : Set CC) ⊆ S.FF0.toSubring := by
    intro Q hQ c hc
    obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hc
    exact hQ n
  have hF := fun n => (S.F_coeff n).1
  set P₀ := P.toSubring S.FF0.toSubring (hc P hP)
  set F₀ := S.F.toSubring S.FF0.toSubring (hc S.F hF)
  have hmP : P₀.map S.FF0.toSubring.subtype = P := Polynomial.map_toSubring _ _ _
  have hmF : F₀.map S.FF0.toSubring.subtype = S.F := Polynomial.map_toSubring _ _ _
  have hF₀ : F₀.Monic := by
    have := S.F_monic
    rw [← hmF] at this
    exact Polynomial.monic_of_injective Subtype.val_injective this
  have hdiv := Polynomial.modByMonic_add_div P₀ F₀
  set R := (P₀ %ₘ F₀).map S.FF0.toSubring.subtype
  set H := (P₀ /ₘ F₀).map S.FF0.toSubring.subtype
  have hPRH : P = R + S.F * H := by
    rw [← hmP, ← hmF, ← hdiv, Polynomial.map_add, Polynomial.map_mul]
  have hRc : ∀ n, R.coeff n ∈ S.FF0 := fun n => by
    rw [Polynomial.coeff_map]; exact ((P₀ %ₘ F₀).coeff n).2
  have hHc : ∀ n, H.coeff n ∈ S.FF0 := fun n => by
    rw [Polynomial.coeff_map]; exact ((P₀ /ₘ F₀).coeff n).2
  have hR0 : R = 0 := by
    by_contra hne
    have hRx : R.eval S.x = 0 := by
      rw [hPRH, Polynomial.eval_add, Polynomial.eval_mul, S.F_root, zero_mul, add_zero] at hPx
      exact hPx
    have h1 := S.F_min R hne hRc hRx
    have h2 : (P₀ %ₘ F₀).degree < F₀.degree := Polynomial.degree_modByMonic_lt _ hF₀
    have h3 : R.degree < S.F.degree := by
      rw [← hmF, Polynomial.degree_map_eq_of_injective Subtype.val_injective,
        Polynomial.degree_map_eq_of_injective Subtype.val_injective]
      exact h2
    have h4 := Polynomial.natDegree_lt_natDegree hne h3
    omega
  exact ⟨H, hHc, by rw [hPRH, hR0, zero_add]⟩

theorem eulerDerivOfPolyEval_zero_of (S : gaussFieldSetting p CC) (i : Fin S.g) {P : Polynomial CC}
    (hP : ∀ n, P.coeff n ∈ S.FF0) (hPx : P.eval S.x = 0) : eulerDerivOfPolyEval S i P = 0 := by
  obtain ⟨H, hH, rfl⟩ := exists_eq_F_mul_of_eval_x_eq_zero S hP hPx
  rw [eulerDerivOfPolyEval_mul S i (fun n => (S.F_coeff n).1) hH, eulerDerivOfPolyEval_F, S.F_root, zero_mul, mul_zero,
    add_zero]

theorem eulerDerivOfPolyEval_congr (S : gaussFieldSetting p CC) (i : Fin S.g) {P Q : Polynomial CC}
    (hP : ∀ n, P.coeff n ∈ S.FF0) (hQ : ∀ n, Q.coeff n ∈ S.FF0)
    (h : P.eval S.x = Q.eval S.x) : eulerDerivOfPolyEval S i P = eulerDerivOfPolyEval S i Q := by
  have hPQ : ∀ n, (P - Q).coeff n ∈ S.FF0 := fun n => by
    rw [Polynomial.coeff_sub]; exact sub_mem (hP n) (hQ n)
  have h0 := eulerDerivOfPolyEval_zero_of S i hPQ (by rw [Polynomial.eval_sub, h, sub_self])
  have h1 := eulerDerivOfPolyEval_add S i hQ hPQ
  rw [add_sub_cancel, h0, add_zero] at h1
  exact h1

open Classical in
def simpleExtEulerDeriv (S : gaussFieldSetting p CC) (i : Fin S.g) (z : CC) : CC :=
  if h : z ∈ S.FF then eulerDerivOfPolyEval S i (Classical.choose (exists_polynomial_eval_x_of_mem_FF S z h)) else 0

theorem simpleExtEulerDeriv_eq (S : gaussFieldSetting p CC) (i : Fin S.g) {P : Polynomial CC}
    (hP : ∀ n, P.coeff n ∈ S.FF0) : simpleExtEulerDeriv S i (P.eval S.x) = eulerDerivOfPolyEval S i P := by
  have hz : P.eval S.x ∈ S.FF :=
    eval_mem_subfield_of_coeff_mem₂ S.FF P (fun n => coe_FF0_subset_FF S (hP n)) (generator_x_mem_FF S)
  unfold simpleExtEulerDeriv
  rw [dif_pos hz]
  have hs := Classical.choose_spec (exists_polynomial_eval_x_of_mem_FF S _ hz)
  exact eulerDerivOfPolyEval_congr S i hs.1 hP hs.2.symm

theorem logDerivationsExist_thm : logDerivationsExist := by
  intro p _ CC _ _ _ _ _ S
  have hrep : ∀ a ∈ S.FF, ∃ P : Polynomial CC, (∀ n, P.coeff n ∈ S.FF0) ∧ a = P.eval S.x :=
    exists_polynomial_eval_x_of_mem_FF S
  have hC0 : ∀ c ∈ S.FF0, ∀ n, (Polynomial.C c).coeff n ∈ S.FF0 := fun c hc n => by
    rw [Polynomial.coeff_C]; split_ifs
    · exact hc
    · exact zero_mem _
  have hDc : ∀ i, ∀ c ∈ S.FF0, simpleExtEulerDeriv S i c = closureEulerDeriv S i c := fun i c hc => by
    have := simpleExtEulerDeriv_eq S i (hC0 c hc)
    rw [Polynomial.eval_C, eulerDerivOfPolyEval_C] at this
    exact this
  have hyp161 := coe_FF0_subset_FF S
  refine ⟨simpleExtEulerDeriv S, fun i => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro a ha
    obtain ⟨P, hP, rfl⟩ := hrep a ha
    rw [simpleExtEulerDeriv_eq S i hP]
    unfold eulerDerivOfPolyEval eulerDerivOfRoot
    have hPD : ∀ n, (coeffwiseEulerDeriv S i P).coeff n ∈ S.FF := fun n => by
      rw [coeffwiseEulerDeriv_coeff]; exact hyp161 (closureEulerDeriv_mem S i (hP n))
    have hFD : ∀ n, (coeffwiseEulerDeriv S i S.F).coeff n ∈ S.FF := fun n => by
      rw [coeffwiseEulerDeriv_coeff]; exact hyp161 (closureEulerDeriv_mem S i (S.F_coeff n).1)
    have hx := generator_x_mem_FF S
    refine add_mem (eval_mem_subfield_of_coeff_mem₂ S.FF _ hPD hx) (mul_mem ?_ (div_mem (neg_mem
      (eval_mem_subfield_of_coeff_mem₂ S.FF _ hFD hx)) ?_))
    · exact eval_mem_subfield_of_coeff_mem₂ S.FF _ (derivative_coeff_mem_subfield S.FF P fun n => hyp161 (hP n)) hx
    · exact eval_mem_subfield_of_coeff_mem₂ S.FF _ (derivative_coeff_mem_subfield S.FF S.F
        fun n => hyp161 (S.F_coeff n).1) hx
  · intro a ha b hb
    obtain ⟨P, hP, rfl⟩ := hrep a ha
    obtain ⟨Q, hQ, rfl⟩ := hrep b hb
    have hPQ : ∀ n, (P + Q).coeff n ∈ S.FF0 := fun n => by
      rw [Polynomial.coeff_add]; exact add_mem (hP n) (hQ n)
    rw [← Polynomial.eval_add, simpleExtEulerDeriv_eq S i hPQ, simpleExtEulerDeriv_eq S i hP, simpleExtEulerDeriv_eq S i hQ,
      eulerDerivOfPolyEval_add S i hP hQ]
  · intro a ha b hb
    obtain ⟨P, hP, rfl⟩ := hrep a ha
    obtain ⟨Q, hQ, rfl⟩ := hrep b hb
    rw [← Polynomial.eval_mul, simpleExtEulerDeriv_eq S i (coeff_mul_mem_subfield₂ S.FF0 hP hQ),
      simpleExtEulerDeriv_eq S i hP, simpleExtEulerDeriv_eq S i hQ, eulerDerivOfPolyEval_mul S i hP hQ]
  · intro c hc
    have hc0 : c ∈ S.FF0 := C'_le_FF0 S hc
    rw [hDc i c hc0, closureEulerDeriv_eq S i ⟨c, hc0⟩]
    have hcCy : c ∈ gaussRationalFunctionField S := Subfield.subset_closure (Or.inl hc)
    rw [show (⟨c, hc0⟩ : S.FF0) = adjoinInclusionClosure S ⟨c, hcCy⟩ from rfl, eulerDerivExtension_ι,
      eulerDerivOnAdjoin_spec S i ⟨c, hcCy⟩
        (algebraMap _ _ (MvPolynomial.C ⟨c, hc⟩ : MvPolynomial (Fin S.g) S.C'))
        (by rw [ratFuncEmbedding_alg]; show MvPolynomial.eval₂ _ _ (MvPolynomial.C _) = c
            rw [MvPolynomial.eval₂_C]; rfl)]
    unfold ratFuncEulerDeriv
    rw [fractionPartialDeriv_C, mul_zero, map_zero]
  · intro j
    have hyCy : S.y j ∈ gaussRationalFunctionField S := Subfield.subset_closure (Or.inr ⟨j, rfl⟩)
    have hy0 : S.y j ∈ S.FF0 := gaussRationalFunctionField_subset_FF0 S hyCy
    rw [hDc i _ hy0, closureEulerDeriv_eq S i ⟨S.y j, hy0⟩,
      show (⟨S.y j, hy0⟩ : S.FF0) = adjoinInclusionClosure S ⟨S.y j, hyCy⟩ from rfl, eulerDerivExtension_ι,
      eulerDerivOnAdjoin_spec S i ⟨S.y j, hyCy⟩
        (algebraMap _ _ (MvPolynomial.X j : MvPolynomial (Fin S.g) S.C'))
        (by rw [ratFuncEmbedding_alg]; show MvPolynomial.eval₂ _ _ (MvPolynomial.X j) = _
            rw [MvPolynomial.eval₂_X])]
    unfold ratFuncEulerDeriv
    rw [fractionPartialDeriv_X]
    split_ifs with h
    · subst h; rw [mul_one, ratFuncEmbedding_alg]; show MvPolynomial.eval₂ _ _ (MvPolynomial.X i) = _
      rw [MvPolynomial.eval₂_X]
    · rw [mul_zero, map_zero]
  · refine ⟨1, fun a ha ha1 => ?_⟩
    rw [hDc i a ha]
    exact (closureEulerDeriv_norm S i ha).trans ha1

end AbsoluteGrothendieck.GaussFields.LogDerivativeLimits

end
