import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.Derivations

open MvPolynomial

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

section Poly

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {d : ℕ}

def subst_y (g : Matrix (Fin (d + 1)) (Fin (d + 1)) K) (j : Fin (d + 1)) :
    MvPolynomial (Fin (d + 1)) K :=
  ∑ l, C (g j l) * X l

def subst_σ (g : Matrix (Fin (d + 1)) (Fin (d + 1)) K) :
    MvPolynomial (Fin (d + 1)) K →ₐ[K] MvPolynomial (Fin (d + 1)) K :=
  aeval (subst_y g)

theorem subst_σ_X (g : Matrix (Fin (d + 1)) (Fin (d + 1)) K) (j : Fin (d + 1)) :
    subst_σ g (X j) = subst_y g j :=
  aeval_X _ _

theorem subst_σ_C (g : Matrix (Fin (d + 1)) (Fin (d + 1)) K) (c : K) :
    subst_σ g (C c) = C c := by
  rw [subst_σ, aeval_C, algebraMap_eq]

theorem subst_σ_comp (g h : Matrix (Fin (d + 1)) (Fin (d + 1)) K) :
    (subst_σ g).comp (subst_σ h) = subst_σ (h * g) := by
  apply MvPolynomial.algHom_ext
  intro j
  rw [AlgHom.comp_apply, subst_σ_X, subst_σ_X, subst_y, subst_y, map_sum]
  simp only [map_mul, subst_σ_C, subst_σ_X, subst_y, Matrix.mul_apply, map_sum, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem subst_σ_one : subst_σ (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) K) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext
  intro j
  rw [subst_σ_X, subst_y, AlgHom.id_apply]
  simp [Matrix.one_apply, apply_ite C, ite_mul]

theorem mvGaussNorm_C_mul_X (c : K) (l : Fin (d + 1)) :
    mvGaussNorm (C c * X l : MvPolynomial (Fin (d + 1)) K) = ‖c‖ := by
  rw [mvGaussNorm_mul]
  have h1 : mvGaussNorm (C c : MvPolynomial (Fin (d + 1)) K) = ‖c‖ := mvPolyGaussNorm_C c
  have h2 : mvGaussNorm (X l : MvPolynomial (Fin (d + 1)) K) = 1 := mvPolyGaussNorm_X l
  rw [h1, h2, mul_one]

theorem mvGaussNorm_zero : mvGaussNorm (0 : MvPolynomial (Fin (d + 1)) K) = 0 :=
  (mvGaussNorm_eq_zero_iff _).2 rfl

theorem mvGaussNorm_add_eq_of_lt {P Q : MvPolynomial (Fin (d + 1)) K} (h : mvGaussNorm Q < mvGaussNorm P) :
    mvGaussNorm (P + Q) = mvGaussNorm P := by
  apply le_antisymm
  · exact (mvGaussNorm_add_le P Q).trans (max_le le_rfl h.le)
  · by_contra hlt
    push Not at hlt
    have := mvGaussNorm_sub_le_max (P + Q) Q
    rw [add_sub_cancel_right] at this
    exact absurd this (not_le.2 (max_lt hlt h))

def subst_close (r : ℝ) (P Q : MvPolynomial (Fin (d + 1)) K) : Prop :=
  mvGaussNorm P ≤ 1 ∧ mvGaussNorm Q ≤ 1 ∧ mvGaussNorm (P - Q) ≤ r

theorem subst_close_one {r : ℝ} (hr : 0 ≤ r) :
    subst_close r (1 : MvPolynomial (Fin (d + 1)) K) 1 := by
  have h1 : mvGaussNorm (1 : MvPolynomial (Fin (d + 1)) K) = 1 := mvPolyGaussNorm_one
  refine ⟨h1.le, h1.le, ?_⟩
  rw [sub_self, mvGaussNorm_zero]
  exact hr

theorem subst_close_mul {r : ℝ} {P Q P' Q' : MvPolynomial (Fin (d + 1)) K}
    (h : subst_close r P Q) (h' : subst_close r P' Q') :
    subst_close r (P * P') (Q * Q') := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  refine ⟨?_, ?_, ?_⟩
  · rw [mvGaussNorm_mul]; exact mul_le_one₀ h1 (mvGaussNorm_nonneg _) h1'
  · rw [mvGaussNorm_mul]; exact mul_le_one₀ h2 (mvGaussNorm_nonneg _) h2'
  · have e : P * P' - Q * Q' = P * (P' - Q') + (P - Q) * Q' := by ring
    rw [e]
    refine (mvGaussNorm_add_le _ _).trans (max_le ?_ ?_)
    · rw [mvGaussNorm_mul]
      calc mvGaussNorm P * mvGaussNorm (P' - Q') ≤ 1 * r :=
            mul_le_mul h1 h3' (mvGaussNorm_nonneg _) zero_le_one
        _ = r := one_mul r
    · rw [mvGaussNorm_mul]
      calc mvGaussNorm (P - Q) * mvGaussNorm Q' ≤ r * 1 :=
            mul_le_mul h3 h2' (mvGaussNorm_nonneg _) ((mvGaussNorm_nonneg _).trans h3)
        _ = r := mul_one r

theorem subst_close_pow {r : ℝ} (hr : 0 ≤ r) {P Q : MvPolynomial (Fin (d + 1)) K}
    (h : subst_close r P Q) (k : ℕ) : subst_close r (P ^ k) (Q ^ k) := by
  induction k with
  | zero => simpa using subst_close_one hr
  | succ k ih => rw [pow_succ, pow_succ]; exact subst_close_mul ih h

theorem subst_close_prod {r : ℝ} (hr : 0 ≤ r) {ι : Type} (t : Finset ι)
    (P Q : ι → MvPolynomial (Fin (d + 1)) K) (h : ∀ i ∈ t, subst_close r (P i) (Q i)) :
    subst_close r (∏ i ∈ t, P i) (∏ i ∈ t, Q i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using subst_close_one hr
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact subst_close_mul (h a (Finset.mem_insert_self a t))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem subst_radius (g : Matrix (Fin (d + 1)) (Fin (d + 1)) K)
    (hg : ∀ j l, ‖g j l - if j = l then 1 else 0‖ < 1) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ j l, ‖g j l - if j = l then 1 else 0‖ ≤ r := by
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (d + 1) × Fin (d + 1)))
    (fun p => ‖g p.1 p.2 - if p.1 = p.2 then 1 else 0‖) Finset.univ_nonempty
  exact ⟨_, norm_nonneg _, hg p.1 p.2, fun j l => hp (j, l) (Finset.mem_univ _)⟩

theorem subst_y_sub_X (g : Matrix (Fin (d + 1)) (Fin (d + 1)) K) (j : Fin (d + 1)) :
    subst_y g j - X j = ∑ l, C (g j l - if j = l then 1 else 0) * X l := by
  simp [subst_y, map_sub, sub_mul, Finset.sum_sub_distrib, apply_ite C, ite_mul]

theorem subst_close_y {g : Matrix (Fin (d + 1)) (Fin (d + 1)) K} {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (hr : ∀ j l, ‖g j l - if j = l then 1 else 0‖ ≤ r) (j : Fin (d + 1)) :
    subst_close r (subst_y g j) (X j) := by
  have hd : mvGaussNorm (subst_y g j - X j) ≤ r := by
    rw [subst_y_sub_X]
    exact mvGaussNorm_sum_le _ _ hr0 fun l _ => by rw [mvGaussNorm_C_mul_X]; exact hr j l
  have hX : mvGaussNorm (X j : MvPolynomial (Fin (d + 1)) K) = 1 := mvPolyGaussNorm_X j
  refine ⟨?_, hX.le, hd⟩
  have e : subst_y g j = X j + (subst_y g j - X j) := by ring
  rw [e]
  exact (mvGaussNorm_add_le _ _).trans (max_le hX.le (hd.trans hr1.le))

theorem subst_σ_monomial (g : Matrix (Fin (d + 1)) (Fin (d + 1)) K) (s : Fin (d + 1) →₀ ℕ)
    (c : K) : subst_σ g (monomial s c) = C c * ∏ j ∈ s.support, subst_y g j ^ s j := by
  rw [monomial_eq, map_mul, subst_σ_C, Finsupp.prod, map_prod]
  simp only [map_pow, subst_σ_X]

theorem mvGaussNorm_subst_sub_le {g : Matrix (Fin (d + 1)) (Fin (d + 1)) K} {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (hr : ∀ j l, ‖g j l - if j = l then 1 else 0‖ ≤ r)
    (P : MvPolynomial (Fin (d + 1)) K) :
    mvGaussNorm (subst_σ g P - P) ≤ r * mvGaussNorm P := by
  have e : subst_σ g P - P = ∑ v ∈ P.support,
      C (P.coeff v) * ((∏ j ∈ v.support, subst_y g j ^ v j) - ∏ j ∈ v.support, X j ^ v j) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [subst_σ_monomial, monomial_eq, Finsupp.prod]
    ring
  rw [e]
  refine mvGaussNorm_sum_le _ _ (mul_nonneg hr0 (mvGaussNorm_nonneg _)) fun v _ => ?_
  rw [mvGaussNorm_mul]
  have hC : mvGaussNorm (C (P.coeff v) : MvPolynomial (Fin (d + 1)) K) = ‖P.coeff v‖ := mvPolyGaussNorm_C _
  rw [hC, mul_comm r]
  have hcl := subst_close_prod hr0 v.support (fun j => subst_y g j ^ v j) (fun j => X j ^ v j)
    fun j _ => subst_close_pow hr0 (subst_close_y hr0 hr1 hr j) (v j)
  exact mul_le_mul (norm_coeff_le_mvGaussNorm P v) hcl.2.2 (mvGaussNorm_nonneg _) (mvGaussNorm_nonneg _)

theorem mvGaussNorm_subst (g : Matrix (Fin (d + 1)) (Fin (d + 1)) K)
    (hg : ∀ j l, ‖g j l - if j = l then 1 else 0‖ < 1) (P : MvPolynomial (Fin (d + 1)) K) :
    mvGaussNorm (subst_σ g P) = mvGaussNorm P := by
  obtain ⟨r, hr0, hr1, hr⟩ := subst_radius g hg
  by_cases hP : P = 0
  · rw [hP, map_zero]
  have hpos : 0 < mvGaussNorm P := (mvGaussNorm_nonneg P).lt_of_ne' (mvGaussNorm_ne_zero hP)
  have hlt : mvGaussNorm (subst_σ g P - P) < mvGaussNorm P :=
    (mvGaussNorm_subst_sub_le hr0 hr1 hr P).trans_lt (mul_lt_of_lt_one_left hpos hr1)
  have e : subst_σ g P = P + (subst_σ g P - P) := by ring
  rw [e, mvGaussNorm_add_eq_of_lt hlt]

theorem subst_σ_injective (g : Matrix (Fin (d + 1)) (Fin (d + 1)) K)
    (hg : ∀ j l, ‖g j l - if j = l then 1 else 0‖ < 1) : Function.Injective (subst_σ g) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  have h := mvGaussNorm_subst g hg P
  rw [hP, mvGaussNorm_zero] at h
  exact (mvGaussNorm_eq_zero_iff P).1 h.symm

theorem subst_σ_linear (g : Matrix (Fin (d + 1)) (Fin (d + 1)) K) (v : Fin (d + 1) → K) :
    subst_σ g (∑ j, C (v j) * X j) = ∑ l, C ((Matrix.vecMul v g) l) * X l := by
  simp only [map_sum, map_mul, subst_σ_C, subst_σ_X, subst_y, Finset.mul_sum, Matrix.vecMul,
    dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem subst_det_ne_zero (g : Matrix (Fin (d + 1)) (Fin (d + 1)) K)
    (hg : ∀ j l, ‖g j l - if j = l then 1 else 0‖ < 1) : g.det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hvg⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  apply hv
  have h1 : subst_σ g (∑ j, C (v j) * X j) = 0 := by
    rw [subst_σ_linear, hvg]
    simp
  have h2 := subst_σ_injective g hg (h1.trans (map_zero _).symm)
  funext j
  have h3 := congrArg (eval (Pi.single j 1)) h2
  simpa [Pi.single_apply] using h3

def subst_e (g : Matrix (Fin (d + 1)) (Fin (d + 1)) K)
    (hg : ∀ j l, ‖g j l - if j = l then 1 else 0‖ < 1) :
    MvPolynomial (Fin (d + 1)) K ≃ₐ[K] MvPolynomial (Fin (d + 1)) K :=
  AlgEquiv.ofAlgHom (subst_σ g) (subst_σ g⁻¹)
    (by rw [subst_σ_comp, Matrix.nonsing_inv_mul g (isUnit_iff_ne_zero.2 (subst_det_ne_zero g hg)),
      subst_σ_one])
    (by rw [subst_σ_comp, Matrix.mul_nonsing_inv g (isUnit_iff_ne_zero.2 (subst_det_ne_zero g hg)),
      subst_σ_one])

theorem subst_e_apply (g : Matrix (Fin (d + 1)) (Fin (d + 1)) K)
    (hg : ∀ j l, ‖g j l - if j = l then 1 else 0‖ < 1) (P : MvPolynomial (Fin (d + 1)) K) :
    subst_e g hg P = subst_σ g P := rfl

theorem subst_pderiv (g : Matrix (Fin (d + 1)) (Fin (d + 1)) K) (l : Fin (d + 1))
    (P : MvPolynomial (Fin (d + 1)) K) :
    pderiv l (subst_σ g P) = subst_σ g (∑ j, C (g j l) * pderiv j P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p n hp =>
    have hy : pderiv l (subst_y g n) = C (g n l) := by
      simp [subst_y, pderiv_X, Pi.single_apply]
    have hs : ∑ j, C (g j l) * pderiv j (p * X n) =
        C (g n l) * p + X n * ∑ j, C (g j l) * pderiv j p := by
      simp only [Derivation.leibniz, smul_eq_mul, pderiv_X, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]
      congr 1
      · rw [Finset.sum_eq_single n (fun j _ hj => by simp [Ne.symm hj])
          (by simp)]
        simp
      · exact Finset.sum_congr rfl fun j _ => by ring
    rw [map_mul, Derivation.leibniz, hp, subst_σ_X, hy, hs, map_add, map_mul, map_mul, subst_σ_C,
      subst_σ_X, smul_eq_mul, smul_eq_mul]
    ring

end Poly

section Field

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {d : ℕ}

def subst_τ (g : Matrix (Fin (d + 1)) (Fin (d + 1)) K)
    (hg : ∀ j l, ‖g j l - if j = l then 1 else 0‖ < 1) : MvRationalFunctionField K d ≃+* MvRationalFunctionField K d :=
  IsFractionRing.ringEquivOfRingEquiv (subst_e g hg).toRingEquiv

variable (g : Matrix (Fin (d + 1)) (Fin (d + 1)) K)
  (hg : ∀ j l, ‖g j l - if j = l then 1 else 0‖ < 1)

theorem subst_τ_alg (p : MvPolynomial (Fin (d + 1)) K) :
    subst_τ g hg (algebraMap (MvPolynomial (Fin (d + 1)) K) (MvRationalFunctionField K d) p) =
      algebraMap (MvPolynomial (Fin (d + 1)) K) (MvRationalFunctionField K d) (subst_σ g p) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ p

theorem subst_alg_K (c : K) :
    algebraMap K (MvRationalFunctionField K d) c =
      algebraMap (MvPolynomial (Fin (d + 1)) K) (MvRationalFunctionField K d) (C c) := by
  rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin (d + 1)) K), algebraMap_eq]

theorem subst_τ_κ (c : K) :
    subst_τ g hg (algebraMap K (MvRationalFunctionField K d) c) = algebraMap K (MvRationalFunctionField K d) c := by
  rw [subst_alg_K, subst_τ_alg, subst_σ_C]

theorem subst_τ_abs (z : MvRationalFunctionField K d) :
    rationalGaussAbs K d (subst_τ g hg z) = rationalGaussAbs K d z := by
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin (d + 1)) K) z
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have hσq : subst_σ g q ≠ 0 := fun h =>
    hq0 (subst_σ_injective g hg (h.trans (map_zero _).symm))
  rw [map_div₀, subst_τ_alg, subst_τ_alg, rationalGaussAbs_div_eq_mvGaussNorm_div _ _ hσq, rationalGaussAbs_div_eq_mvGaussNorm_div _ _ hq0, mvGaussNorm_subst g hg,
    mvGaussNorm_subst g hg]

def subst_S (l : Fin (d + 1)) (x : MvRationalFunctionField K d) : MvRationalFunctionField K d :=
  ∑ j, algebraMap K (MvRationalFunctionField K d) (g j l) * fractionPderivAddHom j x

theorem subst_S_mul (l : Fin (d + 1)) (x y : MvRationalFunctionField K d) :
    subst_S g l (x * y) = x * subst_S g l y + y * subst_S g l x := by
  unfold subst_S
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rationalPderiv_mul]
  ring

theorem subst_S_alg (l : Fin (d + 1)) (p : MvPolynomial (Fin (d + 1)) K) :
    subst_S g l (algebraMap (MvPolynomial (Fin (d + 1)) K) (MvRationalFunctionField K d) p) =
      algebraMap (MvPolynomial (Fin (d + 1)) K) (MvRationalFunctionField K d) (∑ j, C (g j l) * pderiv j p) := by
  simp only [subst_S, rationalPderiv_algebraMap, map_sum, map_mul, subst_alg_K]

theorem subst_chain_rule_rationalFunction (l : Fin (d + 1)) (f : MvRationalFunctionField K d) :
    fractionPderivAddHom l (subst_τ g hg f) = subst_τ g hg (subst_S g l f) := by
  have hp : ∀ p : MvPolynomial (Fin (d + 1)) K,
      fractionPderivAddHom l (subst_τ g hg (algebraMap _ (MvRationalFunctionField K d) p)) =
        subst_τ g hg (subst_S g l (algebraMap _ (MvRationalFunctionField K d) p)) := by
    intro p
    rw [subst_τ_alg, rationalPderiv_algebraMap, subst_S_alg, subst_τ_alg, subst_pderiv]
  obtain ⟨a, b, hb, h⟩ := exists_mul_algebraMap_eq_of_fractionRing f
  have hTb : subst_τ g hg (algebraMap _ (MvRationalFunctionField K d) b) ≠ 0 :=
    (map_ne_zero (subst_τ g hg)).2 (algebraMap_fractionRing_mvPolynomial_ne_zero hb)
  have e1 : fractionPderivAddHom l (subst_τ g hg (algebraMap _ (MvRationalFunctionField K d) a)) =
      subst_τ g hg f * fractionPderivAddHom l (subst_τ g hg (algebraMap _ (MvRationalFunctionField K d) b)) +
        subst_τ g hg (algebraMap _ (MvRationalFunctionField K d) b) * fractionPderivAddHom l (subst_τ g hg f) := by
    rw [← h, map_mul, rationalPderiv_mul]
  have e2 : subst_τ g hg (subst_S g l (algebraMap _ (MvRationalFunctionField K d) a)) =
      subst_τ g hg f * subst_τ g hg (subst_S g l (algebraMap _ (MvRationalFunctionField K d) b)) +
        subst_τ g hg (algebraMap _ (MvRationalFunctionField K d) b) * subst_τ g hg (subst_S g l f) := by
    rw [← h, subst_S_mul, map_add, map_mul, map_mul]
  apply mul_left_cancel₀ hTb
  linear_combination -e1 + hp a - subst_τ g hg f * hp b + e2

def subst_τW : WithAbs (rationalGaussAbs K d) ≃+* WithAbs (rationalGaussAbs K d) :=
  WithAbs.congr (rationalGaussAbs K d) (rationalGaussAbs K d) (subst_τ g hg)

theorem subst_τW_norm (x : WithAbs (rationalGaussAbs K d)) : ‖subst_τW g hg x‖ = ‖x‖ := by
  rw [WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs, subst_τW, WithAbs.congr_apply,
    ← WithAbs.ofAbs_toAbs (rationalGaussAbs K d) (subst_τ g hg x.ofAbs)]
  exact subst_τ_abs g hg _

theorem subst_τW_symm_norm (x : WithAbs (rationalGaussAbs K d)) :
    ‖(subst_τW g hg).symm x‖ = ‖x‖ := by
  conv_rhs => rw [← (subst_τW g hg).apply_symm_apply x]
  rw [subst_τW_norm]

theorem subst_τW_cont : Continuous ((subst_τW g hg : WithAbs (rationalGaussAbs K d) →+*
    WithAbs (rationalGaussAbs K d))) :=
  (AddMonoidHomClass.isometry_of_norm (subst_τW g hg : WithAbs (rationalGaussAbs K d) →+*
    WithAbs (rationalGaussAbs K d)) (subst_τW_norm g hg)).continuous

theorem subst_τW_symm_cont : Continuous (((subst_τW g hg).symm : WithAbs (rationalGaussAbs K d) →+*
    WithAbs (rationalGaussAbs K d))) :=
  (AddMonoidHomClass.isometry_of_norm ((subst_τW g hg).symm : WithAbs (rationalGaussAbs K d) →+*
    WithAbs (rationalGaussAbs K d)) (subst_τW_symm_norm g hg)).continuous

def subst_φ0 : GaussCompletion K d →+* GaussCompletion K d :=
  UniformSpace.Completion.mapRingHom _ (subst_τW_cont g hg)

def subst_φ1 : GaussCompletion K d →+* GaussCompletion K d :=
  UniformSpace.Completion.mapRingHom _ (subst_τW_symm_cont g hg)

theorem subst_φ0_cont : Continuous (subst_φ0 g hg) := by
  rw [subst_φ0, UniformSpace.Completion.coe_mapRingHom]
  exact UniformSpace.Completion.continuous_map

theorem subst_φ1_cont : Continuous (subst_φ1 g hg) := by
  rw [subst_φ1, UniformSpace.Completion.coe_mapRingHom]
  exact UniformSpace.Completion.continuous_map

theorem subst_φ0_ι (f : MvRationalFunctionField K d) :
    subst_φ0 g hg (toGaussCompletion K d f) = toGaussCompletion K d (subst_τ g hg f) := by
  simp only [toGaussCompletion, RingHom.comp_apply, subst_φ0]
  exact UniformSpace.Completion.mapRingHom_coe (subst_τW_cont g hg) _

theorem subst_φ1_ι (f : MvRationalFunctionField K d) :
    subst_φ1 g hg (toGaussCompletion K d f) = toGaussCompletion K d ((subst_τ g hg).symm f) := by
  simp only [toGaussCompletion, RingHom.comp_apply, subst_φ1]
  exact UniformSpace.Completion.mapRingHom_coe (subst_τW_symm_cont g hg) _

def subst_φ : GaussCompletion K d ≃+* GaussCompletion K d :=
  RingEquiv.ofRingHom (subst_φ0 g hg) (subst_φ1 g hg)
    (RingHom.ext fun x => by
      refine isClosed_property (p := fun x => subst_φ0 g hg (subst_φ1 g hg x) = x)
        denseRange_ι (isClosed_eq ((subst_φ0_cont g hg).comp (subst_φ1_cont g hg))
          continuous_id) (fun f => ?_) x
      rw [subst_φ1_ι, subst_φ0_ι, RingEquiv.apply_symm_apply])
    (RingHom.ext fun x => by
      refine isClosed_property (p := fun x => subst_φ1 g hg (subst_φ0 g hg x) = x)
        denseRange_ι (isClosed_eq ((subst_φ1_cont g hg).comp (subst_φ0_cont g hg))
          continuous_id) (fun f => ?_) x
      rw [subst_φ0_ι, subst_φ1_ι, RingEquiv.symm_apply_apply])

theorem subst_φ_apply (x : GaussCompletion K d) : subst_φ g hg x = subst_φ0 g hg x := rfl

theorem subst_φ0_norm (x : GaussCompletion K d) : ‖subst_φ0 g hg x‖ = ‖x‖ := by
  refine isClosed_property (p := fun x => ‖subst_φ0 g hg x‖ = ‖x‖) denseRange_ι
    (isClosed_eq (continuous_norm.comp (subst_φ0_cont g hg)) continuous_norm) (fun f => ?_) x
  rw [subst_φ0_ι, norm_toGaussCompletion_eq_rationalGaussAbs, norm_toGaussCompletion_eq_rationalGaussAbs, subst_τ_abs]

theorem subst_κ_eq (c : K) : gaussCompletionConst K d c = toGaussCompletion K d (algebraMap K (MvRationalFunctionField K d) c) := rfl

theorem subst_φ0_κ (c : K) : subst_φ0 g hg (gaussCompletionConst K d c) = gaussCompletionConst K d c := by
  rw [subst_κ_eq, subst_φ0_ι, subst_τ_κ]

theorem subst_φ0_th (j : Fin (d + 1)) :
    subst_φ0 g hg (gaussCompletionVar K d j) = ∑ l, gaussCompletionConst K d (g j l) * gaussCompletionVar K d l := by
  rw [gaussCompletionVar, subst_φ0_ι, subst_τ_alg, subst_σ_X, subst_y, map_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, map_mul, subst_κ_eq, subst_alg_K, gaussCompletionVar]

theorem subst_chain (l : Fin (d + 1)) (f : GaussCompletion K d) :
    gaussCompletionPderiv K d l (subst_φ0 g hg f) =
      subst_φ0 g hg (∑ j, gaussCompletionConst K d (g j l) * gaussCompletionPderiv K d j f) := by
  refine isClosed_property (p := fun f => gaussCompletionPderiv K d l (subst_φ0 g hg f) =
      subst_φ0 g hg (∑ j, gaussCompletionConst K d (g j l) * gaussCompletionPderiv K d j f)) denseRange_ι ?_ ?_ f
  · exact isClosed_eq ((gaussCompletionPderiv_continuous l).comp (subst_φ0_cont g hg))
      ((subst_φ0_cont g hg).comp (continuous_finsetSum _ fun j _ =>
        continuous_const.mul (gaussCompletionPderiv_continuous j)))
  · intro f
    have hs : ∑ j, gaussCompletionConst K d (g j l) * gaussCompletionPderiv K d j (toGaussCompletion K d f) =
        toGaussCompletion K d (subst_S g l f) := by
      simp only [D_ι_eq, subst_κ_eq, subst_S, map_sum, map_mul]
    rw [hs, subst_φ0_ι, subst_φ0_ι, D_ι_eq, subst_chain_rule_rationalFunction]

end Field

theorem linearSubstitutionAut_thm (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (d : ℕ)
    (g : Matrix (Fin (d + 1)) (Fin (d + 1)) K)
    (hg : ∀ j l, ‖g j l - if j = l then 1 else 0‖ < 1) :
    ∃ φ : GaussCompletion K d ≃+* GaussCompletion K d, Continuous φ ∧ (∀ f, ‖φ f‖ = ‖f‖) ∧
      (∀ c, φ (gaussCompletionConst K d c) = gaussCompletionConst K d c) ∧
      (∀ j, φ (gaussCompletionVar K d j) = ∑ l, gaussCompletionConst K d (g j l) * gaussCompletionVar K d l) ∧
      ∀ l f, gaussCompletionPderiv K d l (φ f) = φ (∑ j, gaussCompletionConst K d (g j l) * gaussCompletionPderiv K d j f) :=
  ⟨subst_φ g hg, subst_φ0_cont g hg, subst_φ0_norm g hg, subst_φ0_κ g hg, subst_φ0_th g hg,
    subst_chain g hg⟩

end AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂
