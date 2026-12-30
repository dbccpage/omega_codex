import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.GaussNormSupremum
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.R2
open Polynomial Finset AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition

variable {Φ : Type} [NontriviallyNormedField Φ] [IsUltrametricDist Φ]

theorem norm_coeff_mul_pow_le_of_grid_bound (T : Finset Φ) (hle : ∀ t ∈ T, ‖t‖ ≤ 1) (hsep : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → 1 ≤ ‖t - t'‖)
    (Q : Φ[X]) (hd : Q.natDegree < T.card) (c : Φ) (hc : c ≠ 0) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ T, ‖Q.eval (c * z)‖ ≤ M) : ∀ k, ‖Q.coeff k‖ * ‖c‖ ^ k ≤ M := by
  classical
  intro k
  have hr : 0 < ‖c‖ := norm_pos_iff.mpr hc
  set v : Φ → Φ := fun t => c * t with hv
  have hinj : Set.InjOn v T := fun t _ t' _ h => mul_left_cancel₀ hc h
  have hdeg : Q.degree < T.card := lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hd)
  have hQ := Lagrange.eq_interpolate hinj hdeg
  have hWb : ∀ i ∈ T, weightedCoeffLeOne ‖c‖ (Lagrange.basis T v i) := by
    intro i hi
    unfold Lagrange.basis
    refine weightedCoeffLeOne_prod hr _ _ fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hjT : j ∈ T := Finset.mem_of_mem_erase hj
    refine weightedCoeffLeOne_basisDivisor hr _ _ ?_ ?_
    · have : v i - v j = c * (i - j) := by simp [hv, mul_sub]
      rw [this, norm_mul]
      have := hsep i hi j hjT (Ne.symm hji)
      nlinarith [norm_nonneg (i - j)]
    · simp only [hv, norm_mul]; nlinarith [hle j hjT, norm_nonneg j]
  rw [hQ]
  simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul]
  have hck : 0 < ‖c‖ ^ k := pow_pos hr k
  rw [← le_div_iff₀ hck]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (div_nonneg hM0 hck.le) ?_
  intro i hi
  rw [norm_mul]
  have h2 : ‖(Lagrange.basis T v i).coeff k‖ ≤ 1 / ‖c‖ ^ k := by
    rw [le_div_iff₀ hck]; exact hWb i hi k
  calc ‖Q.eval (v i)‖ * ‖(Lagrange.basis T v i).coeff k‖ ≤ M * (1 / ‖c‖ ^ k) :=
        mul_le_mul (hM i hi) h2 (norm_nonneg _) hM0
    _ = M / ‖c‖ ^ k := by ring

theorem r2_grid (T : Finset Φ) (hle : ∀ t ∈ T, ‖t‖ ≤ 1) (hsep : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → 1 ≤ ‖t - t'‖) :
    ∀ (g : ℕ) (P : MvPolynomial (Fin g) Φ) (c : Fin g → Φ), (∀ i, c i ≠ 0) → (∀ i, P.degreeOf i < T.card) →
      ∀ M : ℝ, 0 ≤ M → (∀ y : Fin g → Φ, (∀ i, y i ∈ T) → ‖MvPolynomial.eval (fun i => c i * y i) P‖ ≤ M) →
      ∀ I : Fin g →₀ ℕ, ‖MvPolynomial.coeff I P‖ * ∏ i, ‖c i‖ ^ I i ≤ M := by
  intro g
  induction g with
  | zero =>
    intro P c _ _ M _ hM I
    have hI : I = 0 := Subsingleton.elim _ _
    subst hI
    have h := hM (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    have hP : P = MvPolynomial.C (MvPolynomial.coeff 0 P) := CompatibilityTheory.MvPolynomial.eq_C_of_isEmpty P
    rw [hP, MvPolynomial.eval_C] at h
    rw [hP, CompatibilityTheory.MvPolynomial.coeff_C]
    simpa using h
  | succ g ih =>
    intro P c hc hd M hM0 hM I
    set Q := MvPolynomial.finSuccEquiv Φ g P with hQ
    have hr0 : 0 < ‖c 0‖ := norm_pos_iff.mpr (hc 0)
    have key : ∀ k (y' : Fin g → Φ), (∀ i, y' i ∈ T) →
        ‖MvPolynomial.eval (fun i => c i.succ * y' i) (Q.coeff k)‖ ≤ M / ‖c 0‖ ^ k := by
      intro k y' hy'
      rw [le_div_iff₀ (pow_pos hr0 k)]
      have h1 := norm_coeff_mul_pow_le_of_grid_bound T hle hsep (Q.map (MvPolynomial.eval (fun i => c i.succ * y' i)))
        (lt_of_le_of_lt natDegree_map_le (by rw [hQ, MvPolynomial.natDegree_finSuccEquiv]; exact hd 0))
        (c 0) (hc 0) M hM0 (by
          intro z hz
          rw [← MvPolynomial.eval_eq_eval_mv_eval']
          have : (Fin.cons (c 0 * z) (fun i => c i.succ * y' i) : Fin (g + 1) → Φ)
              = fun i => c i * ((Fin.cons z y' : Fin (g + 1) → Φ) i) := by
            funext i; refine Fin.cases ?_ ?_ i <;> simp
          rw [this]
          refine hM _ fun i => ?_
          refine Fin.cases ?_ ?_ i
          · simpa using hz
          · intro j; simpa using hy' j) k
      rwa [Polynomial.coeff_map] at h1
    have hI : I = Finsupp.cons (I 0) (Finsupp.tail I) := (Finsupp.cons_tail I).symm
    have hcoeff : MvPolynomial.coeff I P = MvPolynomial.coeff (Finsupp.tail I) (Q.coeff (I 0)) := by
      rw [hQ, CompatibilityTheory.MvPolynomial.finSuccEquiv_coeff_coeff, ← hI]
    have hIH := ih (Q.coeff (I 0)) (fun i => c i.succ) (fun i => hc i.succ)
      (fun j => lt_of_le_of_lt (MvPolynomial.degreeOf_coeff_finSuccEquiv P j (I 0)) (hd j.succ)) _
      (div_nonneg hM0 (pow_pos hr0 _).le) (key (I 0)) (Finsupp.tail I)
    rw [hcoeff, Fin.prod_univ_succ]
    have htail : ∀ i : Fin g, (Finsupp.tail I) i = I i.succ := fun i => rfl
    simp only [htail] at hIH
    rw [le_div_iff₀ (pow_pos hr0 _)] at hIH
    calc ‖MvPolynomial.coeff (Finsupp.tail I) (Q.coeff (I 0))‖ *
          (‖c 0‖ ^ I 0 * ∏ i : Fin g, ‖c i.succ‖ ^ I i.succ)
        = ‖MvPolynomial.coeff (Finsupp.tail I) (Q.coeff (I 0))‖ *
          (∏ i : Fin g, ‖c i.succ‖ ^ I i.succ) * ‖c 0‖ ^ I 0 := by ring
      _ ≤ M := hIH

theorem r2_prod_sub {ι : Type} (s : Finset ι) (x y : ι → Φ) (r : ι → ℝ) (n : ι → ℕ) {η : ℝ} (hη : 0 ≤ η)
    (hx : ∀ i, ‖x i‖ = r i) (hy : ∀ i, ‖y i‖ = r i) (hxy : ∀ i, ‖x i - y i‖ ≤ η * r i) :
    ‖∏ i ∈ s, x i ^ n i - ∏ i ∈ s, y i ^ n i‖ ≤ η * ∏ i ∈ s, r i ^ n i := by
  classical
  have hr : ∀ i, 0 ≤ r i := fun i => hx i ▸ norm_nonneg _
  have two : ∀ (a b a' b' : Φ) (s t : ℝ), ‖a‖ = s → ‖b'‖ = t → ‖a - a'‖ ≤ η * s → ‖b - b'‖ ≤ η * t →
      ‖a * b - a' * b'‖ ≤ η * (s * t) := by
    intro a b a' b' s t ha hb h1 h2
    have e : a * b - a' * b' = a * (b - b') + (a - a') * b' := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, ha]
      calc s * ‖b - b'‖ ≤ s * (η * t) := mul_le_mul_of_nonneg_left h2 (ha ▸ norm_nonneg _)
        _ = _ := by ring
    · rw [norm_mul, hb]
      calc ‖a - a'‖ * t ≤ (η * s) * t := mul_le_mul_of_nonneg_right h1 (hb ▸ norm_nonneg _)
        _ = _ := by ring
  have hp : ∀ i k, ‖x i ^ k - y i ^ k‖ ≤ η * r i ^ k := fun i k => by
    induction k with
    | zero => simpa using hη
    | succ k ih =>
      rw [pow_succ, pow_succ, pow_succ]
      exact two _ _ _ _ _ _ (by rw [norm_pow, hx]) (hy i) ih (hxy i)
  induction s using Finset.induction_on with
  | empty => simpa using hη
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact two _ _ _ _ _ _ (by rw [norm_pow, hx]) (by rw [norm_prod]; simp [norm_pow, hy]) (hp a _) ih

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.R2
