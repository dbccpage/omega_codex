import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.WeightParts

noncomputable section
namespace ProPGrothendieck.SO.A.U
open PowerSeries Matrix ProPGrothendieck.SO.P Finset
theorem multiset_eq_of_power_sums_eq {k : Type} [Field k] [CharZero k] {M M' : Multiset k} (h : ∀ j : ℕ, (M.map (· ^ j)).sum = (M'.map (· ^ j)).sum) : M = M' := by
  classical
  have e : ∀ (P : Polynomial k) (N : Multiset k), (N.map fun x => P.eval x).sum = ∑ j ∈ P.support, P.coeff j * (N.map (· ^ j)).sum := fun P N => by
    induction N using Multiset.induction_on with
    | empty => simp
    | cons a N ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih]
      simp only [Multiset.map_cons, Multiset.sum_cons, mul_add, sum_add_distrib]
      rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  ext z
  let P : Polynomial k := ∏ w ∈ (M + M').toFinset.erase z, (Polynomial.X - Polynomial.C w)
  have c : ∀ N : Multiset k, (∀ x ∈ N, x ∈ M + M') → (N.map fun x => P.eval x).sum = N.count z * P.eval z := by
    intro N
    induction N using Multiset.induction_on with
    | empty => simp
    | cons a N ih =>
      intro hN
      rw [Multiset.map_cons, Multiset.sum_cons, ih fun x hx => hN x (Multiset.mem_cons_of_mem hx), Multiset.count_cons]
      by_cases ha : z = a
      · subst ha; simp; ring
      · have : P.eval a = 0 := by
          rw [Polynomial.eval_prod]
          exact prod_eq_zero (mem_erase.2 ⟨Ne.symm ha, Multiset.mem_toFinset.2 (hN a (Multiset.mem_cons_self a N))⟩) (by simp)
        simp [this, ha]
  have hz : P.eval z ≠ 0 := by
    rw [Polynomial.eval_prod]
    exact prod_ne_zero_iff.2 fun w hw => by simpa [sub_eq_zero] using (ne_of_mem_erase hw).symm
  have q : (M.map fun x => P.eval x).sum = (M'.map fun x => P.eval x).sum := by rw [e, e]; exact sum_congr rfl fun j _ => by rw [h]
  rw [c M fun x hx => Multiset.mem_add.2 (.inl hx), c M' fun x hx => Multiset.mem_add.2 (.inr hx)] at q
  exact_mod_cast mul_right_cancel₀ hz q
theorem false_of_too_few_high_weights {r m : ℕ} (w : Fin (r + 1) → ℝ) (E N : ℝ) (I : Fin (m + 1) → Fin (r + 1)) (hI : Function.Injective I) (h0 : ∃ b, I b = 0) (w0 : w 0 = 0) (E0 : 0 < E) (N0 : 0 ≤ N)
    (hc : m + 1 = 2 + (univ.filter (E ≤ w ·)).card) (hs : ∑ b, w (I b) = E + ∑ i ∈ univ.filter (E ≤ w ·), w i + N) : False := by
  classical
  set H := univ.filter (E ≤ w ·) with hH
  set J := univ.image I with hJ
  have cJ : J.card = m + 1 := by rw [hJ, card_image_of_injective _ hI]; simp
  have sJ : ∑ b, w (I b) = ∑ i ∈ J, w i := (sum_image fun a _ b _ q => hI q).symm
  have z : (0 : Fin (r + 1)) ∈ J \ H := mem_sdiff.2 ⟨h0.elim fun b q => mem_image.2 ⟨b, mem_univ _, q⟩, fun q => by
    have := (mem_filter.1 q).2; rw [w0] at this; exact absurd E0 (not_lt.2 this)⟩
  have a1 := sum_inter_add_sum_sdiff J H w
  have a2 := sum_inter_add_sum_sdiff H J w
  have c1 := card_inter_add_card_sdiff J H
  have c2 := card_inter_add_card_sdiff H J
  rw [inter_comm H J] at a2 c2
  have a3 := add_sum_erase (J \ H) w z
  have c3 := card_erase_of_mem z
  have c4 : ((J \ H).erase 0).card = 1 + (H \ J).card := by omega
  have l1 : ∑ i ∈ (J \ H).erase 0, w i < ((J \ H).erase 0).card • E := by
    rw [← sum_const]
    exact sum_lt_sum_of_nonempty (card_pos.1 (by omega)) fun i hi => not_le.1 fun q => (mem_sdiff.1 (mem_of_mem_erase hi)).2 (mem_filter.2 ⟨mem_univ _, q⟩)
  have l2 : (H \ J).card • E ≤ ∑ i ∈ H \ J, w i := card_nsmul_le_sum _ _ _ fun i hi => (mem_filter.1 (mem_sdiff.1 hi).1).2
  rw [c4] at l1
  simp only [nsmul_eq_mul] at l1 l2
  push_cast at l1
  linarith
theorem injective_mulVec_map_of_linearIndependent {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] (φ : R →+* R') (hφ : Function.Injective φ) {r m : ℕ} (P : Matrix (Fin r) (Fin m) R) (h : LinearIndependent R Pᵀ) :
    Function.Injective (P.map φ).mulVec := by
  have ex : ∀ i, ∃ y : Fin r → R, (∀ j ≠ i, y ⬝ᵥ Pᵀ j = 0) ∧ y ⬝ᵥ Pᵀ i ≠ 0 := fun i => by
    obtain ⟨y, y1, y2⟩ := dp (S := Submodule.span R (Pᵀ '' (Set.univ \ {i}))) (x := Pᵀ i) fun f f0 hf => f0 (h.eq_zero_of_smul_mem_span i f hf)
    exact ⟨y, fun j hj => y1 _ (Submodule.subset_span ⟨j, ⟨trivial, hj⟩, rfl⟩), y2⟩
  choose y y1 y2 using ex
  have e : (of y : Matrix (Fin m) (Fin r) R) * P = diagonal fun i => y i ⬝ᵥ Pᵀ i := Matrix.ext fun i j => by
    by_cases q : i = j
    · subst q; simp [Matrix.mul_apply, dotProduct]
    · rw [diagonal_apply_ne _ q]; exact y1 i j (Ne.symm q)
  intro v v' hv
  have e2 := congrArg (fun M => M.map φ) e
  simp only [Matrix.map_mul] at e2
  have e3 := congrArg ((of y : Matrix (Fin m) (Fin r) R).map φ).mulVec hv
  simp only [mulVec_mulVec, e2, diagonal_map (map_zero φ)] at e3
  funext i
  have e4 := congrFun e3 i
  rw [mulVec_diagonal, mulVec_diagonal] at e4
  exact mul_left_cancel₀ ((map_ne_zero_iff φ hφ).2 (y2 i)) e4
theorem weight_derivation_add {A : Type} [CommRing A] (β : A) (f g : PolynomialPowerSeries A) : WeightedDerivative β (f + g) = WeightedDerivative β f + WeightedDerivative β g := PowerSeries.ext fun j => by
  simp [WeightedDerivative, smul_add, add_add_add_comm]
theorem weight_derivation_sum {A J : Type} [CommRing A] (β : A) (s : Finset J) (f : J → PolynomialPowerSeries A) : WeightedDerivative β (∑ i ∈ s, f i) = ∑ i ∈ s, WeightedDerivative β (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact PowerSeries.ext fun j => by simp [WeightedDerivative]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, weight_derivation_add, ih]
theorem intertwiner_mul {Ω : Type} [Field Ω] (β : Ω) {r s t : ℕ} {u : Matrix (Fin r) (Fin s) (PolynomialPowerSeries Ω)} {v : Matrix (Fin s) (Fin t) (PolynomialPowerSeries Ω)} {μ : Fin r → Ω} {μ₁ : Fin s → Ω} {ν : Fin t → Ω} {n' : Matrix (Fin r) (Fin r) (PolynomialPowerSeries Ω)} {n₁ : Matrix (Fin s) (Fin s) (PolynomialPowerSeries Ω)} {n : Matrix (Fin t) (Fin t) (PolynomialPowerSeries Ω)}
    (hu : ∀ a c, X * (WeightedDerivative β (u a c) + (μ a - μ₁ c) • u a c) = (n' * u - u * n₁) a c) (hv : ∀ c b, X * (WeightedDerivative β (v c b) + (μ₁ c - ν b) • v c b) = (n₁ * v - v * n) c b) (a b) :
    X * (WeightedDerivative β ((u * v) a b) + (μ a - ν b) • (u * v) a b) = (n' * (u * v) - u * v * n) a b := by
  have e : n' * (u * v) - u * v * n = (n' * u - u * n₁) * v + u * (n₁ * v - v * n) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
  rw [e, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply, weight_derivation_sum, smul_sum, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [← hu, ← hv, weightedDerivative_mul]
  simp only [Algebra.smul_def, map_sub]
  ring
theorem injective_of_map_X_ne_zero {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (j : k⟦X⟧ →ₐ[k] Ω) (h : j X ≠ 0) : Function.Injective j := (injective_iff_map_eq_zero j).2 fun f hf => by
  by_contra f0
  rw [← X_pow_order_mul_divXPowOrder (f := f), map_mul, map_pow] at hf
  exact mul_ne_zero (pow_ne_zero _ h) ((isUnit_divided_by_X_pow_order f0).map j).ne_zero hf
end ProPGrothendieck.SO.A.U
