import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CocycleClause.SimilitudeLifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.FunctionCoefficients
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceRelation.DerivationCriterion

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {σ n : Type} [Fintype n] [DecidableEq n]
omit [DecidableEq n] in
theorem coeff_matrix_mul_eq_sum_antidiagonal [DecidableEq σ] (A B : Matrix n n (PS p σ)) (k l I) :
    (A * B) k l I = ∑ m, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal I, A k m x.1 * B m l x.2 := by
  show coeff I ((A * B) k l) = _
  rw [mul_apply, map_sum]
  exact Finset.sum_congr rfl fun m _ => coeff_mul _ _ _
omit [DecidableEq n] in
theorem norm_coeff_matrix_mul_le₂ {A B : Matrix n n (PS p σ)} {a b c : (σ →₀ ℕ) → ℝ} (u : ∀ k l I, ‖A k l I‖ ≤ a I) (v : ∀ k l I, ‖B k l I‖ ≤ b I) (w : ∀ I J, a I * b J ≤ c (I + J))
    (k l I) : ‖(A * B) k l I‖ ≤ c I := by
  classical
  have : 0 ≤ c I := by simpa using (mul_nonneg ((norm_nonneg _).trans (u k k I)) ((norm_nonneg _).trans (v k k 0))).trans (w I 0)
  rw [coeff_matrix_mul_eq_sum_antidiagonal]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg this fun m _ => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg this fun x h => ?_
  rw [norm_mul, ← Finset.HasAntidiagonal.mem_antidiagonal.1 h]
  exact (mul_le_mul (u _ _ _) (v _ _ _) (norm_nonneg _) ((norm_nonneg _).trans (u k k _))).trans (w _ _)
theorem norm_iteratedDifference_coeff_le (ρ : X.Q →* Matrix n n (PS p σ)) (w : ℕ → (σ →₀ ℕ) → ℝ) (h : ∀ i j I J, w i I * w j J ≤ w (i + j) (I + J)) (a : ∀ y k l I, ‖ρ y k l I‖ ≤ w 0 I)
    (L : List X.Q) (b : ∀ x ∈ L, ∀ k l I, ‖(ρ x - 1) k l I‖ ≤ w 1 I) (k l I y) : ‖IteratedDifference₂ L (fun q => ρ q k l I) y‖ ≤ w L.length I := by
  obtain ⟨P, u, v⟩ : ∃ P : Matrix n n (PS p σ), (∀ k l I, ‖P k l I‖ ≤ w L.length I) ∧ ∀ y, IteratedDifference₂ L (fun q => ρ q k l I) y = (P * ρ y) k l I := by
    induction L with
    | nil => exact ⟨ρ 1, a 1, fun y => by rw [← map_mul, one_mul]; rfl⟩
    | cons x L i =>
      obtain ⟨P, u, v⟩ := i fun z m => b z (by simp [m])
      exact ⟨P * (ρ x - 1), norm_coeff_matrix_mul_le₂ u (b x (by simp)) (h _ 1), fun y => by rw [mul_sub, mul_one, sub_mul, mul_assoc, ← map_mul]; exact congrArg₂ (· - ·) (v _) (v _)⟩
  exact v y ▸ norm_coeff_matrix_mul_le₂ u (a y) (h _ 0) k l I
theorem norm_coeff_sub_one_le_one {ρ : X.Q →* Matrix n n (PS p σ)} (f : IsIntegralResiduallyTrivial ρ) (q k l I) : ‖(ρ q - 1) k l I‖ ≤ 1 := by
  rw [← map_one ρ]
  show ‖ρ q k l I - ρ 1 k l I‖ ≤ 1
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((f k l I).2 q).1 ((norm_neg _).trans_le ((f k l I).2 1).1))
theorem hasGeometricDifferenceBound_coeff {ρ : X.Q →* Matrix n n (PS p σ)} (f : IsIntegralResiduallyTrivial ρ) (r : ℝ) (r1 : r < 1) (r0 : 0 < r) : ∃ δ < 1, ∀ k l (I : σ →₀ ℕ), HasGeometricDifferenceBound (r⁻¹ ^ I.degree) δ fun q => ρ q k l I := by
  choose s t u using fun x : n × n => show ∃ s < 1, ∀ q, ‖(ρ q - 1) x.1 x.2 0‖ ≤ s from
    let ⟨q, _, h⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty (((f x.1 x.2 0).1.sub (continuous_const (y := (1 : Matrix n n (PS p σ)) x.1 x.2 0))).norm.continuousOn)
    ⟨_, ((f x.1 x.2 0).2 q).2, fun y => h (Set.mem_univ y)⟩
  obtain ⟨δ, d1, d2, d3⟩ : ∃ δ < 1, r ≤ δ ∧ ∀ x, s x ≤ δ := by
    obtain ⟨x, h⟩ := Finite.exists_max fun x : Option (n × n) => x.elim r s
    exact ⟨_, by cases x; exacts [r1, t _], h none, fun y => h (some y)⟩
  have i1 : 1 ≤ r⁻¹ := (one_le_inv₀ r0).2 r1.le
  refine ⟨δ, d1, fun k l I => ⟨(f k l I).1, fun L y => norm_iteratedDifference_coeff_le ρ (fun i I => r⁻¹ ^ I.degree * δ ^ i) (fun i j I J => by rw [map_add]; ring_nf; rfl)
    (fun y k l I => ((f k l I).2 y).1.trans (by simpa only [pow_zero, mul_one] using one_le_pow₀ i1)) L (fun x _ k l I => ?_) k l I y⟩⟩
  obtain rfl | h := eq_or_ne I 0
  · simpa using (u (k, l) x).trans (d3 _)
  refine (norm_coeff_sub_one_le_one f x k l I).trans ?_
  rw [← inv_mul_cancel₀ r0.ne', pow_one]
  exact mul_le_mul (le_self_pow₀ i1 (mt (Finsupp.degree_eq_zero_iff _).1 h)) d2 r0.le (by positivity)
theorem degreeBelow_coeff_of_hasFiniteImageAtOrigin {ρ : X.Q →* Matrix n n (PS p σ)} (f : IsIntegralResiduallyTrivial ρ) (g : HasFiniteImageAtOrigin ρ) :
    ∃ O : OpenNormalSubgroup X.Q, ∀ k l (I : σ →₀ ℕ), IsKilledByAugmentationPower O.toSubgroup (I.degree + 1) fun q => ρ q k l I := by
  obtain ⟨O, h⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_iInter_of_finite fun x : n × n => (g x.1 x.2).isOpen_fiber (ρ 1 x.1 x.2 0))
    (Set.mem_iInter.2 fun _ => rfl)
  refine ⟨O, fun k l I => ⟨(f k l I).1, fun L a b => funext fun y => norm_le_zero_iff.1 ?_⟩⟩
  refine (norm_iteratedDifference_coeff_le ρ (fun i I => if I.degree < i then 0 else 1) (fun i j I J => ?_) (fun y k l I => by simpa using ((f k l I).2 y).1) L (fun x m k l I => ?_) k l I y).trans (by simp [a])
  · rw [map_add]; split_ifs <;> first | omega | simp
  split_ifs with e
  · obtain rfl : I = 0 := (Finsupp.degree_eq_zero_iff _).1 (by omega)
    rw [← map_one ρ]
    exact norm_le_zero_iff.2 (sub_eq_zero.2 (Set.mem_iInter.1 (h (b x m)) (k, l)))
  exact norm_coeff_sub_one_le_one f x k l I
theorem isContinuousDerivation_eval_geometricWord (an : LogarithmConvergenceBounds) {ρ : X.Q →* Matrix n n (PS p σ)} (f : IsIntegralResiduallyTrivial ρ) (w : GeometricWordSpace X) : De ρ (cw (ev w) ρ) := by
  classical
  obtain ⟨δ, a, b⟩ := hasGeometricDifferenceBound_coeff f 2⁻¹ (by norm_num) (by norm_num)
  have m : ∀ k l I, (fun q => ρ q k l I) ∈ evS X := fun k l I => ⟨_, δ, a, b k l I⟩
  refine ⟨fun k l I => let ⟨_, _, _, h⟩ := (ev_ev an w).mem (m k l I); h.1, fun x y => Matrix.ext fun k l => funext fun I => ?_⟩
  refine ((ev_ev an w).co (κ := n × Finset.HasAntidiagonal.antidiagonal I) (u := fun j q => ρ q k j.1 j.2.1.1) (v := fun j q => ρ q j.1 l j.2.1.2)
    (fun _ => ⟨m _ _ _, m _ _ _⟩) (m k l I) (fun x y => ?_) x y).trans (.trans ?_ (congrArg₂ (· + ·) (coeff_matrix_mul_eq_sum_antidiagonal _ _ k l I) (coeff_matrix_mul_eq_sum_antidiagonal _ _ k l I)).symm)
  · rw [map_mul, coeff_matrix_mul_eq_sum_antidiagonal, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => (Finset.sum_coe_sort _ _).symm
  · simp only [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_coe_sort _ fun z : (σ →₀ ℕ) × (σ →₀ ℕ) => cw (ev w) ρ x k j z.1 * ρ y j l z.2 + ρ x k j z.1 * cw (ev w) ρ y j l z.2
theorem coeff_mul_eq_sum_Iic [DecidableEq σ] {I J : σ →₀ ℕ} (h : J ≤ I) (x z : PS p σ) : coeff J (x * z) = ∑ K : Finset.Iic I, coeff J (x * monomial K.1 1) * coeff K.1 z := by
  rw [Finset.sum_coe_sort _ fun K => coeff J (x * monomial K 1) * coeff K z, coeff_mul]
  simp only [coeff_mul_monomial, ite_mul, zero_mul, mul_one, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun y _ => y.2) (fun K _ => (J - K, K)) (fun y m => ?_) (fun K m => ?_) (fun y m => ?_) (fun _ _ => rfl) fun y m => ?_
  · have : y.2 ≤ J := Finset.HasAntidiagonal.mem_antidiagonal.1 m ▸ le_add_self
    simp [this, this.trans h]
  · exact Finset.HasAntidiagonal.mem_antidiagonal.2 (tsub_add_cancel_of_le (Finset.mem_filter.1 m).2)
  all_goals simp [← Finset.HasAntidiagonal.mem_antidiagonal.1 m]
def rpT [DecidableEq σ] (I : σ →₀ ℕ) : PS p σ →+* Matrix (Finset.Iic I) (Finset.Iic I) ℂ_[p] where
  toFun x := of fun J K => coeff J.1 (x * monomial K.1 1)
  map_one' := Matrix.ext fun J K => by rw [of_apply, one_mul, coeff_monomial, one_apply]; exact if_congr Subtype.ext_iff.symm rfl rfl
  map_mul' x y := Matrix.ext fun J K => by rw [of_apply, mul_assoc, coeff_mul_eq_sum_Iic (Finset.mem_Iic.1 J.2)]; rfl
  map_zero' := Matrix.ext fun J K => by simp
  map_add' x y := Matrix.ext fun J K => by simp [add_mul]
theorem prime_ne_zero_and_norm_lt_one : (p : ℂ_[p]) ≠ 0 ∧ ‖(p : ℂ_[p])‖ < 1 :=
  ⟨Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero, by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one⟩
theorem exists_matrix_ringHom_detecting_coeff (I : σ →₀ ℕ) : ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (φ : PS p σ →+* Matrix T T ℂ_[p]),
    (∀ a b, ∃ K c, (∀ x, φ x a b = c * x K) ∧ ‖c‖ ≤ 1 ∧ (K ≠ 0 → ‖c‖ < 1)) ∧ ∃ a b c, c ≠ 0 ∧ ∀ x, φ x a b = c * x I := by
  classical
  have e : ∀ (x : PS p σ) a b, (rpT I).comp (rescale fun _ => (p : ℂ_[p])) x a b = (if b.1 ≤ a.1 then (p : ℂ_[p]) ^ (a.1 - b.1).degree else 0) * x (a.1 - b.1) := fun x a b => by
    show coeff a.1 (rescale _ x * monomial b.1 1) = _
    rw [coeff_mul_monomial, coeff_rescale, Finsupp.prod, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply]
    split_ifs
    exacts [mul_one _, (zero_mul _).symm]
  refine ⟨_, _, _, _, fun a b => ⟨_, _, fun x => e x a b, ?_, fun h => ?_⟩, ⟨I, by simp⟩, ⟨0, by simp⟩, (p : ℂ_[p]) ^ I.degree, pow_ne_zero _ prime_ne_zero_and_norm_lt_one.1, fun x => by simp [e]⟩ <;>
    split_ifs <;> simp only [norm_pow, norm_zero, zero_le_one, zero_lt_one]
  exacts [pow_le_one₀ (norm_nonneg _) prime_ne_zero_and_norm_lt_one.2.le, pow_lt_one₀ (norm_nonneg _) prime_ne_zero_and_norm_lt_one.2 (mt (Finsupp.degree_eq_zero_iff _).1 h)]
def dualNumberBlockHom {R T C : Type} [CommRing R] [CommRing C] [Fintype T] [DecidableEq T] (φ : R →+* Matrix T T C) (u : C) : DualNumber R →+* Matrix (T ⊕ T) (T ⊕ T) C where
  toFun x := fromBlocks (φ x.fst) (u • φ x.snd) 0 (φ x.fst)
  map_one' := by simp
  map_mul' x y := by rw [fromBlocks_multiply, DualNumber.snd_mul]; simp
  map_zero' := by simp
  map_add' x y := by simp [fromBlocks_add]
theorem exists_block_representation_of_dualNumber {Y : Type} (r D : Y → Matrix n n (PS p σ)) (h : ∀ y k l I, ‖(r y - 1) k l I‖ ≤ 1 ∧ ‖(r y - 1) k l 0‖ < 1) (g : ∀ k l I, ∃ C, ∀ y, ‖D y k l I‖ ≤ C) (I : σ →₀ ℕ) :
    ∃ (m : Type) (_ : Fintype m) (_ : DecidableEq m) (Θ : Matrix n n (DualNumber (PS p σ)) →+* Matrix m m (PS p Empty)),
      (∀ y a b J, ‖Θ (du r D y) a b J‖ ≤ 1 ∧ ‖(Θ (du r D y) - 1) a b 0‖ < 1) ∧ (∀ a b J, ∃ k l K c d, ∀ x, Θ x a b J = c * (x k l).fst K + d * (x k l).snd K) ∧
      ∀ k l, ∃ a b c, ∀ x, (x k l).snd I = c * Θ x a b 0 := by
  obtain ⟨T, _, _, φ, s, a, b, c, c0, t⟩ := exists_matrix_ringHom_detecting_coeff (p := p) I
  choose K e s1 s2 s3 using s
  choose B g using g
  obtain ⟨N, v⟩ := (Filter.eventually_all.2 fun z : n × n × T × T => ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (prime_ne_zero_and_norm_lt_one (p := p)).2).mul_const
    (B z.1 z.2.1 (K z.2.2.1 z.2.2.2))).eventually_lt_const (u := 1) (by simp)).exists
  let Θ := (C : ℂ_[p] →+* PS p Empty).mapMatrix.comp ((compRingEquiv n (T ⊕ T) ℂ_[p]).toRingHom.comp (dualNumberBlockHom φ ((p : ℂ_[p]) ^ N)).mapMatrix)
  have E : ∀ x a b, Θ x a b 0 = dualNumberBlockHom φ ((p : ℂ_[p]) ^ N) (x a.1 b.1) a.2 b.2 := fun x a b => constantCoeff_C (σ := Empty) (dualNumberBlockHom φ ((p : ℂ_[p]) ^ N) (x a.1 b.1) a.2 b.2)
  have L : ∀ y a b, ‖(Θ (du r D y) - 1) a b 0‖ < 1 := fun y ⟨k, a⟩ ⟨l, b⟩ => by
    have F : ∀ a b, ‖φ ((r y - 1) k l) a b‖ < 1 := fun a b => by
      rw [s1, norm_mul]
      by_cases o : K a b = 0
      · exact mul_lt_one_of_nonneg_of_lt_one_right (s2 a b) (norm_nonneg _) (o ▸ (h y k l 0).2)
      · exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (s3 a b o) (h y k l _).1
    rw [← map_one Θ, ← map_sub, E, show (du r D y - 1) k l = ⟨(r y - 1) k l, D y k l⟩ by
      simp only [Matrix.sub_apply, one_apply]; split_ifs <;> ext1 <;> simp <;> rfl]
    rcases a with a | a <;> rcases b with b | b
    · exact F a b
    · show ‖(p : ℂ_[p]) ^ N * φ (D y k l) a b‖ < 1
      rw [s1, norm_mul, norm_mul, norm_pow]
      exact (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) (s2 a b)).trans (g _ _ _ y)) (by positivity)).trans_lt (v (k, l, a, b))
    · exact norm_zero.trans_lt zero_lt_one
    · exact F a b
  refine ⟨_, _, _, Θ, fun y a b J => ⟨?_, L y a b⟩, fun ⟨k, a⟩ ⟨l, b⟩ J => ?_, fun k l => ⟨(k, .inl a), (l, .inr b), ((p : ℂ_[p]) ^ N * c)⁻¹, fun x => ?_⟩⟩
  · obtain rfl : J = 0 := Subsingleton.elim _ _
    rw [← sub_add_cancel (Θ _) 1]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (L y a b).le ?_)
    show ‖constantCoeff ((1 : Matrix _ _ (PS p Empty)) a b)‖ ≤ 1
    rw [one_apply]; split_ifs <;> simp
  · obtain rfl : J = 0 := Subsingleton.elim _ _
    simp only [E]
    rcases a with a | a <;> rcases b with b | b
    exacts [⟨k, l, K a b, e a b, 0, fun x => (s1 a b _).trans (by simp)⟩, ⟨k, l, K a b, 0, p ^ N * e a b, fun x => (congrArg (_ * ·) (s1 a b _)).trans (by ring)⟩,
      ⟨k, l, 0, 0, 0, fun x => show 0 = _ by simp⟩, ⟨k, l, K a b, e a b, 0, fun x => (s1 a b _).trans (by simp)⟩]
  · rw [E, eq_inv_mul_iff_mul_eq₀ (mul_ne_zero (pow_ne_zero _ prime_ne_zero_and_norm_lt_one.1) c0), mul_assoc, ← t]
    rfl
def rpU {A : Type} [CommRing A] (r D : Matrix n n A) : Matrix n n (DualNumber A) := of fun k l => ⟨r k l, D k l⟩
omit [Fintype n] [DecidableEq n] in
theorem fst_rpU {A : Type} [CommRing A] (r D : Matrix n n A) (k l) : (rpU r D k l).fst = r k l := rfl
omit [Fintype n] [DecidableEq n] in
theorem snd_rpU {A : Type} [CommRing A] (r D : Matrix n n A) (k l) : (rpU r D k l).snd = D k l := rfl
omit [DecidableEq n] in
theorem rpU_mul_rpU {A : Type} [CommRing A] (r D s E : Matrix n n A) : rpU r D * rpU s E = rpU (r * s) (D * s + r * E) := Matrix.ext fun k l => by
  ext1 <;> simp [fst_rpU, snd_rpU, mul_apply, TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum, Finset.sum_add_distrib, add_comm]
omit [Fintype n] in
theorem rpU_one_zero {A : Type} [CommRing A] : rpU (1 : Matrix n n A) 0 = 1 := Matrix.ext fun k l => by
  ext1 <;> simp only [fst_rpU, snd_rpU, one_apply] <;> split_ifs <;> rfl
def rpH {ρ : X.Q →* Matrix n n (PS p σ)} {D} (d : De ρ D) : X.Q →* Matrix n n (DualNumber (PS p σ)) where
  toFun q := rpU (ρ q) (D q)
  map_one' := by rw [map_one, show D 1 = 0 by simpa using d.2 1 1, rpU_one_zero]
  map_mul' x y := by rw [rpU_mul_rpU, map_mul, d.2]
theorem hasGeometricDifferenceBound_of_isContinuousDerivation {ρ : X.Q →* Matrix n n (PS p σ)} (f : IsIntegralResiduallyTrivial ρ) (D) (d : De ρ D) (k l I) : ∃ M, ∃ δ < 1, HasGeometricDifferenceBound M δ fun q => D q k l I := by
  obtain ⟨m, _, _, Θ, a, b, c⟩ := exists_block_representation_of_dualNumber ρ D (fun y k l I => ⟨norm_coeff_sub_one_le_one f y k l I, ((f k l I).2 y).2⟩)
    (fun k l I => by simpa using isCompact_univ.exists_bound_of_continuousOn (d.1 k l I).continuousOn) I
  obtain ⟨δ, u, v⟩ := hasGeometricDifferenceBound_coeff (ρ := Θ.toMonoidHom.comp (rpH d)) (fun i j J => ⟨let ⟨k, l, K, c, e, h⟩ := b i j J
    (((f k l K).1.const_mul c).add ((d.1 k l K).const_mul e)).congr fun q => (h (rpH d q)).symm, fun q => a q i j J⟩) 2⁻¹ (by norm_num) (by norm_num)
  obtain ⟨i, j, e, h⟩ := c k l
  exact ⟨_, δ, u, (funext fun q => (h (rpH d q)).symm : e • (fun q => Θ (rpH d q) i j 0) = fun q => D q k l I) ▸ hasGeometricDifferenceBound_smul e (v i j 0)⟩
theorem families_from_generators_of_bounds (an : LogarithmConvergenceBounds) (r1 : R1) : FamiliesDerivationsFromGenerators :=
  ⟨fun p _ X => r1 p X.Q X.g X.a X.b X.pro X.sf, fun p _ X σ n _ _ _ _ ρ f => ⟨hasGeometricDifferenceBound_coeff f, isContinuousDerivation_eval_geometricWord an f, hasGeometricDifferenceBound_of_isContinuousDerivation f, degreeBelow_coeff_of_hasFiniteImageAtOrigin f, derivation_with_given_values p X σ n ρ f⟩⟩
end ProPGrothendieck.SurfaceGroupOuterActions.A
