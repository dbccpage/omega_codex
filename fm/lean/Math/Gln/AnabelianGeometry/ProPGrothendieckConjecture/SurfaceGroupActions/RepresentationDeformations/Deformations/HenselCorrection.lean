import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CupProduct.StableLevelsDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.GoodThickening

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B
open Matrix
variable {A B n : Type} [CommRing A] [CommRing B] [Fintype n] [DecidableEq n] {g : ℕ} {α β α' β' : Fin g → GL n A}
  {K M : Ideal A} {J : A} {o : n} {ξ : n × n → Fin g ⊕ Fin g → Matrix n n A}
abbrev hrM (f : A →+* B) (α : Fin g → GL n A) : Fin g → GL n B := GeneralLinearGroup.map f ∘ α
theorem vl_hrM_eq_map (f : A →+* B) (i) : vl (hrM f α) (hrM f β) i = (vl α β i).map f := by cases i <;> rfl
theorem vl_injective_pair (h : vl α β = vl α' β') : α = α' ∧ β = β' :=
  ⟨funext fun i => Units.ext (congrFun h (.inl i)), funext fun i => Units.ext (congrFun h (.inr i))⟩
theorem rel_hrM_eq_map (f : A →+* B) : (rel (hrM f α) (hrM f β)).1 = (rel α β).1.map f := by rw [← ProSigmaSurfaceGroups.map_surfaceRel]; rfl
theorem quotient_eq_of_vl_sub_mem (h : ∀ i k l, (vl α' β' i - vl α β i) k l ∈ K) :
    hrM (Ideal.Quotient.mk K) α' = hrM (Ideal.Quotient.mk K) α ∧ hrM (Ideal.Quotient.mk K) β' = hrM (Ideal.Quotient.mk K) β :=
  vl_injective_pair (funext fun i => by rw [vl_hrM_eq_map, vl_hrM_eq_map]; ext k l; exact Ideal.Quotient.eq.2 (h i k l))
theorem rel_sub_mem_of_vl_sub_mem (h : ∀ i k l, (vl α' β' i - vl α β i) k l ∈ K) (k l) : ((rel α' β').1 - (rel α β).1) k l ∈ K := by
  have := rel_hrM_eq_map (α := α') (β := β') (Ideal.Quotient.mk K)
  rw [(quotient_eq_of_vl_sub_mem h).1, (quotient_eq_of_vl_sub_mem h).2, rel_hrM_eq_map] at this
  exact Ideal.Quotient.eq.1 (congrFun₂ this k l).symm
theorem relationDerivative_sub_mem_of_vl_sub_mem (lk : LinearisedRelationProperties) (h : ∀ i k l, (vl α' β' i - vl α β i) k l ∈ K) (ζ k l) : (RelationDerivative α' β' ζ - RelationDerivative α β ζ) k l ∈ K := by
  have := (lk A n g α' β').2.2.1 _ (Ideal.Quotient.mk K) _ _ (vl_hrM_eq_map _) ζ
  rw [(quotient_eq_of_vl_sub_mem h).1, (quotient_eq_of_vl_sub_mem h).2, (lk A n g α β).2.2.1 _ (Ideal.Quotient.mk K) _ _ (vl_hrM_eq_map _) ζ] at this
  exact Ideal.Quotient.eq.1 (congrFun₂ this k l).symm
theorem hd_of_vl_sub_mem (lk : LinearisedRelationProperties) (d : IsGeneratorCorrectionData α β K J o ξ) (h : ∀ i k l, (vl α' β' i - vl α β i) k l ∈ Ideal.span {J} * K) : IsGeneratorCorrectionData α' β' K J o ξ :=
  ⟨d.1, fun x hx => by
    obtain ⟨S, e, s⟩ := d.2 x hx
    choose T t u using fun k l => Ideal.mem_span_singleton_mul.1 (relationDerivative_sub_mem_of_vl_sub_mem lk h (ξ x) k l)
    refine ⟨S + of T, ?_, fun y hy => ?_⟩
    · ext k l
      have := u k l
      simp only [e, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, of_apply, smul_eq_mul] at this ⊢
      linear_combination -this
    · rw [add_sub_right_comm]
      exact add_mem (s y hy) (t _ _)⟩
theorem hd_map_of_mem_nonZeroDivisors (lk : LinearisedRelationProperties) (f : A →+* B) {L : Ideal B} (d : IsGeneratorCorrectionData α β K J o ξ) (j : f J ∈ nonZeroDivisors B) (h : ∀ x ∈ K, f x ∈ L) :
    IsGeneratorCorrectionData (hrM f α) (hrM f β) L (f J) o fun x i => (ξ x i).map f :=
  ⟨j, fun x hx => by
    obtain ⟨S, e, s⟩ := d.2 x hx
    refine ⟨S.map f, ?_, fun y hy => ?_⟩
    · rw [(lk A n g α β).2.2.1 _ f _ _ (vl_hrM_eq_map _), e]
      ext; simp
    · convert h _ (s y hy) using 1
      simp [single, apply_ite f]⟩
theorem exists_vl_eq_add_of_le_jacobson (j : K ≤ Ideal.jacobson ⊥) (D : Fin g ⊕ Fin g → Matrix n n A) (h : ∀ i k l, D i k l ∈ K) : ∃ α' β', vl α' β' = vl α β + D := by
  have := isLocalHom_of_le_jacobson_bot K j
  have u : ∀ i, IsUnit (vl α β i + D i) := fun i => by
    rw [isUnit_iff_isUnit_det, ← isUnit_map_iff (Ideal.Quotient.mk K), RingHom.map_det,
      show (Ideal.Quotient.mk K).mapMatrix (vl α β i + D i) = (Ideal.Quotient.mk K).mapMatrix (vl α β i) from
        Matrix.ext fun k l => Ideal.Quotient.eq.2 (by simpa using h i k l), ← RingHom.map_det]
    exact ((isUnit_iff_isUnit_det _).1 (Units.isUnit _)).map _
  exact ⟨fun i => (u (.inl i)).unit, fun i => (u (.inr i)).unit, funext fun i => by cases i <;> rfl⟩
theorem det_rel_eq_one : (rel α β).1.det = 1 := by
  have := ProSigmaSurfaceGroups.map_surfaceRel GeneralLinearGroup.det α β
  rw [show rel (GeneralLinearGroup.det ∘ α) (GeneralLinearGroup.det ∘ β) = 1 by simp [rel]] at this
  exact congrArg Units.val this
theorem rel_sub_one_mem_of_forall_ne (h : ∀ y ≠ (o, o), ((rel α β).1 - 1) y.1 y.2 ∈ K) (k l) : ((rel α β).1 - 1) k l ∈ K := by
  by_cases e : (k, l) = (o, o)
  swap
  · exact h _ e
  cases e
  have := congrArg (Ideal.Quotient.mk K) (det_rel_eq_one (α := α) (β := β))
  rw [RingHom.map_det, show (Ideal.Quotient.mk K).mapMatrix (rel α β).1 = diagonal (Function.update 1 o (Ideal.Quotient.mk K ((rel α β).1 o o))) from
    Matrix.ext fun k l => ?_, det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)] at this
  · simp only [Pi.one_apply, Finset.prod_const_one, mul_one] at this
    simpa using Ideal.Quotient.eq.1 this
  by_cases e : (k, l) = (o, o)
  · cases e; simp
  refine (Ideal.Quotient.eq.2 (h _ e)).trans ?_
  by_cases f : k = l
  · subst f
    have : k ≠ o := fun f => e (by rw [f])
    simp [this]
  · simp [f]
omit [DecidableEq n] in
theorem hr_mem {W : n × n → A} (w : ∀ x, W x ∈ M) (i k l) : (J • ∑ x, W x • ξ x) i k l ∈ Ideal.span {J} * M := by
  simp only [Pi.smul_apply, Matrix.smul_apply, Finset.sum_apply, Matrix.sum_apply, smul_eq_mul]
  exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (sum_mem fun x _ => Ideal.mul_mem_right _ _ (w x))
omit [DecidableEq n] in
theorem smul_sum_smul_entry_mem {W : n × n → A} (w : ∀ x, W x ∈ M) (i k l) : (J • ∑ x, W x • ξ x) i k l ∈ M := by
  obtain ⟨z, a, b⟩ := Ideal.mem_span_singleton_mul.1 (hr_mem (J := J) (ξ := ξ) w i k l)
  exact b ▸ Ideal.mul_mem_left _ _ a
theorem exists_relationDerivative_eq_sq_smul (lk : LinearisedRelationProperties) (d : IsGeneratorCorrectionData α β K J o ξ) {W : n × n → A} (w : ∀ x, W x ∈ M) (w0 : W (o, o) = 0) :
    ∃ T : Matrix n n A, RelationDerivative α β (J • ∑ x, W x • ξ x) = J ^ 2 • T ∧ (∀ k l, T k l ∈ M) ∧ ∀ y ≠ (o, o), T y.1 y.2 - W y ∈ K * M := by
  choose! S e s using d.2
  refine ⟨∑ x, W x • S x, ?_, fun k l => ?_, fun y hy => ?_⟩
  · show IsLinearMap.mk' _ (lk A n g α β).1 _ = _
    rw [map_smul, map_sum, sq, mul_smul, Finset.smul_sum (r := J) (f := fun x => W x • S x)]
    refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
    by_cases h : x = (o, o)
    · rw [map_smul]; simp [h, w0]
    · rw [map_smul, IsLinearMap.mk'_apply, e x h, smul_comm]
  · rw [Matrix.sum_apply]
    exact sum_mem fun x _ => Ideal.mul_mem_right _ _ (w x)
  · have : (∑ x, W x • S x) y.1 y.2 - W y = ∑ x, (S x - single x.1 x.2 (1 : A)) y.1 y.2 * W x := by
      simp [Matrix.sum_apply, mul_sub, single, ← Prod.ext_iff, mul_comm]
    rw [this]
    refine sum_mem fun x _ => ?_
    by_cases h : x = (o, o)
    · simp [h, w0]
    · exact Ideal.mul_mem_mul (s x h y hy) (w x)
theorem taylor_relation_correction_sub_mem_ideal (lk : LinearisedRelationProperties) (d : IsGeneratorCorrectionData α β K J o ξ) {W : n × n → A} (w : ∀ x, W x ∈ M) (w0 : W (o, o) = 0) (m : M ≤ K)
    (r : ∀ k l, ((rel α β).1 - 1) k l ∈ K) (v : vl α' β' = vl α β + J • ∑ x, W x • ξ x) :
    ∀ y ≠ (o, o), ((rel α' β').1 - (rel α β).1) y.1 y.2 - J ^ 2 * W y ∈ Ideal.span {J ^ 2} * (K * M) := fun y hy => by
  obtain ⟨T, e, t, u⟩ := exists_relationDerivative_eq_sq_smul lk d w w0
  have := (lk A n g α β).2.2.2.1 (Ideal.span {J} * M) α' β' (fun i k l => by rw [v, Pi.add_apply, add_sub_cancel_left]; exact hr_mem w i k l) y.1 y.2
  rw [v, add_sub_cancel_left, e, mul_pow, Ideal.span_singleton_pow, sq M] at this
  have z : (T * ((rel α β).1 - 1)) y.1 y.2 ∈ K * M := by
    rw [mul_apply]
    exact sum_mem fun x _ => Ideal.mul_mem_mul_rev (r _ _) (t _ _)
  convert add_mem (Ideal.mul_mono_right (Ideal.mul_mono_left m) this) (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (add_mem z (u y hy))) using 1
  simp only [add_mul, one_mul, smul_mul_assoc, mul_sub, mul_one, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring
theorem correction_eq_zero_of_relation_eq_one (lk : LinearisedRelationProperties) {W : n × n → A} (d : IsGeneratorCorrectionData α β K J o ξ) (j : K ≤ Ideal.jacobson ⊥) (r : rel α β = 1) (r' : rel α' β' = 1) (w0 : W (o, o) = 0) (w : ∀ x, W x ∈ K)
    (v : vl α' β' = vl α β + J • ∑ x, W x • ξ x) : W = 0 := by
  have w' : ∀ x, W x ∈ Ideal.span (Set.range W) := fun x => Ideal.subset_span ⟨x, rfl⟩
  have := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot K (Ideal.span (Set.range W)) (Submodule.fg_span (Set.finite_range _)) (Ideal.span_le.2 ?_) j
  · exact funext fun x => by simpa [this] using w' x
  rintro _ ⟨y, rfl⟩
  by_cases h : y = (o, o)
  · simp [h, w0]
  obtain ⟨z, a, b⟩ := Ideal.mem_span_singleton_mul.1 (taylor_relation_correction_sub_mem_ideal lk d w' w0 (Ideal.span_le.2 (Set.range_subset_iff.2 w)) (by simp [r]) v y h)
  rw [r, r', sub_self, Matrix.zero_apply, zero_sub, ← mul_neg, mul_cancel_left_mem_nonZeroDivisors (pow_mem d.1 2)] at b
  exact neg_mem_iff.1 (b ▸ a)
theorem exists_correction_relation_sub_one_mem (lk : LinearisedRelationProperties) (d : IsGeneratorCorrectionData α β K J o ξ) (j : K ≤ Ideal.jacobson ⊥) (m : M ≤ K) (r : ∀ k l, ((rel α β).1 - 1) k l ∈ Ideal.span {J ^ 2} * M) :
    ∃ (W : n × n → A) (α' β' : _), W (o, o) = 0 ∧ (∀ x, W x ∈ M) ∧ vl α' β' = vl α β + J • ∑ x, W x • ξ x ∧ ∀ k l, ((rel α' β').1 - 1) k l ∈ Ideal.span {J ^ 2} * (K * M) := by
  choose c t u using fun k l => Ideal.mem_span_singleton_mul.1 (r k l)
  have w : ∀ x : n × n, (if x = (o, o) then 0 else -c x.1 x.2) ∈ M := fun x => by split_ifs; exacts [zero_mem _, neg_mem (t _ _)]
  obtain ⟨α', β', v⟩ := exists_vl_eq_add_of_le_jacobson (α := α) (β := β) j _ (smul_sum_smul_entry_mem (J := J) (ξ := ξ) fun x => m (w x))
  refine ⟨_, α', β', if_pos rfl, w, v, rel_sub_one_mem_of_forall_ne (o := o) fun y hy => ?_⟩
  convert taylor_relation_correction_sub_mem_ideal lk d w (if_pos rfl) m (fun k l => u k l ▸ Ideal.mul_mem_left _ _ (m (t k l))) v y hy using 1
  rw [if_neg hy, mul_neg, u]
  simp
theorem exists_correction_relation_eq_one (lk : LinearisedRelationProperties) [c : IsAdicComplete K A] (d : IsGeneratorCorrectionData α β K J o ξ) (r : ∀ k l, ((rel α β).1 - 1) k l ∈ Ideal.span {J ^ 2} * K) :
    ∃ (W : n × n → A) (α' β' : _), W (o, o) = 0 ∧ (∀ x, W x ∈ K) ∧ rel α' β' = 1 ∧ vl α' β' = vl α β + J • ∑ x, W x • ξ x := by
  have j := IsAdicComplete.le_jacobson_bot K
  let P (m : ℕ) (W : n × n → A) : Prop := W (o, o) = 0 ∧ (∀ x, W x ∈ K) ∧ ∃ α' β', vl α' β' = vl α β + J • ∑ x, W x • ξ x ∧
    ∀ k l, ((rel α' β').1 - 1) k l ∈ Ideal.span {J ^ 2} * K ^ (m + 1)
  have st : ∀ m (W : {W // P m W}), ∃ V : {W // P (m + 1) W}, ∀ x, W.1 x - V.1 x ∈ K ^ m := by
    rintro m ⟨W, w0, w, a, b, v, s⟩
    have le : K ^ (m + 1) ≤ K := Ideal.pow_le_self m.succ_ne_zero
    obtain ⟨U, a', b', u0, u, v', s'⟩ := exists_correction_relation_sub_one_mem lk (hd_of_vl_sub_mem lk d fun i k l => by rw [v, Pi.add_apply, add_sub_cancel_left]; exact hr_mem w i k l) j le s
    refine ⟨⟨W + U, by simp [w0, u0], fun x => add_mem (w x) (le (u x)), a', b', ?_, by rwa [pow_succ' K]⟩, fun x => ?_⟩
    · simp [v', v, add_smul, Finset.sum_add_distrib, add_assoc]
    · simpa using Ideal.pow_le_pow_right m.le_succ (u x)
  choose F f using st
  let s : ∀ m, {W // P m W} := Nat.rec ⟨0, rfl, fun _ => zero_mem _, α, β, by simp, by simpa using r⟩ F
  have f' : ∀ m x, (s m).1 x - (s (m + 1)).1 x ∈ K ^ m := fun m => f m (s m)
  clear_value s
  have : ∀ x, ∃ L, ∀ m, (s m).1 x - L ∈ K ^ m := fun x => by
    have := c.toIsPrecomplete.prec ((AdicCompletion.isAdicCauchy_iff K A fun m => (s m).1 x).2 fun m => by simpa [SModEq.sub_mem] using f' m x)
    simpa [SModEq.sub_mem] using this
  choose L l using this
  have z : ∀ x : A, (∀ m, x ∈ K ^ m) → x = 0 := fun x h => c.toIsHausdorff.haus x fun m => by simpa [SModEq.zero] using h m
  have w : ∀ x, L x ∈ K := fun x => by
    have := sub_mem ((s 1).2.2.1 x) (Ideal.pow_le_self one_ne_zero (l x 1))
    rwa [sub_sub_cancel] at this
  obtain ⟨a, b, v⟩ := exists_vl_eq_add_of_le_jacobson (α := α) (β := β) j _ (smul_sum_smul_entry_mem (J := J) (ξ := ξ) w)
  refine ⟨L, a, b, z _ fun m => by simpa [(s m).2.1] using l (o, o) m, w, Units.ext (sub_eq_zero.1 (Matrix.ext fun k k' => z _ fun m => ?_)), v⟩
  obtain ⟨a', b', v', r'⟩ := (s m).2.2.2
  have := rel_sub_mem_of_vl_sub_mem (K := K ^ m) (α := a) (β := b) (α' := a') (β' := b') (fun i k k' => by
    convert smul_sum_smul_entry_mem (J := J) (ξ := ξ) (l · m) i k k' using 3
    simp [v, v', sub_smul, mul_sub]) k k'
  obtain ⟨y, y1, y2⟩ := Ideal.mem_span_singleton_mul.1 (r' k k')
  convert sub_mem (Ideal.mul_mem_left _ (J ^ 2) (Ideal.pow_le_pow_right m.le_succ y1)) this using 1
  simp [y2]
open MvPowerSeries in
theorem ker_constantCoeff_eq_span_range_X {O σ : Type} [CommRing O] [Finite σ] : RingHom.ker (constantCoeff : MvPowerSeries σ O →+* O) = .span (.range X) := by
  classical
  refine le_antisymm (fun f h => ?_) (Ideal.span_le.2 (Set.range_subset_iff.2 fun i => constantCoeff_X i))
  have := Fintype.ofFinite σ
  have : ∀ I : σ →₀ ℕ, ∃ s : Option σ, (I ≠ 0 → ∃ i, s = some i ∧ Finsupp.single i 1 ≤ I) := fun I => by
    by_cases e : I = 0
    · exact ⟨none, fun a => (a e).elim⟩
    obtain ⟨i, e⟩ := Finsupp.ne_iff.1 e
    exact ⟨i, fun _ => ⟨i, rfl, Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero e)⟩⟩
  choose s t using this
  let u (i : σ) : MvPowerSeries σ O := fun I => if s (I + .single i 1) = i then f (I + .single i 1) else 0
  rw [show f = ∑ i, X i * u i from MvPowerSeries.ext fun I => ?_]
  · exact sum_mem fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  rw [map_sum]
  by_cases e : I = 0
  · subst e
    simp only [coeff_zero_X_mul, Finset.sum_const_zero]
    exact h
  obtain ⟨i, a, b⟩ := t I e
  rw [Finset.sum_eq_single i (fun k _ c => ?_) (by simp), X, coeff_monomial_mul, if_pos b, one_mul, coeff_apply, coeff_apply]
  · simp only [u, tsub_add_cancel_of_le b, a, if_true]
  rw [X, coeff_monomial_mul]
  split_ifs with d
  · rw [coeff_apply]; simp [u, tsub_add_cancel_of_le d, a, c.symm]
  · rfl
theorem isAdicComplete_ker_constantCoeff₂ {O σ : Type} [CommRing O] [Finite σ] : IsAdicComplete (RingHom.ker (MvPowerSeries.constantCoeff : MvPowerSeries σ O →+* O)) (MvPowerSeries σ O) := by
  rw [ker_constantCoeff_eq_span_range_X]; infer_instance
theorem hr (lk : LinearisedRelationProperties) : RelationHenselLemma :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => correction_eq_zero_of_relation_eq_one lk, fun _ _ _ _ _ _ _ _ _ _ _ _ _ c d r z => have := @isAdicComplete_ker_constantCoeff₂; exists_correction_relation_eq_one lk d fun k l => by
    rw [r, add_sub_cancel_left]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (z k l)⟩
end ProPGrothendieck.SurfaceGroupOuterActions.B
