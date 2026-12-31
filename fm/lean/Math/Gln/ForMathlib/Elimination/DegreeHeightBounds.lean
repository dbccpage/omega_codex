import Gln.ForMathlib.Elimination.Root.ChangeOfBasis
import Gln.ForMathlib.Growth.Ackermann

namespace Size

section Unfolded

open MvPolynomial Set

variable {R τ : Type*} [CommRing R] {σ : GrowthScale} {s g : ℕ} {S : Set R}

theorem C_mem_smallPolyValues {a : R} (ha : a ∈ smallPolyValues g S) :
    (C a : MvPolynomial τ R) ∈ smallPolyValues g (C '' S ∪ range X) :=
  C_mem_smallPolysOver ha

theorem pderiv_mem_smallPolyValues {P : MvPolynomial τ R} {i : τ}
    (hP : P ∈ smallPolyValues (σ s) (C '' S ∪ range X)) :
    pderiv i P ∈ smallPolyValues (σ (s + 1)) (C '' S ∪ range X) :=
  pderiv_mem_smallPolysOver hP i

theorem mem_smallPolyValues_of_le_of_subset {T : Set R} {t : ℕ} {a : R}
    (ha : a ∈ smallPolyValues (σ s) S)
    (hst : s ≤ t) (hST : S ⊆ T) : a ∈ smallPolyValues (σ t) T :=
  smallPolyValues_mono (σ.mono hst) hST ha

theorem mem_smallRoots_of_le_of_subset {T : Set R} {t : ℕ} {a : R} (ha : a ∈ smallRoots (σ s) S)
    (hst : s ≤ t) (hST : S ⊆ T) : a ∈ smallRoots (σ t) T :=
  smallRoots_mono (σ.mono hst) hST ha

theorem PolySizeLE.mem_smallPolyValues_of_le {P : MvPolynomial τ ℤ} {t : ℕ}
    (hP : PolySizeLE (σ s) P) (hst : s ≤ t) :
    P ∈ smallPolyValues (σ t) (range X) :=
  mem_smallPolyValues_range_X.2 (hP.mono (σ.mono hst))

theorem subset_smallPolyValues_of_le {T : Set R} {t : ℕ} (hT : T ⊆ smallPolyValues (σ s) S)
    (hst : s ≤ t) :
    T ⊆ smallPolyValues (σ t) S :=
  fun _ ha => mem_smallPolyValues_of_le (hT ha) hst

theorem subset_smallRoots_of_le {T : Set R} {t : ℕ} (hT : T ⊆ smallRoots (σ s) S) (hst : s ≤ t) :
    T ⊆ smallRoots (σ t) S :=
  fun _ ha => mem_smallRoots_of_le (hT ha) hst

theorem _root_.GrowthScale.lt_size_succ_of_le_size {a : ℕ} (ha : a ≤ σ s) : a < σ (s + 1) :=
  ha.trans_lt (σ.strictMono s.lt_succ_self)

theorem _root_.GrowthScale.size_le_size_or_lt (σ : GrowthScale) (s t : ℕ) : σ s ≤ σ t ∨ t < s :=
  (le_or_gt s t).imp_left fun le => σ.mono le

theorem _root_.GrowthScale.dim_le_dim_or_lt (σ : GrowthScale) (s t : ℕ) :
    σ.dim s ≤ σ.dim t ∨ t < s :=
  (le_or_gt s t).imp_left fun le => σ.dim_mono le

theorem of_forall_level {P : ℕ → Prop} {x k : ℕ} (h : ∀ v, x = v → P (v + k)) : P (x + k) :=
  h x rfl

theorem _root_.GrowthScale.cast_pos (σ : GrowthScale) (s : ℕ) : (0 : ℝ) < σ s :=
  one_pos.trans_le (σ.one_le_cast s)

end Unfolded

section Norm

variable {E ι : Type*} {σ : GrowthScale} {s t : ℕ}

theorem norm_add_le_size [SeminormedAddGroup E] {a b : E} (ha : ‖a‖ ≤ σ s) (hb : ‖b‖ ≤ σ s) :
    ‖a + b‖ ≤ σ (s + 1) :=
  (norm_add_le a b).trans (GrowthScale.add_le_cast ha hb)

theorem norm_sub_le_size [SeminormedAddGroup E] {a b : E} (ha : ‖a‖ ≤ σ s) (hb : ‖b‖ ≤ σ s) :
    ‖a - b‖ ≤ σ (s + 1) :=
  (norm_sub_le a b).trans (GrowthScale.add_le_cast ha hb)

theorem norm_mul_le_size [NonUnitalSeminormedRing E] {a b : E} (ha : ‖a‖ ≤ σ s) (hb : ‖b‖ ≤ σ s) :
    ‖a * b‖ ≤ σ (s + 1) :=
  (norm_mul_le a b).trans (GrowthScale.mul_le_cast ha hb (norm_nonneg b))

theorem norm_pow_le_size [SeminormedRing E] [NormOneClass E] {a : E} {b : ℕ} (ha : ‖a‖ ≤ σ s)
    (hb : b ≤ σ.dim s) : ‖a ^ b‖ ≤ σ (s + 1) :=
  (norm_pow_le a b).trans (GrowthScale.pow_le_cast ha hb (norm_nonneg a))

theorem norm_sum_le_size [SeminormedAddCommGroup E] {I : Finset ι} {u : ι → E} (hI : I.card ≤ σ s)
    (hu : ∀ i ∈ I, ‖u i‖ ≤ σ s) : ‖∑ i ∈ I, u i‖ ≤ σ (s + 1) := by
  grw [norm_sum_le, I.sum_le_card_nsmul _ _ hu, nsmul_eq_mul]
  exact GrowthScale.mul_le_cast (GrowthScale.cast_le hI) le_rfl (by positivity)

theorem norm_apply_le_size [Fintype ι] [SeminormedAddGroup E] {u : ι → E} {i : ι} (hu : ‖u‖ ≤ σ s)
    (hst : s ≤ t) : ‖u i‖ ≤ σ t :=
  GrowthScale.le_cast_size_of_level_le ((norm_le_pi_norm u i).trans hu) hst

theorem norm_le_size_of_abs_le {x : ℝ} (hx : |x| ≤ σ s) (hst : s ≤ t) : ‖x‖ ≤ σ t :=
  GrowthScale.le_cast_size_of_level_le hx hst

theorem norm_le_size_of_abs_cast_le {a : ℤ} (ha : |(a : ℝ)| ≤ σ s) (hst : s ≤ t) : ‖a‖ ≤ σ t :=
  GrowthScale.le_cast_size_of_level_le ha hst

theorem natAbs_le_iff_norm_le {a : ℤ} {g : ℕ} : a.natAbs ≤ g ↔ ‖a‖ ≤ g := by
  simp [← Nat.cast_le (α := ℝ), Int.norm_eq_abs]

end Norm

syntax (name := tacticSmall) "small" : tactic

macro "small_entries" : tactic => `(tactic| simp only [Matrix.mul_apply, Matrix.mulVec,
  Matrix.vecMul, dotProduct, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
  Matrix.smul_apply, Matrix.sum_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.trace,
  Matrix.diag, Matrix.of_apply, Matrix.col_apply, Matrix.row_apply, Matrix.submatrix_apply,
  Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Finset.sum_apply, Function.comp_apply,
  smul_eq_mul, nsmul_eq_mul, zsmul_eq_mul])

macro "small_card" : tactic => `(tactic| with_reducible first
  | refine (Set.ncard_union_le _ _).trans ?_ | refine (Set.ncard_insert_le _ _).trans ?_
  | refine (Set.ncard_range_le_card _).trans ?_ | refine (Set.ncard_coe_finset _).trans_le ?_
  | refine (Set.ncard_singleton _).trans_le ?_ | refine (Set.ncard_empty _).trans_le ?_
  | refine (Set.ncard_image_le (by first | assumption | exact Set.toFinite _)).trans ?_
  | refine (Finset.card_union_le _ _).trans ?_ | refine (Finset.card_insert_le _ _).trans ?_
  | refine Finset.card_image_le.trans ?_ | refine (Finset.card_filter_le _ _).trans ?_
  | refine (Nat.sub_le _ _).trans ?_ | refine (Nat.div_le_self _ _).trans ?_)

namespace Levels

scoped grind_pattern GrowthScale.size_le_size_or_lt => σ.size s, σ.size t
scoped grind_pattern GrowthScale.dim_le_dim_or_lt => σ.dim s, σ.dim t

end Levels

macro "small_linear" : tactic => `(tactic| open scoped Size.Levels in
  grind only [usr GrowthScale.size_le_size_or_lt, usr GrowthScale.dim_le_dim_or_lt,
    !GrowthScale.dim_le_size])

macro "small_by " h:term : tactic => `(tactic|
  (with_reducible apply $h:term
   (apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption
   omega))

macro "small_norm" : tactic => `(tactic| solve | repeat' first
  | small_by GrowthScale.le_cast_size_of_level_le
  | small_by norm_le_size_of_abs_le
  | small_by norm_le_size_of_abs_cast_le
  | small_by norm_apply_le_size
  | (with_reducible apply natAbs_le_iff_norm_le.1
     first | small_by GrowthScale.le_size_of_level_le | small_by GrowthScale.le_size_of_le_dim)
  | with_reducible first
    | apply norm_add_le_size | apply norm_sub_le_size | apply norm_mul_le_size
    | apply norm_pow_le_size | apply norm_sum_le_size | intro _
    | refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).2 ?_
  | simp only [norm_neg, norm_one, norm_zero, Int.norm_cast_real, Complex.norm_intCast,
      ← Real.norm_eq_abs, Complex.norm_real, Real.norm_natCast, Complex.norm_natCast,
      Int.norm_natCast, Real.norm_ofNat, Complex.norm_ofNat]
  | small_entries
  | (fail_if_success with_reducible show ‖_‖ ≤ _
     solve | small))

macro "small_dim" : tactic => `(tactic| first
  | small_by GrowthScale.le_dim_of_level_le
  | with_reducible exact GrowthScale.le_dim_of_level_le le_rfl (by omega)
  | exact GrowthScale.le_dim_of_le_add_two (by omega)
  | with_reducible apply GrowthScale.add_le_dim
  | (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›
     small_by GrowthScale.le_size_of_level_le)
  | small_card
  | with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›
  | with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size (.id_of_ack ‹_›)
  | with_reducible apply GrowthScale.DimAbsorbs.mul_le_dim_add_two ‹_›
  | with_reducible apply GrowthScale.DimAbsorbs.pow_le_dim_add_three ‹_›
  | (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow
     norm_num
     done))

macro "small_size" : tactic => `(tactic| first
  | small_by GrowthScale.le_size_of_level_le
  | small_by GrowthScale.le_size_of_le_dim
  | with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)
  | with_reducible exact GrowthScale.le_size_of_le_dim le_rfl (by omega)
  | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl
  | with_reducible first
    | apply GrowthScale.mul_le | apply GrowthScale.pow_le_size_succ_of_le_dim | apply GrowthScale.factorial_le
    | apply GrowthScale.sum_le | apply GrowthScale.prod_le | apply max_le
  | (refine GrowthScale.le_size_of_le_dim ?_ le_rfl
     with_reducible apply GrowthScale.le_dim_add_of_le_two_pow
     norm_num
     done)
  | with_reducible apply GrowthScale.add_le
  | small_card
  | (with_reducible apply natAbs_le_iff_norm_le.2
     small_norm))

macro "small_two_pow" : tactic => `(tactic| first
  | small_by GrowthScale.le_two_pow_of_le_two_pow
  | with_reducible exact GrowthScale.le_two_pow_of_le_two_pow le_rfl (by omega)
  | with_reducible first
    | apply GrowthScale.mul_le_two_pow | apply GrowthScale.pow_le_two_pow | apply GrowthScale.factorial_le_two_pow
  | ((with_reducible show OfNat.ofNat _ ≤ _); apply GrowthScale.le_two_pow_of_le)
  | with_reducible apply GrowthScale.add_le_two_pow
  | apply GrowthScale.le_two_pow_of_le)

macro "small_real" : tactic => `(tactic| first
  | small_by GrowthScale.le_cast_size_of_level_le
  | with_reducible first
    | exact GrowthScale.one_le_cast _ _ | apply GrowthScale.cast_le | apply GrowthScale.ofNat_le
    | apply GrowthScale.add_le_cast | apply GrowthScale.mul_le_cast | apply GrowthScale.pow_le_cast
    | apply GrowthScale.log_natCast_le | apply max_le | exact Nat.cast_nonneg _
  | (with_reducible first | show ‖_‖ ≤ _ | show |_| ≤ _
     small_norm))

macro "small_ball" : tactic => `(tactic| first
  | small_by mem_smallPolyValues_of_le
  | small_by PolySizeLE.mem_smallPolyValues_of_le
  | with_reducible first
    | exact zero_mem_smallPolyValues | exact one_mem_smallPolyValues | apply ofNat_mem_smallPolyValues | apply natCast_mem_smallPolyValues
    | apply add_mem_smallPolyValues | apply sub_mem_smallPolyValues | apply mul_mem_smallPolyValues | apply pow_mem_smallPolyValues
    | apply neg_mem_smallPolyValues | apply sum_mem_smallPolyValues | apply prod_mem_smallPolyValues | apply det_mem_smallPolyValues
    | apply polynomial_C_mem_smallPolyValues | apply C_mem_smallPolyValues | apply pderiv_mem_smallPolyValues
  | (refine mem_smallPolyValues_of_mem ?_; solve | assumption | simp [*])
  | (small_by mem_smallPolyValues_of_le_of_subset
     grind)
  | with_reducible apply intCast_mem_smallPolyValues
  | (small_entries
     solve | small))

macro "small_roots" : tactic => `(tactic| first
  | small_by mem_smallRoots_of_le
  | (with_reducible apply mem_smallRoots_of_mem_smallPolyValues; small_by mem_smallPolyValues_of_le)
  | (with_reducible apply mem_smallRoots_of_mem_boundedFractions; small_by mem_boundedFractions_of_le)
  | with_reducible first
    | apply add_mem_smallRoots | apply sub_mem_smallRoots | apply mul_mem_smallRoots | apply div_mem_smallRoots
    | apply pow_mem_smallRoots | apply zpow_mem_smallRoots | apply neg_mem_smallRoots | apply inv_mem_smallRoots
    | apply sum_mem_smallRoots | apply prod_mem_smallRoots | apply det_mem_smallRoots
  | (refine mem_smallRoots_of_mem ?_; solve | assumption | simp [*])
  | (small_by mem_smallRoots_of_le_of_subset
     grind)
  | (small_entries
     solve | small)
  | with_reducible apply mem_smallRoots_of_mem_smallPolyValues)

macro "small_level" : tactic => `(tactic|
  (with_reducible first
    | refine of_forall_level (x := _ + _) (P := fun t ↦ _ ≤ GrowthScale.size _ t) fun _ _ ↦ ?_
    | refine of_forall_level (x := _ + _) (P := fun t ↦ _ < GrowthScale.size _ t) fun _ _ ↦ ?_
    | refine of_forall_level (x := _ + _) (P := fun t ↦ _ ≤ GrowthScale.dim _ t) fun _ _ ↦ ?_
    | refine of_forall_level (x := _ + _) (P := fun t ↦ _ ≤ 2 ^ GrowthScale.size _ t) fun _ _ ↦ ?_
    | refine of_forall_level (x := _ + _) (P := fun t ↦ (_ : ℝ) ≤ (GrowthScale.size _ t : ℕ))
        fun _ _ ↦ ?_
    | refine of_forall_level (x := _ + _)
        (P := fun t ↦ _ ∈ smallRoots (GrowthScale.size _ t) _) fun _ _ ↦ ?_
    | refine of_forall_level (x := _ + _)
        (P := fun t ↦ _ ∈ smallPolyValues (GrowthScale.size _ t) _) fun _ _ ↦ ?_
   beta_reduce))

macro_rules | `(tactic| small) => `(tactic| focus
  try unfold smallPolysOver at *
  repeat' first
    | small_by subset_smallRoots_of_le
    | small_by subset_smallPolyValues_of_le
    | (small_level
       solve | small)
    | with_reducible first
      | apply Set.union_subset | apply Set.insert_subset | refine Set.range_subset_iff.2 ?_
      | exact GrowthScale.cast_pos _ _ | apply GrowthScale.lt_size_succ_of_le_size | refine mem_smallPolyValues_range_X.1 ?_
    | with_reducible intro _
    | ((with_reducible show _ ∈ smallRoots _ _); small_roots)
    | ((with_reducible show _ ∈ smallPolyValues _ _); small_ball)
    | ((with_reducible show _ ∈ boundedFractions _ _)
       first | small_by mem_boundedFractions_of_le | apply mem_boundedFractions_of_mem_smallPolyValues)
    | ((with_reducible show (_ : ℕ) ≤ GrowthScale.size _ _); small_size)
    | ((with_reducible show (_ : ℕ) ≤ GrowthScale.dim _ _); small_dim)
    | ((with_reducible show (_ : ℕ) ≤ 2 ^ GrowthScale.size _ _); small_two_pow)
    | ((with_reducible show (_ : ℝ) ≤ (GrowthScale.size _ _ : ℕ)); small_real)
    | ((with_reducible show (0 : ℝ) ≤ _); first | assumption | positivity)
    | unfold smallPolysOver
    | simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option,
        Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun,
        Fintype.card_unit, Nat.card_eq_fintype_card]
    | ((with_reducible show (_ : ℕ) ≤ _)
       small_linear)
    | ((with_reducible show (_ : Set _) ⊆ _)
       intro _ _))

@[inherit_doc tacticSmall]
macro "small" "[" facts:term,* "]" : tactic => `(tactic| focus
  $[have := $facts]*
  small)

end Size
