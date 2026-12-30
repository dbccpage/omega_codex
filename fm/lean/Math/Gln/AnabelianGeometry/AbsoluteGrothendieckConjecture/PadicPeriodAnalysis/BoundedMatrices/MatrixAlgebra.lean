import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.BoundedMatrices.Statement

open Filter Topology

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices

section Basic

variable {S : Type} [NormedCommRing S] {I : Type}

theorem isNullColMatrix_exists_bound {a : I → I → S} (ha : isNullColMatrix a) : ∃ C, 0 ≤ C ∧ ∀ i j, ‖a i j‖ ≤ C := by
  unfold isNullColMatrix at ha
  obtain ⟨⟨C, hC⟩, -⟩ := ha
  exact ⟨max C 0, le_max_right _ _, fun i j => (hC i j).trans (le_max_left _ _)⟩

theorem isNullColMatrix_tendsto_column {a : I → I → S} (ha : isNullColMatrix a) (j : I) :
    Tendsto (fun i => a i j) cofinite (𝓝 0) := by
  unfold isNullColMatrix at ha
  exact ha.2 j

theorem isMat_mk {a : I → I → S} (C : ℝ) (h₁ : ∀ i j, ‖a i j‖ ≤ C)
    (h₂ : ∀ j, Tendsto (fun i => a i j) cofinite (𝓝 0)) : isNullColMatrix a := by
  unfold isNullColMatrix
  exact ⟨⟨C, h₁⟩, h₂⟩

theorem tendsto_cofinite_mul_zero_of_bounded {J : Type} {f g : J → S} {C : ℝ} (hf : ∀ k, ‖f k‖ ≤ C)
    (hg : Tendsto g cofinite (𝓝 0)) : Tendsto (fun k => f k * g k) cofinite (𝓝 0) := by
  have h1 : Tendsto (fun k => |C| * ‖g k‖) cofinite (𝓝 0) := by
    simpa using (tendsto_zero_iff_norm_tendsto_zero.1 hg).const_mul |C|
  refine squeeze_zero_norm (fun k => ?_) h1
  calc ‖f k * g k‖ ≤ ‖f k‖ * ‖g k‖ := norm_mul_le _ _
    _ ≤ |C| * ‖g k‖ :=
        mul_le_mul_of_nonneg_right ((hf k).trans (le_abs_self C)) (norm_nonneg _)

theorem isMat_of_bound (a : I → I → S) (b : I → I → S) (c : ℝ) (hb : isNullColMatrix b)
    (h : ∀ i j, ‖a i j‖ ≤ c * ‖b i j‖) : isNullColMatrix a := by
  obtain ⟨C, hC0, hC⟩ := isNullColMatrix_exists_bound hb
  have h' : ∀ i j, ‖a i j‖ ≤ |c| * ‖b i j‖ := fun i j =>
    (h i j).trans (mul_le_mul_of_nonneg_right (le_abs_self c) (norm_nonneg _))
  refine isMat_mk (|c| * C) (fun i j => (h' i j).trans
    (mul_le_mul_of_nonneg_left (hC i j) (abs_nonneg c))) fun j => ?_
  have h1 : Tendsto (fun i => |c| * ‖b i j‖) cofinite (𝓝 0) := by
    simpa using (tendsto_zero_iff_norm_tendsto_zero.1 (isNullColMatrix_tendsto_column hb j)).const_mul |c|
  exact squeeze_zero_norm (fun i => h' i j) h1

theorem isMat_zero : isNullColMatrix (0 : I → I → S) :=
  isMat_mk 0 (fun i j => by simp) fun j => by simpa using tendsto_const_nhds

theorem isMat_add {a b : I → I → S} (ha : isNullColMatrix a) (hb : isNullColMatrix b) :
    isNullColMatrix (a + b) := by
  obtain ⟨A, -, hA⟩ := isNullColMatrix_exists_bound ha
  obtain ⟨B, -, hB⟩ := isNullColMatrix_exists_bound hb
  refine isMat_mk (A + B) (fun i j => ?_) fun j => ?_
  · rw [Pi.add_apply, Pi.add_apply]
    exact (norm_add_le _ _).trans (add_le_add (hA i j) (hB i j))
  · simpa using (isNullColMatrix_tendsto_column ha j).add (isNullColMatrix_tendsto_column hb j)

theorem isMat_neg {a : I → I → S} (ha : isNullColMatrix a) : isNullColMatrix (-a) := by
  obtain ⟨A, -, hA⟩ := isNullColMatrix_exists_bound ha
  refine isMat_mk A (fun i j => ?_) fun j => ?_
  · rw [Pi.neg_apply, Pi.neg_apply, norm_neg]
    exact hA i j
  · simpa using (isNullColMatrix_tendsto_column ha j).neg

open Classical in
theorem isMat_one : isNullColMatrix (infiniteIdentityMatrix : I → I → S) := by
  refine isMat_mk ‖(1 : S)‖ (fun i j => ?_) fun j => ?_
  · unfold infiniteIdentityMatrix
    split_ifs <;> simp
  · refine tendsto_const_nhds.congr' ((eventually_cofinite_ne j).mono fun i hi => ?_)
    simp [infiniteIdentityMatrix, hi]

theorem norm_entry_le_matrixSupNorm {a : I → I → S} (ha : isNullColMatrix a) (i j : I) :
    ‖a i j‖ ≤ matrixSupNorm a := by
  obtain ⟨C, hC0, hC⟩ := isNullColMatrix_exists_bound ha
  have hrow : ∀ i, BddAbove (Set.range fun j => ‖a i j‖) := fun i =>
    ⟨C, by rintro _ ⟨j, rfl⟩; exact hC i j⟩
  have hall : BddAbove (Set.range fun i => ⨆ j, ‖a i j‖) :=
    ⟨C, by rintro _ ⟨i, rfl⟩; exact Real.iSup_le (hC i) hC0⟩
  unfold matrixSupNorm
  exact le_ciSup_of_le hall i (le_ciSup (hrow i) j)

theorem matrixSupNorm_le_of_forall_le {a : I → I → S} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i j, ‖a i j‖ ≤ c) :
    matrixSupNorm a ≤ c :=
  Real.iSup_le (fun i => Real.iSup_le (h i) hc) hc

theorem matrixSupNorm_nonneg (a : I → I → S) : 0 ≤ matrixSupNorm a :=
  Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => norm_nonneg _

variable (S I) in
def nullColMatrixSubgroup : AddSubgroup (I → I → S) where
  carrier := {a | isNullColMatrix a}
  zero_mem' := isMat_zero
  add_mem' := isMat_add
  neg_mem' := isMat_neg

variable (S I) in
def nullColMatrix : Type := {a : I → I → S // isNullColMatrix a}

instance instAddCommGroupNullColMatrix : AddCommGroup (nullColMatrix S I) :=
  inferInstanceAs (AddCommGroup (nullColMatrixSubgroup S I))

@[simp] theorem nullColMatrix_val_zero : (0 : nullColMatrix S I).1 = 0 := rfl
@[simp] theorem nullColMatrix_val_add (a b : nullColMatrix S I) : (a + b).1 = a.1 + b.1 := rfl
@[simp] theorem nullColMatrix_val_neg (a : nullColMatrix S I) : (-a).1 = -a.1 := rfl
@[simp] theorem nullColMatrix_val_sub (a b : nullColMatrix S I) : (a - b).1 = a.1 - b.1 := rfl

theorem nullColMatrix_ext {a b : nullColMatrix S I} (h : a.1 = b.1) : a = b := Subtype.ext h

end Basic

section Ultra

variable {S : Type} [NormedCommRing S] [IsUltrametricDist S] {I : Type}

theorem norm_tsumMatrixMul_apply_le {a b : I → I → S} {A B : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : ∀ i j, ‖a i j‖ ≤ A) (hB : ∀ i j, ‖b i j‖ ≤ B) (i j : I) :
    ‖tsumMatrixMul a b i j‖ ≤ A * B := by
  unfold tsumMatrixMul
  exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (mul_nonneg hA0 hB0)
    fun k => (norm_mul_le _ _).trans (mul_le_mul (hA i k) (hB k j) (norm_nonneg _) hA0)

theorem isMat_mul {a b : I → I → S} (ha : isNullColMatrix a) (hb : isNullColMatrix b) :
    isNullColMatrix (tsumMatrixMul a b) := by
  obtain ⟨A, hA0, hA⟩ := isNullColMatrix_exists_bound ha
  obtain ⟨B, hB0, hB⟩ := isNullColMatrix_exists_bound hb
  refine isMat_mk (A * B) (norm_tsumMatrixMul_apply_le hA0 hB0 hA hB) fun j => ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hA1 : 0 < A + 1 := by linarith
  have hB1 : 0 < B + 1 := by linarith
  have hF : {k | ¬ ‖b k j‖ < ε / (2 * (A + 1))}.Finite := by
    simpa only [dist_zero_right] using
      eventually_cofinite.1 (Metric.tendsto_nhds.1 (isNullColMatrix_tendsto_column hb j) _
        (div_pos hε (mul_pos two_pos hA1)))
  have hG : ∀ k, {i | ¬ ‖a i k‖ < ε / (2 * (B + 1))}.Finite := fun k => by
    simpa only [dist_zero_right] using
      eventually_cofinite.1 (Metric.tendsto_nhds.1 (isNullColMatrix_tendsto_column ha k) _
        (div_pos hε (mul_pos two_pos hB1)))
  rw [eventually_cofinite]
  refine (hF.biUnion fun k _ => hG k).subset ?_
  intro i hi
  have hi' : ε ≤ ‖tsumMatrixMul a b i j‖ := by simpa using hi
  by_contra hcon
  have hsmall : ∀ k, ¬ ‖b k j‖ < ε / (2 * (A + 1)) → ‖a i k‖ < ε / (2 * (B + 1)) := by
    intro k hk
    by_contra h'
    exact hcon (Set.mem_biUnion (x := k) hk h')
  have hle : ‖tsumMatrixMul a b i j‖ ≤ ε / 2 := by
    unfold tsumMatrixMul
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (half_pos hε).le fun k => ?_
    by_cases hk : ‖b k j‖ < ε / (2 * (A + 1))
    · calc ‖a i k * b k j‖ ≤ ‖a i k‖ * ‖b k j‖ := norm_mul_le _ _
        _ ≤ (A + 1) * (ε / (2 * (A + 1))) :=
            mul_le_mul (by linarith [hA i k]) hk.le (norm_nonneg _) hA1.le
        _ = ε / 2 := by field_simp
    · calc ‖a i k * b k j‖ ≤ ‖a i k‖ * ‖b k j‖ := norm_mul_le _ _
        _ ≤ (ε / (2 * (B + 1))) * (B + 1) :=
            mul_le_mul (hsmall k hk).le (by linarith [hB k j]) (norm_nonneg _)
              (div_pos hε (mul_pos two_pos hB1)).le
        _ = ε / 2 := by field_simp
  linarith [half_lt_self hε]

theorem tendsto_cofinite_prod_entry_mul_entry {b c : I → I → S} (hb : isNullColMatrix b) (hc : isNullColMatrix c) (l : I) :
    Tendsto (fun p : I × I => b p.1 p.2 * c p.2 l) cofinite (𝓝 0) := by
  obtain ⟨B, hB0, hB⟩ := isNullColMatrix_exists_bound hb
  obtain ⟨C, hC0, hC⟩ := isNullColMatrix_exists_bound hc
  have hB1 : 0 < B + 1 := by linarith
  have hC1 : 0 < C + 1 := by linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hF : {m | ¬ ‖c m l‖ < ε / (B + 1)}.Finite := by
    simpa only [dist_zero_right] using
      eventually_cofinite.1 (Metric.tendsto_nhds.1 (isNullColMatrix_tendsto_column hc l) _ (div_pos hε hB1))
  have hG : ∀ m, {k | ¬ ‖b k m‖ < ε / (C + 1)}.Finite := fun m => by
    simpa only [dist_zero_right] using
      eventually_cofinite.1 (Metric.tendsto_nhds.1 (isNullColMatrix_tendsto_column hb m) _ (div_pos hε hC1))
  rw [eventually_cofinite]
  refine (hF.biUnion fun m _ => (hG m).prod (Set.finite_singleton m)).subset ?_
  rintro ⟨k, m⟩ hkm
  have hkm' : ε ≤ ‖b k m * c m l‖ := by simpa using hkm
  by_contra hcon
  by_cases hm : ‖c m l‖ < ε / (B + 1)
  · have : ‖b k m * c m l‖ < ε := calc
        ‖b k m * c m l‖ ≤ ‖b k m‖ * ‖c m l‖ := norm_mul_le _ _
        _ ≤ (B + 1) * ‖c m l‖ :=
            mul_le_mul_of_nonneg_right (by linarith [hB k m]) (norm_nonneg _)
        _ < (B + 1) * (ε / (B + 1)) := mul_lt_mul_of_pos_left hm hB1
        _ = ε := by field_simp
    linarith
  · by_cases hk : ‖b k m‖ < ε / (C + 1)
    · have : ‖b k m * c m l‖ < ε := calc
          ‖b k m * c m l‖ ≤ ‖b k m‖ * ‖c m l‖ := norm_mul_le _ _
          _ ≤ ‖b k m‖ * (C + 1) :=
              mul_le_mul_of_nonneg_left (by linarith [hC m l]) (norm_nonneg _)
          _ < (ε / (C + 1)) * (C + 1) := mul_lt_mul_of_pos_right hk hC1
          _ = ε := by field_simp
      linarith
    · exact hcon (Set.mem_biUnion (x := m) hm (Set.mk_mem_prod hk (Set.mem_singleton m)))

theorem matrixSupNorm_add_le_max {a b : I → I → S} (ha : isNullColMatrix a) (hb : isNullColMatrix b) :
    matrixSupNorm (a + b) ≤ max (matrixSupNorm a) (matrixSupNorm b) :=
  matrixSupNorm_le_of_forall_le (le_max_of_le_left (matrixSupNorm_nonneg a)) fun i j => by
    rw [Pi.add_apply, Pi.add_apply]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le_max (norm_entry_le_matrixSupNorm ha i j) (norm_entry_le_matrixSupNorm hb i j))

variable [CompleteSpace S]

theorem summable_entry_mul_of_isNullColMatrix {a b : I → I → S} (ha : isNullColMatrix a) (hb : isNullColMatrix b)
    (i j : I) : Summable (fun k => a i k * b k j) := by
  obtain ⟨A, -, hA⟩ := isNullColMatrix_exists_bound ha
  exact NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (tendsto_cofinite_mul_zero_of_bounded (fun k => hA i k) (isNullColMatrix_tendsto_column hb j))

theorem tsumMatrixMul_assoc {a b c : I → I → S} (ha : isNullColMatrix a) (hb : isNullColMatrix b)
    (hc : isNullColMatrix c) : tsumMatrixMul (tsumMatrixMul a b) c = tsumMatrixMul a (tsumMatrixMul b c) := by
  funext i l
  simp only [tsumMatrixMul]
  obtain ⟨A, -, hA⟩ := isNullColMatrix_exists_bound ha
  have hsum : Summable (Function.uncurry fun k m => a i k * (b k m * c m l)) :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
      (tendsto_cofinite_mul_zero_of_bounded (f := fun p : I × I => a i p.1) (fun p => hA i p.1)
        (tendsto_cofinite_prod_entry_mul_entry hb hc l))
  calc ∑' m, (∑' k, a i k * b k m) * c m l
      = ∑' m, ∑' k, a i k * (b k m * c m l) := by
        refine tsum_congr fun m => ?_
        rw [← (summable_entry_mul_of_isNullColMatrix ha hb i m).tsum_mul_right]
        exact tsum_congr fun k => mul_assoc _ _ _
    _ = ∑' k, ∑' m, a i k * (b k m * c m l) := hsum.tsum_comm
    _ = ∑' k, a i k * ∑' m, b k m * c m l := by
        refine tsum_congr fun k => ?_
        rw [(summable_entry_mul_of_isNullColMatrix hb hc k l).tsum_mul_left]

theorem tsumMatrixMul_add {a b c : I → I → S} (ha : isNullColMatrix a) (hb : isNullColMatrix b)
    (hc : isNullColMatrix c) : tsumMatrixMul a (b + c) = tsumMatrixMul a b + tsumMatrixMul a c := by
  funext i j
  simp only [tsumMatrixMul, Pi.add_apply, mul_add]
  exact (summable_entry_mul_of_isNullColMatrix ha hb i j).tsum_add (summable_entry_mul_of_isNullColMatrix ha hc i j)

theorem add_tsumMatrixMul {a b c : I → I → S} (ha : isNullColMatrix a) (hb : isNullColMatrix b)
    (hc : isNullColMatrix c) : tsumMatrixMul (a + b) c = tsumMatrixMul a c + tsumMatrixMul b c := by
  funext i j
  simp only [tsumMatrixMul, Pi.add_apply, add_mul]
  exact (summable_entry_mul_of_isNullColMatrix ha hc i j).tsum_add (summable_entry_mul_of_isNullColMatrix hb hc i j)

omit [IsUltrametricDist S] [CompleteSpace S] in
theorem zero_tsumMatrixMul (b : I → I → S) : tsumMatrixMul 0 b = 0 := by
  funext i j
  simp [tsumMatrixMul]

omit [IsUltrametricDist S] [CompleteSpace S] in
theorem tsumMatrixMul_zero (a : I → I → S) : tsumMatrixMul a 0 = 0 := by
  funext i j
  simp [tsumMatrixMul]

omit [IsUltrametricDist S] [CompleteSpace S] in
theorem infiniteIdentityMatrix_tsumMatrixMul (b : I → I → S) : tsumMatrixMul infiniteIdentityMatrix b = b := by
  funext i j
  simp only [tsumMatrixMul, infiniteIdentityMatrix]
  rw [tsum_eq_single i]
  · simp
  · intro k hk
    simp [Ne.symm hk]

omit [IsUltrametricDist S] [CompleteSpace S] in
theorem tsumMatrixMul_infiniteIdentityMatrix (a : I → I → S) : tsumMatrixMul a infiniteIdentityMatrix = a := by
  funext i j
  simp only [tsumMatrixMul, infiniteIdentityMatrix]
  rw [tsum_eq_single j]
  · simp
  · intro k hk
    simp [hk]

omit [CompleteSpace S] in
noncomputable instance instMulNullColMatrix : Mul (nullColMatrix S I) :=
  ⟨fun a b => ⟨tsumMatrixMul a.1 b.1, isMat_mul a.2 b.2⟩⟩

omit [IsUltrametricDist S] [CompleteSpace S] in
noncomputable instance instOneNullColMatrix : One (nullColMatrix S I) := ⟨⟨infiniteIdentityMatrix, isMat_one⟩⟩

omit [CompleteSpace S] in
@[simp] theorem nullColMatrix_val_mul (a b : nullColMatrix S I) : (a * b).1 = tsumMatrixMul a.1 b.1 := rfl

omit [IsUltrametricDist S] [CompleteSpace S] in
@[simp] theorem nullColMatrix_val_one : (1 : nullColMatrix S I).1 = infiniteIdentityMatrix := rfl

noncomputable instance instRingNullColMatrix : Ring (nullColMatrix S I) :=
  { instAddCommGroupNullColMatrix, instMulNullColMatrix, instOneNullColMatrix with
    mul_assoc := fun a b c => Subtype.ext (tsumMatrixMul_assoc a.2 b.2 c.2)
    one_mul := fun a => Subtype.ext (infiniteIdentityMatrix_tsumMatrixMul a.1)
    mul_one := fun a => Subtype.ext (tsumMatrixMul_infiniteIdentityMatrix a.1)
    left_distrib := fun a b c => Subtype.ext (tsumMatrixMul_add a.2 b.2 c.2)
    right_distrib := fun a b c => Subtype.ext (add_tsumMatrixMul a.2 b.2 c.2)
    zero_mul := fun a => Subtype.ext (zero_tsumMatrixMul a.1)
    mul_zero := fun a => Subtype.ext (tsumMatrixMul_zero a.1) }

noncomputable def nullColMatrixRingNorm : RingNorm (nullColMatrix S I) where
  toFun a := matrixSupNorm a.1
  map_zero' := le_antisymm (matrixSupNorm_le_of_forall_le le_rfl fun i j => by simp) (matrixSupNorm_nonneg _)
  add_le' a b :=
    (matrixSupNorm_add_le_max a.2 b.2).trans
      (max_le_add_of_nonneg (matrixSupNorm_nonneg _) (matrixSupNorm_nonneg _))
  neg' a := by
    simp only [nullColMatrix_val_neg, matrixSupNorm, Pi.neg_apply, norm_neg]
  mul_le' a b := by
    show matrixSupNorm (tsumMatrixMul a.1 b.1) ≤ matrixSupNorm a.1 * matrixSupNorm b.1
    exact matrixSupNorm_le_of_forall_le (mul_nonneg (matrixSupNorm_nonneg _) (matrixSupNorm_nonneg _))
      (norm_tsumMatrixMul_apply_le (matrixSupNorm_nonneg _) (matrixSupNorm_nonneg _)
        (norm_entry_le_matrixSupNorm a.2) (norm_entry_le_matrixSupNorm b.2))
  eq_zero_of_map_eq_zero' a h := by
    have h' : matrixSupNorm a.1 = 0 := h
    refine Subtype.ext (funext fun i => funext fun j => ?_)
    have := norm_entry_le_matrixSupNorm a.2 i j
    rw [h'] at this
    exact norm_le_zero_iff.1 this

noncomputable instance instNormedRingNullColMatrix : NormedRing (nullColMatrix S I) :=
  RingNorm.toNormedRing nullColMatrixRingNorm

theorem nullColMatrix_norm_eq (a : nullColMatrix S I) : ‖a‖ = matrixSupNorm a.1 := rfl

theorem nullColMatrix_norm_entry_le (a : nullColMatrix S I) (i j : I) : ‖a.1 i j‖ ≤ ‖a‖ :=
  norm_entry_le_matrixSupNorm a.2 i j

theorem nullColMatrix_norm_le_of_forall_le (a : nullColMatrix S I) (c : ℝ) (hc : 0 ≤ c) (h : ∀ i j, ‖a.1 i j‖ ≤ c) :
    ‖a‖ ≤ c :=
  matrixSupNorm_le_of_forall_le hc h

theorem nullColMatrix_hasSum_mul (a b : nullColMatrix S I) (i j : I) :
    HasSum (fun k => a.1 i k * b.1 k j) ((a * b).1 i j) :=
  (summable_entry_mul_of_isNullColMatrix a.2 b.2 i j).hasSum

instance instIsUltrametricDistNullColMatrix : IsUltrametricDist (nullColMatrix S I) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun a b =>
    matrixSupNorm_add_le_max a.2 b.2

instance instNormOneClassNullColMatrix [NormOneClass S] [Nonempty I] : NormOneClass (nullColMatrix S I) where
  norm_one := by
    rw [nullColMatrix_norm_eq, nullColMatrix_val_one]
    apply le_antisymm
    · exact matrixSupNorm_le_of_forall_le zero_le_one fun i j => by
        unfold infiniteIdentityMatrix
        split_ifs <;> simp
    · obtain ⟨i⟩ := ‹Nonempty I›
      have h := norm_entry_le_matrixSupNorm (isMat_one (S := S)) i i
      have h1 : (infiniteIdentityMatrix : I → I → S) i i = 1 := if_pos rfl
      rw [h1, norm_one] at h
      exact h

theorem nullColMatrix_norm_entry_sub_le_dist (x y : nullColMatrix S I) (i j : I) : ‖x.1 i j - y.1 i j‖ ≤ dist x y := by
  rw [dist_eq_norm]
  exact nullColMatrix_norm_entry_le (x - y) i j

instance instCompleteSpaceNullColMatrix : CompleteSpace (nullColMatrix S I) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hcs : ∀ i j, CauchySeq fun n => (u n).1 i j := fun i j => by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm n hn => by
      rw [dist_eq_norm]
      exact (nullColMatrix_norm_entry_sub_le_dist _ _ i j).trans_lt (hN m hm n hn)⟩
  choose a ha using fun i j => cauchySeq_tendsto_of_complete (hcs i j)
  have hunif : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ i j, ‖(u m).1 i j - a i j‖ ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
    refine ⟨N, fun m hm i j => ?_⟩
    have hlim : Tendsto (fun n => ‖(u m).1 i j - (u n).1 i j‖) atTop
        (𝓝 ‖(u m).1 i j - a i j‖) :=
      (tendsto_const_nhds.sub (ha i j)).norm
    exact le_of_tendsto hlim (eventually_atTop.2 ⟨N, fun n hn =>
      (nullColMatrix_norm_entry_sub_le_dist (u m) (u n) i j).trans (hN m hm n hn).le⟩)
  have hclose : ∀ δ > 0, ∃ N, ∀ i j, ‖a i j‖ ≤ δ + ‖(u N).1 i j‖ := by
    intro δ hδ
    obtain ⟨N, hN⟩ := hunif δ hδ
    refine ⟨N, fun i j => ?_⟩
    have h1 := norm_add_le (a i j - (u N).1 i j) ((u N).1 i j)
    rw [sub_add_cancel] at h1
    have h2 : ‖a i j - (u N).1 i j‖ ≤ δ := by
      rw [norm_sub_rev]
      exact hN N le_rfl i j
    linarith
  have hmat : isNullColMatrix a := by
    obtain ⟨N, hN⟩ := hclose 1 one_pos
    refine isMat_mk (1 + ‖u N‖)
      (fun i j => by linarith [hN i j, nullColMatrix_norm_entry_le (u N) i j]) fun j => ?_
    rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨N', hN'⟩ := hclose (δ / 2) (half_pos hδ)
    refine (Metric.tendsto_nhds.1 (isNullColMatrix_tendsto_column (u N').2 j) (δ / 2) (half_pos hδ)).mono
      fun i hi => ?_
    rw [dist_zero_right] at hi ⊢
    linarith [hN' i j]
  let A : nullColMatrix S I := ⟨a, hmat⟩
  refine ⟨A, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hunif (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  calc ‖u n - A‖ ≤ ε / 2 :=
        nullColMatrix_norm_le_of_forall_le _ _ (half_pos hε).le fun i j => hN n hn i j
    _ < ε := half_lt_self hε

theorem nullColMatrix_continuous_entry (i j : I) : Continuous fun a : nullColMatrix S I => a.1 i j :=
  LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm]
    exact nullColMatrix_norm_entry_sub_le_dist x y i j)

end Ultra

end AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices
