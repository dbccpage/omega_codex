import Mathlib
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.SpecializationMatrixCocycle
variable {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] [DecidableEq n]
def HasEntryNormBound₄ (r : ℝ) (X : Matrix n n (PadicAlgCl l)) : Prop := ∀ i j, ‖X i j‖ ≤ r
theorem entryNormBound_mul {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) {X Y : Matrix n n (PadicAlgCl l)} (hX : HasEntryNormBound₄ r X) (hY : HasEntryNormBound₄ s Y) : HasEntryNormBound₄ (r * s) (X * Y) := fun i j => by
  rw [mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hr hs) fun k _ => by
    rw [norm_mul]; exact mul_le_mul (hX _ _) (hY _ _) (norm_nonneg _) hr
theorem entryNormBound_add {r : ℝ} {X Y : Matrix n n (PadicAlgCl l)} (hX : HasEntryNormBound₄ r X) (hY : HasEntryNormBound₄ r Y) : HasEntryNormBound₄ r (X + Y) := fun i j =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hX i j) (hY i j))
theorem entryNormBound_one : HasEntryNormBound₄ 1 (1 : Matrix n n (PadicAlgCl l)) := fun i j => by
  rw [one_apply]; split_ifs <;> simp
theorem nl : ‖(l : PadicAlgCl l)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[l] (PadicAlgCl l)), norm_algebraMap']
  exact Padic.norm_p_lt_one
variable {H : Type} [Group H]
def V (φ : H →* Matrix n n (PadicAlgCl l)) (h1 : ∀ g, HasEntryNormBound₄ 1 (φ g)) (r : ℝ) (hr : 0 ≤ r) : Subgroup H where
  carrier := {g | HasEntryNormBound₄ r (φ g - 1)}
  one_mem' := fun i j => by simpa using hr
  mul_mem' := fun {a b} ha hb => by
    have := entryNormBound_add (by simpa using entryNormBound_mul zero_le_one hr (h1 a) hb) ha
    simpa [mul_sub] using this
  inv_mem' := fun {a} ha => by
    have := entryNormBound_mul zero_le_one hr (h1 a⁻¹) ha
    rw [mul_sub, ← map_mul, inv_mul_cancel, map_one, mul_one, one_mul] at this
    intro i j
    rw [← neg_sub, neg_apply, norm_neg]; exact this i j
theorem mat [TopologicalSpace H] (φ : H →* Matrix n n (PadicAlgCl l)) (hc : ∀ i j, Continuous fun g => φ g i j)
    (hs : ∀ g i j, ‖(φ g - 1) i j‖ < 1) (h : H)
    (hh : ∀ U : Subgroup H, U.Normal → IsOpen (U : Set H) → (∀ g, ∃ a, g ^ l ^ a ∈ U) → (∀ g, φ g = 1 → g ∈ U) → h ∈ U) : φ h = 1 := by
  have h1 : ∀ g, HasEntryNormBound₄ 1 (φ g) := fun g => by
    simpa using entryNormBound_add (X := φ g - 1) (fun i j => (hs g i j).le) entryNormBound_one
  have key : ∀ r (hr : 0 < r), h ∈ V φ h1 r hr.le := fun r hr => by
    refine hh _ ⟨fun a ha g => ?_⟩ ?_ (fun g => ?_) (fun g hg i j => by simpa [hg] using hr.le)
    · have := entryNormBound_mul (by simpa using hr.le) zero_le_one (entryNormBound_mul zero_le_one hr.le (h1 g) ha) (h1 g⁻¹)
      rw [mul_sub, sub_mul, mul_one (φ g), ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one, one_mul, mul_one] at this
      exact this
    · have : (V φ h1 r hr.le : Set H) = ⋂ i, ⋂ j, (fun g => φ g i j) ⁻¹' Metric.closedBall ((1 : Matrix n n (PadicAlgCl l)) i j) r := by
        ext g; simp only [Set.mem_iInter, Set.mem_preimage, mem_closedBall_iff_norm]; rfl
      rw [this]
      exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
        (IsUltrametricDist.isOpen_closedBall _ hr.ne').preimage (hc i j)
    · obtain ⟨t, ht1, htl, ht⟩ : ∃ t : ℝ, t < 1 ∧ ‖(l : PadicAlgCl l)‖ ≤ t ∧ HasEntryNormBound₄ t (φ g - 1) := by
        refine ⟨max ‖(l : PadicAlgCl l)‖ ‖fun p : n × n => (φ g - 1) p.1 p.2‖, max_lt nl ((pi_norm_lt_iff one_pos).2 fun p => hs g _ _), le_max_left _ _, fun i j => ?_⟩
        exact (norm_le_pi_norm (fun p : n × n => (φ g - 1) p.1 p.2) (i, j)).trans (le_max_right _ _)
      have ht0 : 0 ≤ t := (norm_nonneg _).trans htl
      have hg : g ∈ V φ h1 t ht0 := ht
      have : ∀ a, HasEntryNormBound₄ (t ^ a) (φ (g ^ l ^ a) - 1) := by
        intro a
        induction a with
        | zero => intro i j; simpa using (hs g i j).le
        | succ a ih =>
          rw [pow_succ l, pow_mul, map_pow, ← geom_sum_mul, pow_succ']
          refine entryNormBound_mul ht0 (pow_nonneg ht0 _) ?_ ih
          have e : ∑ i ∈ Finset.range l, φ (g ^ l ^ a) ^ i = (l : PadicAlgCl l) • (1 : Matrix n n (PadicAlgCl l)) + ∑ i ∈ Finset.range l, (φ ((g ^ l ^ a) ^ i) - 1) := by
            simp [Finset.sum_sub_distrib, Nat.cast_smul_eq_nsmul]
          rw [e]
          refine entryNormBound_add (fun i j => ?_) fun i j => ?_
          · rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
            exact (mul_le_of_le_one_right (norm_nonneg _) (entryNormBound_one i j)).trans htl
          · rw [Matrix.sum_apply]
            exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ht0 fun k _ => pow_mem (pow_mem hg _) k i j
      obtain ⟨a, ha⟩ := exists_pow_lt_of_lt_one hr ht1
      exact ⟨a, fun i j => (this a i j).trans ha.le⟩
  rw [← sub_eq_zero]
  ext i j
  exact norm_le_zero_iff.1 (le_of_forall_pos_le_add fun r hr => by simpa using key r hr i j)
theorem rep_eq_one_and_cocycle_eq_zero [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] (ρ : H →* GL n (PadicAlgCl l)) (hc : ∀ i j, Continuous fun g => (ρ g).val i j)
    (hs : ∀ g i j, ‖((ρ g).val - 1) i j‖ < 1) (c : H → n → PadicAlgCl l) (hcc : Continuous c)
    (hm : ∀ g h, c (g * h) = c g + c h ᵥ* (ρ g⁻¹).val) (h : H)
    (hh : ∀ U : Subgroup H, U.Normal → IsOpen (U : Set H) → (∀ g, ∃ a, g ^ l ^ a ∈ U) → (∀ g, ρ g = 1 → c g = 0 → g ∈ U) → h ∈ U) :
    ρ h = 1 ∧ c h = 0 := by
  obtain ⟨C, hC⟩ := (isCompact_range hcc).isBounded.exists_pos_norm_lt
  obtain ⟨a, ha⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hC.1) (nl (l := l))
  set s := (l : PadicAlgCl l) ^ a with hs'
  have hs0 : s ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  have c1 : c 1 = 0 := by simpa using hm 1 1
  let φ : H →* Matrix (n ⊕ Unit) (n ⊕ Unit) (PadicAlgCl l) :=
    { toFun := fun g => fromBlocks (ρ g⁻¹).valᵀ (of fun i _ => s * c g i) 0 1
      map_one' := by simp [c1, ← fromBlocks_one]; rfl
      map_mul' := fun g h => by
        rw [fromBlocks_multiply]
        congr 1
        · simp
        · ext i j; simp [hm, mul_apply, vecMul, dotProduct, Finset.mul_sum, mul_add, add_comm, mul_comm, mul_left_comm, mul_assoc]
        · simp
        · simp }
  have hφ : ∀ g, φ g = 1 ↔ ρ g = 1 ∧ c g = 0 := fun g => by
    change fromBlocks _ _ _ _ = _ ↔ _
    rw [← fromBlocks_one, fromBlocks_inj]
    simp only [and_true, transpose_eq_one, Units.val_eq_one, map_inv, inv_eq_one]
    refine and_congr Iff.rfl ⟨fun e => funext fun i => ?_, fun e => ?_⟩
    · simpa [hs0] using congrFun (congrFun e i) ()
    · ext i j; simp [e]
  refine (hφ h).1 (mat φ ?_ ?_ h fun U a b c d => hh U a b c fun g e f => d g ((hφ g).2 ⟨e, f⟩))
  · rintro (i | i) (j | j)
    · exact (hc j i).comp continuous_inv
    · exact (continuous_const.mul ((continuous_apply i).comp hcc) : Continuous fun g => s * c g i)
    · exact continuous_const
    · exact continuous_const
  · rintro g (i | i) (j | j)
    · have := hs g⁻¹ j i
      simpa [φ, one_apply, eq_comm] using this
    · have h1 := (norm_le_pi_norm (c g) i).trans_lt (hC.2 _ ⟨g, rfl⟩)
      have : ‖s‖ * ‖c g i‖ < 1 := by
        rw [hs', norm_pow]
        calc _ ≤ C⁻¹ * ‖c g i‖ := by gcongr
          _ < 1 := by rw [inv_mul_lt_iff₀ hC.1]; simpa using h1
      simpa [φ] using this
    · simp [φ]
    · simp [φ]
end PadicSections.G.FunctionFieldLanglands.SpecializationMatrixCocycle
