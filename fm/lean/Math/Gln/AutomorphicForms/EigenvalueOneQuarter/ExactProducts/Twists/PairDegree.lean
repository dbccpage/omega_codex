import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Rotation.UpperBound
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Twists.BlockMatrices
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Twists.LabelShift

open Gaussian Discrete Discrete.PartitionProfile Products Matrix ValuedModule MetricLattice
  PlaceModule
open scoped NNReal

namespace ExactProducts

variable {O ρ κ : Type} [CommRing O] [Fintype ρ] [Fintype κ]
  {f : LabelledMatrixFun O (PartitionProfile × ℝ)}

theorem pairDegree_comm (hf : IsConvexDegree f) (p q) : pairDegree f p q = pairDegree f q p := by
  rw [← hf.val_lattice_sup_lattice, ← hf.val_lattice_sup_lattice, sup_comm]

theorem fst_le_pairDegree (hf : IsConvexDegree f) (p q) : p.2 ≤ pairDegree f p q := by
  rw [← hf.val_lattice_sup_lattice, ← hf.val_lattice p]
  exact val_mono le_sup_left

theorem snd_le_pairDegree (hf : IsConvexDegree f) (p q) : q.2 ≤ pairDegree f p q := by
  rw [← hf.val_lattice_sup_lattice, ← hf.val_lattice q]
  exact val_mono le_sup_right

theorem pairDegree_raise (hf : IsConvexDegree f) (p q : PartitionProfile × ℝ) (c : ℝ) :
    pairDegree f (p.1, p.2 + c) (q.1, q.2 + c) = pairDegree f p q + c := by
  have h := hf.raise (1 : Matrix Unit Unit O).bordered_mulVec_surjective
    (Sum.elim (fun _ => p) fun _ => q) c
  rw [Fintype.card_unique, Nat.cast_one, one_mul] at h
  refine Eq.trans (congrArg (f (1 : Matrix Unit Unit O).bordered) ?_) h
  funext i
  cases i <;> rfl

theorem pairDegree_frame (hf : IsConvexDegree f) (g a b) :
    pairDegree f (frame g a) (frame g b) = pairDegree f (frame g (a - b)) 0 + b.2 := by
  have h := apply_frame_add hf (1 : Matrix Unit Unit O).bordered_mulVec_surjective g
    (Sum.elim (fun _ => a - b) fun _ => 0) b
  rw [Fintype.card_unique, Nat.cast_one, one_mul] at h
  refine Eq.trans (congrArg (f (1 : Matrix Unit Unit O).bordered) ?_)
    (h.trans (congrArg (· + b.2) (congrArg (f (1 : Matrix Unit Unit O).bordered) ?_))) <;>
    funext i <;> cases i <;> simp

theorem pairDegree_labelJoin (hf : IsConvexDegree f) (p p' q) :
    pairDegree f (labelJoin p q) (labelJoin p' q) = pairDegree f p p' + q.2 := by
  have h := apply_labelJoin_const hf (1 : Matrix Unit Unit O).bordered_mulVec_surjective
    (Sum.elim (fun _ => p) fun _ => p') q
  rw [Fintype.card_unique, Nat.cast_one, one_mul] at h
  refine Eq.trans (congrArg (f (1 : Matrix Unit Unit O).bordered) ?_) h
  funext i
  cases i <;> rfl

theorem pairDegree_labelJoin' (hf : IsConvexDegree f) (p q q') :
    pairDegree f (labelJoin p q) (labelJoin p q') = pairDegree f q q' + p.2 := by
  have h := apply_const_labelJoin hf (1 : Matrix Unit Unit O).bordered_mulVec_surjective p
    (Sum.elim (fun _ => q) fun _ => q')
  rw [Fintype.card_unique, Nat.cast_one, one_mul] at h
  refine Eq.trans (congrArg (f (1 : Matrix Unit Unit O).bordered) ?_) h
  funext i
  cases i <;> rfl

theorem one_bordered_le [DecidableEq κ] (hf : IsConvexDegree f) (q p : κ → PartitionProfile × ℝ) :
    f (1 : Matrix κ κ O).bordered (Sum.elim q p) - ∑ i, (p i).2 ≤
      ∑ i, (pairDegree f (q i) (p i) - (p i).2) := by
  rw [← hf.val_bordered, Sub.mapSup_one, ← hf.val_box, ← relVal_eq_val_sup_sub]
  calc _ ≤ ∑ i, relVal (hf.lattice (q i)) (hf.lattice (p i)) := relVal_pi_le ..
    _ = _ := by
        simp only [relVal_eq_val_sup_sub, hf.val_lattice_sup_lattice, hf.val_lattice]

open Label in
theorem fromCols_self_le (hf : IsConvexDegree f) {v : Matrix ρ κ O} (hv : v.mulVec.Surjective)
    (q p : κ → PartitionProfile × ℝ) :
    f (fromCols v v) (Sum.elim q p) ≤ f v p + ∑ i, (pairDegree f (q i) (p i) - (p i).2) := by
  classical
  have h := vol_fromCols_mul_le hf.toIsLogVolume hv (1 : Matrix κ κ O) q p
  rw [Matrix.mul_one, hf.one] at h
  linarith [one_bordered_le hf q p]

open Label in
theorem le_add_sum_pairDegree (hf : IsConvexDegree f) {v : Matrix ρ κ O} (hv : v.mulVec.Surjective)
    (q p : κ → PartitionProfile × ℝ) :
    f v q ≤ f v p + ∑ i, (pairDegree f (q i) (p i) - (p i).2) := by
  exact (vol_le_fromCols' hf.toIsLogVolume hv v q p).trans (fromCols_self_le hf hv q p)

theorem abs_le_sum_pairDegree (hf : IsConvexDegree f) {v : Matrix ρ κ O} (hv : v.mulVec.Surjective)
    (p : κ → PartitionProfile × ℝ) : |f v p| ≤ ∑ i, (pairDegree f (p i) 0 + |(p i).2|) := by
  refine abs_le'.2 ⟨(le_sum_pairDegree hf hv p).trans (Finset.sum_le_sum fun i _ =>
    le_add_of_nonneg_right (abs_nonneg _)), ?_⟩
  have h := le_add_sum_pairDegree hf hv 0 p
  rw [apply_zero hf hv] at h
  refine (neg_le_iff_add_nonneg'.2 h).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Pi.zero_apply, pairDegree_comm hf]
  linarith [neg_abs_le (p i).2]

theorem mul_pairDegree_le (hf : IsConvexDegree f) {c : ℝ≥0} (hc : 1 ≤ c)
    (p : PartitionProfile × ℝ) : c * pairDegree f p 0 ≤ pairDegree f (c • p) 0 := by
  refine (mul_le_apply_smul hf (1 : Matrix Unit Unit O).bordered_mulVec_surjective hc
    (Sum.elim (fun _ => p) fun _ => 0)).trans_eq (congrArg _ ?_)
  funext i
  cases i <;> simp

theorem pairDegree_two_smul (hf : IsConvexDegree f) (p : PartitionProfile × ℝ) :
    pairDegree f ((2 : ℝ≥0) • p) 0 = 2 * pairDegree f p 0 := by
  refine le_antisymm ?_ (by simpa using mul_pairDegree_le hf (c := 2) one_le_two p)
  obtain ⟨g, a, rfl⟩ := exists_frame p
  have h := relVal_triangle (hf.lattice (frame g ((2 : ℝ≥0) • a))) (hf.lattice (frame g a))
    (hf.lattice 0)
  simp only [relVal_eq_val_sup_sub, hf.val_lattice_sup_lattice, hf.val_lattice] at h
  have diff : (2 : ℝ≥0) • a - a = a := by rw [two_smul, add_sub_cancel_right]
  have height : (frame g a).2 = a.2 := rfl
  rw [pairDegree_frame hf g _ a, diff, height, Prod.snd_zero, frame_smul] at h
  linarith

theorem pairDegree_smul (hf : IsConvexDegree f) (c : ℝ≥0) (p : PartitionProfile × ℝ) :
    pairDegree f (c • p) 0 = c * pairDegree f p 0 := by
  have pow (k : ℕ) (p) : pairDegree f ((2 : ℝ≥0) ^ k • p) 0 = 2 ^ k * pairDegree f p 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_smul, pairDegree_two_smul hf, ih, pow_succ', mul_assoc]
  have big (c : ℝ≥0) (hc : 1 ≤ c) (p) : pairDegree f (c • p) 0 = c * pairDegree f p 0 := by
    refine le_antisymm ?_ (mul_pairDegree_le hf hc p)
    have pos : 0 < c := one_pos.trans_le hc
    have pos' : (0 : ℝ) < c := pos
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt c (one_lt_two (α := ℝ≥0))
    have h := mul_pairDegree_le hf ((one_le_div pos).2 hk.le) (c • p)
    rw [← mul_smul, div_mul_cancel₀ _ pos.ne', pow] at h
    push_cast at h
    rw [div_mul_eq_mul_div, div_le_iff₀ pos', mul_assoc] at h
    exact (le_of_mul_le_mul_left h (by positivity)).trans_eq (mul_comm ..)
  rcases le_total 1 c with hc | hc
  · exact big c hc p
  rcases eq_or_ne c 0 with rfl | ne
  · rw [zero_smul, ← hf.val_lattice_sup_lattice, sup_idem, hf.val_lattice]
    simp
  have h := big c⁻¹ (one_le_inv₀ (pos_iff_ne_zero.2 ne) |>.2 hc) (c • p)
  rw [← mul_smul, inv_mul_cancel₀ ne, one_smul] at h
  rw [h, NNReal.coe_inv, mul_inv_cancel_left₀ (NNReal.coe_ne_zero.2 ne)]

theorem pairDegree_le_of_le_add_const {O' : Type} [CommRing O']
    {f' : LabelledMatrixFun O' (PartitionProfile × ℝ)} (hf : IsConvexDegree f)
    (hf' : IsConvexDegree f') {C : ℝ} (le : ∀ p, pairDegree f p 0 ≤ pairDegree f' p 0 + C) (p) :
    pairDegree f p 0 ≤ pairDegree f' p 0 := by
  by_contra! lt
  have pos := sub_pos.2 lt
  obtain ⟨m, hm⟩ := exists_nat_gt (C / (pairDegree f p 0 - pairDegree f' p 0))
  have h := le ((m : ℝ≥0) • p)
  rw [pairDegree_smul hf, pairDegree_smul hf', NNReal.coe_natCast] at h
  rw [div_lt_iff₀ pos] at hm
  linarith

theorem smul_mem_lattice_hom (hf : IsConvexDegree f) {a : O} {e : ℝ} (order : HasOrderGE f a e)
    (p : PartitionProfile × ℝ) : a • 1 ∈ (hf.lattice p).hom (hf.lattice (p.1, p.2 - e)) := by
  obtain ⟨g, b, rfl⟩ := exists_frame p
  have h := apply_frame_add hf (a • 1 : Matrix Unit Unit O).bordered_mulVec_surjective g
    (Sum.elim (fun _ => 0) fun _ => (0, -e)) b
  rw [Fintype.card_unique, Nat.cast_one, one_mul] at h
  have left : (fun i : Unit ⊕ Unit => frame g (Sum.elim (fun _ => 0) (fun _ => (0, -e)) i + b)) =
      Sum.elim (fun _ => frame g b) fun _ => ((frame g b).1, (frame g b).2 - e) := by
    funext i
    cases i <;> simp [frame, sub_eq_neg_add]
  have right : (fun i : Unit ⊕ Unit => frame g (Sum.elim (fun _ => 0) (fun _ => (0, -e)) i)) =
      Sum.elim (0 : Unit → PartitionProfile × ℝ) fun _ => (0, -e) := by
    funext i
    cases i <;> simp
  rw [left, right, order, hf.one, ← hf.val_bordered, Sub.box_unit, Sub.box_unit] at h
  refine (Sub.mapSup_le_iff.1 (eq_of_le_of_val_le (Sub.right_le_mapSup ..) ?_).ge).1
  refine h.le.trans ?_
  rw [hf.val_lattice]
  simp [frame, sub_eq_neg_add]

theorem smul_bordered_le [DecidableEq ρ] (hf : IsConvexDegree f) {a : O} {e : ℝ}
    (order : HasOrderGE f a e) (v : Matrix ρ κ O) (p : κ → PartitionProfile × ℝ)
    (q : ρ → PartitionProfile × ℝ) :
    f (a • v).bordered (Sum.elim p q) ≤
      f v.bordered (Sum.elim (fun i => ((p i).1, (p i).2 - e)) q) := by
  rw [← hf.val_bordered, ← hf.val_bordered]
  refine val_mono (Sub.mapSup_le_iff.2 ⟨Sub.mem_box_hom.2 fun i => ?_, Sub.right_le_mapSup ..⟩)
  have h := Sub.mul_mem_hom (Sub.mem_box_hom.1 (Sub.mem_hom_mapSup
    (Sub.box (hf.lattice ∘ fun i => ((p i).1, (p i).2 - e))) v (Sub.box (hf.lattice ∘ q))) i)
    (smul_mem_lattice_hom hf order (p i))
  rw [Matrix.mul_smul, Matrix.mul_one] at h
  exact h

open Label in
theorem fromCols_smul_le (hf : IsConvexDegree f) {a : O} {e : ℝ} (order : HasOrderGE f a e)
    {v : Matrix ρ κ O} (hv : v.mulVec.Surjective) (p : κ → PartitionProfile × ℝ) :
    f (fromCols (a • v) v) (Sum.elim p fun i => ((p i).1, (p i).2 - e)) ≤
      f v p - Fintype.card ρ * e := by
  classical
  let p' : κ → PartitionProfile × ℝ := fun i => ((p i).1, (p i).2 - e)
  have h := vol_fromCols_mul_le hf.toIsLogVolume hv (a • 1 : Matrix κ κ O) p p'
  rw [Matrix.mul_smul, Matrix.mul_one, hf.one] at h
  have h₁ := smul_bordered_le hf order (1 : Matrix κ κ O) p p'
  have h₂ : f (1 : Matrix κ κ O).bordered (Sum.elim p' p') = ∑ i, (p' i).2 := by
    rw [← hf.val_bordered, Sub.mapSup_one, sup_idem, hf.val_box]
  have h₃ : f v p' = f v p + Fintype.card ρ * -e := by
    refine Eq.trans (congrArg _ ?_) (hf.raise hv p (-e))
    funext i
    exact Prod.ext rfl (sub_eq_add_neg ..)
  linarith

open Label in
theorem exists_bordered_le [DecidableEq ρ] (hf : IsConvexDegree f)
    (tail : ∀ g a, pairDegree f (frame g a) 0 ≤ laplace a) {v : Matrix ρ κ O}
    (hv : v.mulVec.Surjective) (p : κ → PartitionProfile × ℝ) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ H : ℝ in Filter.atTop, f v.bordered (Sum.elim p fun _ => (0, -H)) ≤ f v p + ε := by
  classical
  obtain ⟨g, a, rfl⟩ := exists_frames p
  obtain ⟨u, hu⟩ := mulVec_surjective_iff_exists_right_inverse.1 hv
  have bound (H : ℝ) : f v.bordered (Sum.elim (frames g a) fun _ => (0, -H)) ≤
      f v (frames g a) + (∑ i, laplace (-a i)) * Real.exp (-H) := by
    have eq : fromCols v v * fromBlocks (0 : Matrix κ κ O) u (1 : Matrix κ κ O) (0 : Matrix κ ρ O) =
        v.bordered := by
      simp [fromCols_mul_fromBlocks, hu]
    calc _ ≤ f (fromCols v v) (Sum.elim (fun _ => (0, -H)) (frames g a)) := by
          refine hf.vol_le_of_ker_mul_le_ker (fromBlocks 0 u 1 0) ?_
            (eq ▸ v.bordered_mulVec_surjective) v.bordered_mulVec_surjective ?_ rfl
          · simp +contextual [RespectsLabels, Matrix.one_apply]
          · intro x hx
            rwa [mulVec_mulVec, eq] at hx
      _ ≤ _ := fromCols_self_le hf hv _ _
      _ ≤ _ := by
          rw [Finset.sum_mul]
          refine add_le_add_right (Finset.sum_le_sum fun i _ => ?_) _
          have h := pairDegree_frame hf (g i) (0, -H) (a i)
          have height : (frame (g i) (a i)).2 = (a i).2 := rfl
          rw [frame_zero] at h
          rw [frames, h, height, add_sub_cancel_right]
          refine (tail _ _).trans_eq ?_
          simp only [laplace, ← Real.exp_add, Prod.fst_sub, Prod.snd_sub, zero_sub, Prod.fst_neg,
            Prod.snd_neg]
          congr 1
          ring
  have lim := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (∑ i, laplace (-a i))
  rw [mul_zero] at lim
  exact (lim.eventually (ge_mem_nhds pos)).mono fun H h => (bound H).trans (by linarith)

end ExactProducts
