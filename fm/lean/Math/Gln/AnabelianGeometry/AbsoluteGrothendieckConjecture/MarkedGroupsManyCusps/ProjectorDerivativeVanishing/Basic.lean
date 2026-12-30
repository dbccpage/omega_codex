import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.Minors.Main

namespace AbsoluteGrothendieck.MagnusFoxCusps.ProjectorDerivativeVanishing

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.D AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.SenOperatorDepthTwo.K AbsoluteGrothendieck.MagnusFoxCusps
  MvPowerSeries Matrix Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem ab_index_ne_cusp_index {g m : ℕ} (i : Fin (g * 2)) (c : Fin m) : (ab m i : Fin (g * 2 + m)) ≠ cu g c := by
  intro h
  rw [Fin.ext_iff] at h
  simp only [ab, cu, Fin.val_castAdd, Fin.val_natAdd] at h
  have := i.2
  omega

def handleVarEmbedding {g : ℕ} (m : ℕ) : Fin (g * 2) ↪ Fin (g * 2 + m) :=
  ⟨fun i => ab m i, fun i j h => by
    rw [Fin.ext_iff] at h
    simp only [ab, Fin.val_castAdd] at h
    exact Fin.ext h⟩

theorem handleVarEmbedding_apply {g m : ℕ} (i : Fin (g * 2)) : handleVarEmbedding m i = ab m i := rfl

theorem zeroCuspCoords_handle {g m : ℕ} (z : Fin (g * 2 + m) → ℂ_[p]) (i : Fin (g * 2)) :
    zeroCuspCoords p z (ab m i) = z (ab m i) := by
  simp [zeroCuspCoords]

theorem cut0_apply_cusp_index {g m : ℕ} (z : Fin (g * 2 + m) → ℂ_[p]) (c : Fin m) :
    zeroCuspCoords p z (cu g c) = 0 := by
  simp [zeroCuspCoords]

theorem zeroCuspCoords_idem {g m : ℕ} (z : Fin (g * 2 + m) → ℂ_[p]) : zeroCuspCoords p (zeroCuspCoords p z) = zeroCuspCoords p z := by
  funext j
  induction j using Fin.addCases with
  | left i => exact zeroCuspCoords_handle p _ i
  | right c => rw [cut0_apply_cusp_index, cut0_apply_cusp_index]

theorem zeroCuspCoords_tors {g m k : ℕ} {z : Fin (g * 2 + m) → ℂ_[p]} (hz : isLevelTorsionPoint p k z) :
    isLevelTorsionPoint p k (zeroCuspCoords p z) := by
  intro j
  induction j using Fin.addCases with
  | left i => rw [zeroCuspCoords_handle]; exact hz _
  | right c => rw [cut0_apply_cusp_index]; simp

theorem zeroCuspCoords_zero {g m : ℕ} : zeroCuspCoords p (0 : Fin (g * 2 + m) → ℂ_[p]) = 0 := by
  funext j
  induction j using Fin.addCases with
  | left i => rw [zeroCuspCoords_handle]
  | right c => rw [cut0_apply_cusp_index]; rfl

theorem isLevelTorsionPoint_zero₂ {h k : ℕ} : isLevelTorsionPoint p k (0 : Fin h → ℂ_[p]) := fun _ => by simp

theorem apply_cusp_index_eq_zero_of_cut0_eq {g m : ℕ} {z : Fin (g * 2 + m) → ℂ_[p]} (hz : zeroCuspCoords p z = z) (c : Fin m) :
    z (cu g c) = 0 := by
  rw [← hz, cut0_apply_cusp_index]

def extendTorsionPoint {g : ℕ} (m : ℕ) (ζ : Fin (g * 2) → ℂ_[p]) : Fin (g * 2 + m) → ℂ_[p] :=
  Fin.append (fun i => ζ i - 1) fun _ => 0

theorem extendTorsionPoint_ab {g m : ℕ} (ζ : Fin (g * 2) → ℂ_[p]) (i : Fin (g * 2)) :
    extendTorsionPoint p m ζ (ab m i) = ζ i - 1 := by
  simp [extendTorsionPoint]

theorem extendTorsionPoint_cut {g m : ℕ} (ζ : Fin (g * 2) → ℂ_[p]) : zeroCuspCoords p (extendTorsionPoint p m ζ) = extendTorsionPoint p m ζ := by
  funext j
  induction j using Fin.addCases with
  | left i => exact zeroCuspCoords_handle p _ i
  | right c => rw [cut0_apply_cusp_index]; simp [extendTorsionPoint]

theorem extendTorsionPoint_tors {g m k : ℕ} {ζ : Fin (g * 2) → ℂ_[p]} (hζ : ∀ l, ζ l ^ (p ^ k) = 1) :
    isLevelTorsionPoint p k (extendTorsionPoint p m ζ) := by
  intro j
  induction j using Fin.addCases with
  | left i => rw [extendTorsionPoint_ab, add_sub_cancel]; exact hζ i
  | right c => simp [extendTorsionPoint]

theorem prod_one_add_pow_eq_prod_handle_of_zeroCuspCoords {g m k : ℕ} {z : Fin (g * 2 + m) → ℂ_[p]} (hz : zeroCuspCoords p z = z)
    (a : Fin (g * 2 + m) → ZMod (p ^ k)) :
    ∏ l, (1 + z l) ^ (a l).val = ∏ i : Fin (g * 2), (1 + z (ab m i)) ^ (a (ab m i)).val := by
  rw [Fin.prod_univ_add]
  have h1 : ∀ c : Fin m, (1 + z (Fin.natAdd (g * 2) c)) ^ (a (Fin.natAdd (g * 2) c)).val = 1 :=
    fun c => by
      have := apply_cusp_index_eq_zero_of_cut0_eq p hz c
      simp only [cu] at this
      rw [this, add_zero, one_pow]
  rw [Finset.prod_congr rfl fun c _ => h1 c, Finset.prod_const_one, mul_one]

def handleExponents {g m k : ℕ} (a : Fin (g * 2 + m) → ZMod (p ^ k)) : Fin (g * 2) → ZMod (p ^ k) :=
  fun i => a (ab m i)

def cuspExponentFiberSum {g m k : ℕ} (y : (Fin (g * 2 + m) → ZMod (p ^ k)) → ℂ_[p]) (b : Fin (g * 2) → ZMod (p ^ k)) :
    ℂ_[p] :=
  ∑ a ∈ Finset.univ.filter (fun a => handleExponents p a = b), y a

theorem cuspExponentFiberSum_sum {g m k : ℕ} (y : (Fin (g * 2 + m) → ZMod (p ^ k)) → ℂ_[p]) :
    ∑ b, cuspExponentFiberSum p y b = ∑ a, y a :=
  Finset.sum_fiberwise _ _ _

theorem cuspExponentFiberSum_ev {g m k : ℕ} (y : (Fin (g * 2 + m) → ZMod (p ^ k)) → ℂ_[p])
    (w : Fin (g * 2) → ℂ_[p]) :
    ∑ a, y a * ∏ i, w i ^ (a (ab m i)).val = ∑ b, cuspExponentFiberSum p y b * ∏ i, w i ^ (b i).val := by
  rw [← Finset.sum_fiberwise Finset.univ (handleExponents p) (fun a => y a * ∏ i, w i ^ (a (ab m i)).val)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [cuspExponentFiberSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_filter] at ha
  rw [← ha.2]
  rfl

theorem cuspExponentFiberSum_le {g m k : ℕ} (y : (Fin (g * 2 + m) → ZMod (p ^ k)) → ℂ_[p]) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ a, ‖y a‖ ≤ B) (b : Fin (g * 2) → ZMod (p ^ k)) : ‖cuspExponentFiberSum p y b‖ ≤ B :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB fun a _ => h a

theorem sgn_ab {g m : ℕ} (J' : Finset (Fin (g * 2))) (i : Fin (g * 2)) :
    (insertionSign (J'.map (handleVarEmbedding m)) (ab m i) : ℂ_[p]) = insertionSign J' i := by
  unfold insertionSign
  rw [Finset.filter_map, Finset.card_map]
  congr 2

theorem delta_col {K : Type} [Field K] {R : ℕ} (g : ℕ) (B0 B1 : Matrix (Fin R) (Fin R) K)
    (j0 : Fin R) (hrk : R - g ≤ Module.finrank K (LinearMap.ker (Matrix.toLin' B0)))
    (h0 : B0 *ᵥ Pi.single j0 1 = 0) (h1 : B1 *ᵥ Pi.single j0 1 = 0)
    (I J : Finset (Fin R)) (hI : I.card = g + 1) (hJ : J.card = g + 1) (hj : j0 ∈ J) :
    minorEpsCoeff (g + 1) B0 B1 I J = 0 := by
  classical
  have hJ' : (J.erase j0).card = g := by rw [Finset.card_erase_of_mem hj, hJ]; rfl
  have key := (firstOrder_minor_identity_of_ker_rank K R g B0 B1 (Pi.single j0 1) 0 hrk h0
    (by rw [Matrix.mulVec_zero, zero_add, h1]) I (J.erase j0) hI hJ').1
  rw [Finset.sum_eq_single j0] at key
  · rw [Finset.insert_erase hj, Pi.single_eq_same, mul_one] at key
    have hs : (insertionSign (J.erase j0) j0 : K) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    exact (mul_eq_zero.1 key).resolve_left hs
  · intro j _ hj
    rw [Pi.single_apply, if_neg hj]
    ring
  · intro h
    exact absurd (Finset.mem_compl.2 (by simp)) h

end

end AbsoluteGrothendieck.MagnusFoxCusps.ProjectorDerivativeVanishing
