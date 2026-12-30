import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.Hypotheses
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.FiniteSupportCount
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Statements02
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
namespace LocalCongruenceSections
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift (GG EvenUnitaryGroup OddUnitaryIndex EvenUnitaryIndex OddFormMatrix EvenFormMatrix ixE mat mG anisotropicDiagonalElement OddUnitaryBorelRadical oddUnitaryMap emb mH nH uX uG mkU Skew V Ov SemilocalCompletion evO cO cL cP chosenPlaceAbove₂ OddUnitaryIntegralPoints EvenUnitaryIntegralPoints PrincipalCongruenceOddUnitary SemilocalIntegralGL gw LocalOddUnitary LocalEvenUnitary LocalSiegelLevi abA tA semilocalVectorHaarMeasure semilocalAddChar₂ sectionExtendByZero sectionWhittakerIntegral)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {v : V E} {n : ℕ}

theorem mem_integralGL_iff₂ {ι : Type} [Fintype ι] [DecidableEq ι] {g : GL ι (SemilocalCompletion v)} :
    g ∈ SemilocalIntegralGL ι v ↔ ∀ w a b, ‖evO w (g.val a b)‖ ≤ 1 ∧ ‖evO w ((g⁻¹).val a b)‖ ≤ 1 := by
  simp only [SemilocalIntegralGL, Subgroup.mem_iInf, Subgroup.mem_comap, SymplecticTransfer.mem_integralGLSubgroup, SymplecticTransfer.IsIntegralMatrix₃]
  constructor
  · intro h w a b
    have h1 := (h w).1 a b
    have h2 := (h w).2 a b
    rw [← map_inv] at h2
    exact ⟨h1, h2⟩
  · intro h w
    refine ⟨fun a b => (h w a b).1, fun a b => ?_⟩
    rw [← map_inv]; exact (h w a b).2
theorem mem_integralPoints_iff {g : LocalOddUnitary n v} : g ∈ OddUnitaryIntegralPoints n v ↔ ∀ w a b, ‖evO w (mat g a b)‖ ≤ 1 ∧ ‖evO w (mat g⁻¹ a b)‖ ≤ 1 := by
  rw [OddUnitaryIntegralPoints, Subgroup.mem_subgroupOf, mem_integralGL_iff₂]; rfl
theorem norm_natCast_completion_le_one (w : Ov v) (N : ℕ) : ‖(N : Fv E w.1)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ _
section ent
variable {ι : Type} [Fintype ι] (w : Ov v)
theorem ent_mul_le {r s : ℝ} (hs : 0 ≤ r * s) {M M' : Matrix ι ι (SemilocalCompletion v)} (hM : ∀ a b, ‖evO w (M a b)‖ ≤ r)
    (hM' : ∀ a b, ‖evO w (M' a b)‖ ≤ s) (a b) : ‖evO w ((M * M') a b)‖ ≤ r * s := by
  rw [mul_apply, map_sum]
  refine SymplecticTransfer.norm_sum_le_of_le_local _ _ hs fun j _ => ?_
  rw [map_mul, norm_mul]
  by_cases h0 : 0 ≤ r
  · exact mul_le_mul (hM a j) (hM' j b) (norm_nonneg _) h0
  · have : ‖evO w (M a j)‖ < 0 := lt_of_le_of_lt (hM a j) (not_le.1 h0)
    exact absurd this (not_lt.2 (norm_nonneg _))
theorem ent_add_le {r : ℝ} {M M' : Matrix ι ι (SemilocalCompletion v)} (hM : ∀ a b, ‖evO w (M a b)‖ ≤ r)
    (hM' : ∀ a b, ‖evO w (M' a b)‖ ≤ r) (a b) : ‖evO w ((M + M') a b)‖ ≤ r := by
  rw [Matrix.add_apply, map_add]; exact SymplecticTransfer.norm_add_le_of_le_local (hM a b) (hM' a b)
end ent
def CongruenceSubgroupGenerators (n : ℕ) (v : V E) (N : ℕ) : Set (LocalOddUnitary n v) :=
  {g | g ∈ OddUnitaryIntegralPoints n v ∧ ∀ a b w, ‖evO w ((mat g - 1) a b)‖ ≤ ‖(N : Fv E w.1)‖}
theorem mat_mul (g h : LocalOddUnitary n v) : mat (g * h) = mat g * mat h := rfl
theorem mat_one : mat (1 : LocalOddUnitary n v) = 1 := rfl
theorem mat_inv_mul (g : LocalOddUnitary n v) : mat g⁻¹ * mat g = 1 := by rw [← mat_mul, inv_mul_cancel, mat_one]
theorem mat_mul_inv (g : LocalOddUnitary n v) : mat g * mat g⁻¹ = 1 := by rw [← mat_mul, mul_inv_cancel, mat_one]
theorem mem_congruenceSubgroup_iff₅ {N : ℕ} {g : LocalOddUnitary n v} : g ∈ PrincipalCongruenceOddUnitary n v N ↔ g ∈ CongruenceSubgroupGenerators n v N := by
  refine ⟨fun h => ?_, fun h => Subgroup.subset_closure h⟩
  induction h using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => exact ⟨one_mem _, fun a b w => by simp [mat_one]⟩
  | mul x y _ _ hx hy =>
    refine ⟨mul_mem hx.1 hy.1, fun a b w => ?_⟩
    have e : mat (x * y) - 1 = (mat x - 1) * mat y + (mat y - 1) := by
      rw [mat_mul, sub_mul, one_mul]; abel
    rw [e]
    have hy1 : ∀ a b, ‖evO w (mat y a b)‖ ≤ 1 := fun a b => (mem_integralPoints_iff.1 hy.1 w a b).1
    have := ent_mul_le w (by rw [mul_one]; exact norm_nonneg _) (fun a b => hx.2 a b w) hy1
    simp only [mul_one] at this
    exact ent_add_le w this (fun a b => hy.2 a b w) a b
  | inv x _ hx =>
    refine ⟨inv_mem hx.1, fun a b w => ?_⟩
    have e : mat x⁻¹ - 1 = -(mat x⁻¹ * (mat x - 1)) := by
      rw [mul_sub, mat_inv_mul, mul_one]; abel
    rw [e, Matrix.neg_apply, map_neg, norm_neg]
    have hi : ∀ a b, ‖evO w (mat x⁻¹ a b)‖ ≤ 1 := fun a b => (mem_integralPoints_iff.1 hx.1 w a b).2
    have := ent_mul_le w (by rw [one_mul]; exact norm_nonneg _) hi (fun a b => hx.2 a b w)
    simp only [one_mul] at this
    exact this a b
theorem congruence_KN_le_KG (N : ℕ) : PrincipalCongruenceOddUnitary n v N ≤ OddUnitaryIntegralPoints n v := fun g h => (mem_congruenceSubgroup_iff₅.1 h).1
theorem conj_mem_KN_of_mem_KG {N : ℕ} {k j : LocalOddUnitary n v} (hk : k ∈ OddUnitaryIntegralPoints n v) (hj : j ∈ PrincipalCongruenceOddUnitary n v N) : k * j * k⁻¹ ∈ PrincipalCongruenceOddUnitary n v N := by
  rw [mem_congruenceSubgroup_iff₅] at hj ⊢
  refine ⟨mul_mem (mul_mem hk hj.1) (inv_mem hk), fun a b w => ?_⟩
  have e : mat (k * j * k⁻¹) - 1 = mat k * (mat j - 1) * mat k⁻¹ := by
    rw [mat_mul, mat_mul, mul_sub, sub_mul, mul_one, mat_mul_inv]
  rw [e]
  have h1 := ent_mul_le w (by rw [one_mul]; exact norm_nonneg _) (fun a b => (mem_integralPoints_iff.1 hk w a b).1) (fun a b => hj.2 a b w)
  simp only [one_mul] at h1
  have h2 := ent_mul_le w (by rw [mul_one]; exact norm_nonneg _) h1 (fun a b => (mem_integralPoints_iff.1 hk w a b).2)
  simp only [mul_one] at h2
  exact h2 a b

theorem mat_emb (h : LocalEvenUnitary n v) : mat (UnitaryLift.emb h) = fromBlocks (mat h) 0 0 1 := rfl
theorem mat_unipotentSection (x : Fin n → SemilocalCompletion v) : mat (uX x) = fromBlocks (fromBlocks 1 (-(⅟(2 : SemilocalCompletion v) • vecMulVec (star x) x)) 0 1)
    (fromRows (replicateCol Unit (-star x)) 0) (fromCols 0 (replicateRow Unit x)) 1 := rfl
theorem emb_row (h : LocalEvenUnitary n v) (M : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (SemilocalCompletion v)) (b) : (mat (UnitaryLift.emb h) * M) (.inr ()) b = M (.inr ()) b := by
  simp [mat_emb, mul_apply, Fintype.sum_sum_type]
theorem mat_uX_inr_inl_inr (x : Fin n → SemilocalCompletion v) (i) : mat (uX x) (.inr ()) (.inl (.inr i)) = x i := by simp [mat_unipotentSection]
theorem mat_uX_inr_inl_inl (x : Fin n → SemilocalCompletion v) (i) : mat (uX x) (.inr ()) (.inl (.inl i)) = 0 := by simp [mat_unipotentSection]
theorem mat_uX_inr_inr (x : Fin n → SemilocalCompletion v) : mat (uX x) (.inr ()) (.inr ()) = 1 := by simp [mat_unipotentSection]
theorem mat_inv (g : LocalOddUnitary n v) : mat g⁻¹ = UnitaryLift.OddFormMatrix n _ * (mat g)ᴴ * UnitaryLift.OddFormMatrix n _ := by
  have h : mat g * UnitaryLift.OddFormMatrix n _ * (mat g)ᴴ = UnitaryLift.OddFormMatrix n _ := g.2
  have e : mat g * (UnitaryLift.OddFormMatrix n _ * (mat g)ᴴ * UnitaryLift.OddFormMatrix n _) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, UnitaryLift.oddFormMatrix_mul_self]
  calc mat g⁻¹ = mat g⁻¹ * (mat g * (UnitaryLift.OddFormMatrix n _ * (mat g)ᴴ * UnitaryLift.OddFormMatrix n _)) := by rw [e, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, mat_inv_mul, Matrix.one_mul]
theorem norm_evO_SG_le_one (w : Ov v) (a b : OddUnitaryIndex n) : ‖evO w (UnitaryLift.OddFormMatrix n (SemilocalCompletion v) a b)‖ ≤ 1 := by
  rcases a with ((i | i) | u) <;> rcases b with ((j | j) | u') <;>
    simp [UnitaryLift.OddFormMatrix, UnitaryLift.EvenFormMatrix, one_apply] <;> split_ifs <;> simp
theorem mem_KG_of_norm_entries_le_one {g : LocalOddUnitary n v} (h : ∀ w a b, ‖evO w (mat g a b)‖ ≤ 1) : g ∈ OddUnitaryIntegralPoints n v := by
  refine mem_integralPoints_iff.2 fun w a b => ⟨h w a b, ?_⟩
  rw [mat_inv]
  have h1 : ∀ a b, ‖evO w ((mat g)ᴴ a b)‖ ≤ 1 := fun a b => by
    rw [conjTranspose_apply, norm_evO_star]; exact h _ _ _
  have h2 := ent_mul_le w (by norm_num) (norm_evO_SG_le_one w) h1
  have h3 := ent_mul_le w (by norm_num) (fun a b => (h2 a b).trans_eq (one_mul _)) (norm_evO_SG_le_one w)
  exact (h3 a b).trans_eq (one_mul _)
theorem norm_natCast_conjPlace (w : Ov v) (N : ℕ) : ‖(N : Fv E (cO w).1)‖ = ‖(N : Fv E w.1)‖ := by
  have := norm_cL (rfl : cP w.1 = (cO w).1) (N : Fv E w.1)
  rw [map_natCast] at this; exact this
theorem norm_natCast_completion_pos (w : Ov v) {N : ℕ} (hN : N ≠ 0) : 0 < ‖(N : Fv E w.1)‖ :=
  norm_pos_iff.2 (Nat.cast_ne_zero.2 hN)
theorem int_of_small {g : LocalOddUnitary n v} {N : ℕ} (h : ∀ a b w, ‖evO w ((mat g - 1) a b)‖ ≤ ‖(N : Fv E w.1)‖) :
    g ∈ PrincipalCongruenceOddUnitary n v N := by
  refine mem_congruenceSubgroup_iff₅.2 ⟨mem_KG_of_norm_entries_le_one fun w a b => ?_, h⟩
  have e : mat g a b = (mat g - 1) a b + (1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (SemilocalCompletion v)) a b := by simp
  rw [e, map_add]
  refine SymplecticTransfer.norm_add_le_of_le_local ((h a b w).trans (norm_natCast_completion_le_one w N)) ?_
  rw [one_apply]; split_ifs <;> simp
theorem isOpen_congruenceSubgroup₆ {N : ℕ} (hN : N ≠ 0) : IsOpen (PrincipalCongruenceOddUnitary n v N : Set (LocalOddUnitary n v)) := by
  let U : Set (LocalOddUnitary n v) := ⋂ a, ⋂ b, ⋂ w, {g | ‖evO w ((mat g - 1) a b)‖ ≤ ‖(N : Fv E w.1)‖}
  have hU : IsOpen U := isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
    isOpen_iInter_of_finite fun w => by
      have hc : Continuous fun g : LocalOddUnitary n v => evO w ((mat g - 1) a b) := by
        have : Continuous fun g : LocalOddUnitary n v => mat g := Units.continuous_val.comp continuous_subtype_val
        exact (continuous_apply (A := fun w : Ov v => Fv E w.1) w).comp
          (((this.matrix_elem a b).sub continuous_const))
      have := (IsUltrametricDist.isOpen_closedBall (0 : Fv E w.1) (norm_natCast_completion_pos w hN).ne').preimage hc
      simpa [Metric.closedBall, dist_zero_right] using this
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset (hU.mem_nhds ?_) fun g hg => ?_)
  · simp [U, mat_one]
  · simp only [U, Set.mem_iInter, Set.mem_ofPred_eq] at hg
    exact int_of_small hg
theorem uX_mem_KN_of_norm_le {N : ℕ} (hN : N ≠ 0) (h2 : 2 ∣ N) {x : Fin n → SemilocalCompletion v}
    (hx : ∀ i w, ‖evO w (x i)‖ ≤ ‖(N : Fv E w.1)‖) : uX x ∈ PrincipalCongruenceOddUnitary n v N := by
  refine int_of_small fun a b w => ?_
  have hs : ∀ i, ‖evO w (star (x i))‖ ≤ ‖(N : Fv E w.1)‖ := fun i => by
    rw [norm_evO_star, ← norm_natCast_conjPlace w N]; exact hx i _
  have e2 : evO w (⅟(2 : SemilocalCompletion v)) = (2 : Fv E w.1)⁻¹ := by
    have : evO w (⅟(2 : SemilocalCompletion v)) * 2 = 1 := by rw [← map_ofNat (evO w) 2, ← map_mul, invOf_mul_self, map_one]
    exact eq_inv_of_mul_eq_one_left this
  have h20 : (2 : Fv E w.1) ≠ 0 := two_ne_zero
  have hN2 : ‖(N : Fv E w.1)‖ ≤ ‖(2 : Fv E w.1)‖ := by
    obtain ⟨M, rfl⟩ := h2
    rw [Nat.cast_mul, Nat.cast_ofNat, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_natCast_completion_le_one w M)
  have hq : ∀ i j, ‖evO w ((⅟(2 : SemilocalCompletion v) • vecMulVec (star x) x) i j)‖ ≤ ‖(N : Fv E w.1)‖ := fun i j => by
    rw [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, map_mul, map_mul, e2, norm_mul, norm_mul, norm_inv]
    have p2 : 0 < ‖(2 : Fv E w.1)‖ := norm_pos_iff.2 h20
    calc _ ≤ ‖(2 : Fv E w.1)‖⁻¹ * (‖(N : Fv E w.1)‖ * ‖(N : Fv E w.1)‖) := by
          gcongr
          · exact hs i
          · exact hx j w
      _ ≤ ‖(2 : Fv E w.1)‖⁻¹ * (‖(2 : Fv E w.1)‖ * ‖(N : Fv E w.1)‖) := by gcongr
      _ = _ := by field_simp
  rcases a with ((i | i) | u) <;> rcases b with ((j | j) | u') <;>
    simp only [Matrix.sub_apply, mat_unipotentSection, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, one_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ite_false, sub_self,
      sub_zero, Matrix.neg_apply, fromRows_apply_inl, fromRows_apply_inr, fromCols_apply_inl, fromCols_apply_inr,
      replicateCol_apply, replicateRow_apply, Matrix.zero_apply, Pi.neg_apply, Pi.star_apply, map_neg, norm_neg,
      map_zero, norm_zero] <;>
    first
    | exact hq i j
    | exact hs i
    | exact hx j w
    | exact (norm_natCast_completion_pos w hN).le

theorem norm_row_sub_one_le_of_mem_congruenceSubgroup {h : LocalEvenUnitary n v} {g : LocalOddUnitary n v} {N : ℕ} (hk : (UnitaryLift.emb h)⁻¹ * g ∈ PrincipalCongruenceOddUnitary n v N) (b) (w : Ov v) :
    ‖evO w ((mat g - 1) (.inr ()) b)‖ ≤ ‖(N : Fv E w.1)‖ := by
  have := (mem_congruenceSubgroup_iff₅.1 hk).2 (.inr ()) b w
  rwa [Matrix.sub_apply, mat_mul, ← map_inv, emb_row, ← Matrix.sub_apply] at this
theorem norm_le_of_inv_emb_mul_uX_mem_KN {h : LocalEvenUnitary n v} {x : Fin n → SemilocalCompletion v} {N : ℕ} (hk : (UnitaryLift.emb h)⁻¹ * uX x ∈ PrincipalCongruenceOddUnitary n v N) (i w) :
    ‖evO w (x i)‖ ≤ ‖(N : Fv E w.1)‖ := by
  have := norm_row_sub_one_le_of_mem_congruenceSubgroup hk (.inl (.inr i)) w
  rwa [Matrix.sub_apply, mat_uX_inr_inl_inr, one_apply_ne (by simp), sub_zero] at this
theorem norm_le_of_inv_emb_mul_uX_mul_mem_KN {h : LocalEvenUnitary n v} {x : Fin n → SemilocalCompletion v} {g0 : LocalOddUnitary n v} {N : ℕ} (hk : (UnitaryLift.emb h)⁻¹ * (uX x * g0) ∈ PrincipalCongruenceOddUnitary n v N)
    (w : Ov v) {B : ℝ} (hB : ∀ a b, ‖evO w (mat g0⁻¹ a b)‖ ≤ B) (i) : ‖evO w (x i)‖ ≤ B := by
  set k := (UnitaryLift.emb h)⁻¹ * (uX x * g0)
  have e : uX x = UnitaryLift.emb h * (k * g0⁻¹) := by simp [k, mul_assoc]
  have e2 : x i = (mat k * mat g0⁻¹) (.inr ()) (.inl (.inr i)) := by
    rw [← mat_uX_inr_inl_inr x i, e, mat_mul, emb_row, mat_mul]
  have hk1 : ∀ a b, ‖evO w (mat k a b)‖ ≤ 1 := fun a b => (mem_integralPoints_iff.1 (congruence_KN_le_KG N hk) w a b).1
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (.inr ()) (.inr ()))
  rw [e2]
  exact (ent_mul_le w (by rw [one_mul]; exact hB0) hk1 hB _ _).trans_eq (one_mul B)

end LocalCongruenceSections
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
namespace LocalCongruenceSections
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift (GG EvenUnitaryGroup OddUnitaryIndex EvenUnitaryIndex OddFormMatrix EvenFormMatrix ixE mat mG anisotropicDiagonalElement OddUnitaryBorelRadical oddUnitaryMap emb mH nH uX uG mkU Skew V Ov SemilocalCompletion evO cO cL cP chosenPlaceAbove₂ OddUnitaryIntegralPoints EvenUnitaryIntegralPoints PrincipalCongruenceOddUnitary SemilocalIntegralGL gw LocalOddUnitary LocalEvenUnitary LocalSiegelLevi abA tA semilocalVectorHaarMeasure semilocalAddChar₂ sectionExtendByZero sectionWhittakerIntegral)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {v : V E} {n : ℕ}

instance properSpace_localEtale : ProperSpace (SemilocalCompletion v) := inferInstanceAs (ProperSpace ((w : Ov v) → Fv E w.1))
instance borelSpace_localEtale : BorelSpace (SemilocalCompletion v) := ⟨rfl⟩
instance isUltrametricDist_localEtale : IsUltrametricDist (SemilocalCompletion v) := inferInstanceAs (IsUltrametricDist ((w : Ov v) → Fv E w.1))
theorem norm_le_iff_forall_norm_evO_le {x : SemilocalCompletion v} {r : ℝ} (hr : 0 ≤ r) : ‖x‖ ≤ r ↔ ∀ w, ‖evO w x‖ ≤ r :=
  pi_norm_le_iff_of_nonneg (G := fun w : Ov v => Fv E w.1) (x := x) hr
theorem vec_le {x : Fin n → SemilocalCompletion v} {r : ℝ} (hr : 0 ≤ r) : ‖x‖ ≤ r ↔ ∀ i w, ‖evO w (x i)‖ ≤ r := by
  rw [pi_norm_le_iff_of_nonneg hr]; simp only [norm_le_iff_forall_norm_evO_le hr]
def eP (n : ℕ) (v : V E) : (Fin n → SemilocalCompletion v) ≃ₜ ((p : Fin n × Ov v) → Fv E p.2.1) where
  toFun x p := evO p.2 (x p.1)
  invFun y i := fun w => y (i, w)
  left_inv x := rfl
  right_inv y := rfl
  continuous_toFun := continuous_pi fun p =>
    (continuous_apply (A := fun w : Ov v => Fv E w.1) p.2).comp (continuous_apply p.1)
  continuous_invFun := continuous_pi fun i => continuous_pi fun w => continuous_apply (i, w)
def eA (n : ℕ) (v : V E) : (Fin n → SemilocalCompletion v) ≃+ ((p : Fin n × Ov v) → Fv E p.2.1) :=
  { (eP n v).toEquiv with map_add' := fun _ _ => rfl }
def μP (n : ℕ) (v : V E) : Measure ((p : Fin n × Ov v) → Fv E p.2.1) := Measure.pi fun p => SymplecticTransfer.localFieldHaar p.2.1
instance : (μP n v).IsAddHaarMeasure := by unfold μP; infer_instance
def normBox (r : Ov v → ℝ) : Set (Fin n → SemilocalCompletion v) := {x | ∀ i w, ‖evO w (x i)‖ ≤ r w}
theorem preimage_normBox (r : Ov v → ℝ) : (eA n v).symm ⁻¹' normBox r = Set.pi Set.univ fun p => {z | ‖z‖ ≤ r p.2} := by
  ext y
  simp only [normBox, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
  exact ⟨fun h p => h p.1 p.2, fun h i w => h (i, w)⟩
theorem normalizedVolume_isAddHaarMeasure_and_unitBall : (semilocalVectorHaarMeasure n v).IsAddHaarMeasure ∧ semilocalVectorHaarMeasure n v {x | ‖x‖ ≤ 1} = 1 := by
  have hc : IsCompact {x : Fin n → SemilocalCompletion v | ‖x‖ ≤ 1} := by
    simpa [Metric.closedBall, dist_zero_right] using isCompact_closedBall (0 : Fin n → SemilocalCompletion v) 1
  refine SymplecticTransfer.normalizedAddHaar_spec hc le_rfl ?_
  have ho : IsOpen {x : Fin n → SemilocalCompletion v | ‖x‖ ≤ 1} := by
    simpa [Metric.closedBall, dist_zero_right] using IsUltrametricDist.isOpen_closedBall (0 : Fin n → SemilocalCompletion v) one_ne_zero
  rw [ho.interior_eq]; exact ⟨0, by simp⟩
instance volX_haar : (semilocalVectorHaarMeasure n v).IsAddHaarMeasure := normalizedVolume_isAddHaarMeasure_and_unitBall.1
theorem unit_eq_box : {x : Fin n → SemilocalCompletion v | ‖x‖ ≤ 1} = normBox fun _ => 1 := by
  ext x; simp only [Set.mem_ofPred_eq, normBox, vec_le zero_le_one]
theorem map_productMeasure_normBox (r : Ov v → ℝ) : (μP n v).map (eA n v).symm (normBox r) = ∏ p : Fin n × Ov v, SymplecticTransfer.localFieldHaar p.2.1 {z | ‖z‖ ≤ r p.2} := by
  have hm : Measurable (eA n v).symm := (eP n v).symm.continuous.measurable
  rw [Measure.map_apply hm, preimage_normBox, μP, Measure.pi_pi]
  have : normBox r = ⋂ i, ⋂ w, {x : Fin n → SemilocalCompletion v | ‖evO w (x i)‖ ≤ r w} := by ext; simp [normBox]
  rw [this]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun w => (isClosed_le ?_ continuous_const).measurableSet
  exact continuous_norm.comp ((continuous_apply (A := fun w : Ov v => Fv E w.1) w).comp (continuous_apply i))
theorem normalizedVolume_eq_map : semilocalVectorHaarMeasure n v = (μP n v).map (eA n v).symm := by
  have hH : ((μP n v).map (eA n v).symm).IsAddHaarMeasure :=
    (eA n v).symm.isAddHaarMeasure_map _ (eP n v).symm.continuous (eP n v).continuous
  obtain ⟨c, -, hc⟩ := SymplecticTransfer.addHaar_eq_smul (semilocalVectorHaarMeasure n v) ((μP n v).map (eA n v).symm)
  have h1 : (μP n v).map (eA n v).symm (normBox fun _ => 1) = 1 := by
    rw [map_productMeasure_normBox]; exact Finset.prod_eq_one fun p _ => SymplecticTransfer.localVolume_unitBall
  have h2 := normalizedVolume_isAddHaarMeasure_and_unitBall (n := n) (v := v)
  rw [hc, unit_eq_box, Measure.smul_apply, h1] at h2
  have e1 : (c : ENNReal) = 1 := by simpa using h2.2
  have e2 : c = 1 := by exact_mod_cast e1
  rw [hc, e2, one_smul]
theorem localVolume_ball_norm_natCast (w : Ov v) {N : ℕ} (hN : N ≠ 0) : SymplecticTransfer.localFieldHaar w.1 {z : Fv E w.1 | ‖z‖ ≤ ‖(N : Fv E w.1)‖} =
    ENNReal.ofReal ‖(N : Fv E w.1)‖ := by
  obtain ⟨k, hk⟩ := SymplecticTransfer.exists_norm_zpow (Nat.cast_ne_zero.2 hN : (N : Fv E w.1) ≠ 0)
  rw [hk, SymplecticTransfer.localVolume_ball]
theorem normalizedVolume_normBox_natCast {N : ℕ} (hN : N ≠ 0) : semilocalVectorHaarMeasure n v (normBox fun w => ‖(N : Fv E w.1)‖) = ENNReal.ofReal (∏ w : Ov v, ‖(N : Fv E w.1)‖ ^ n) := by
  rw [normalizedVolume_eq_map, map_productMeasure_normBox]
  simp only [localVolume_ball_norm_natCast _ hN]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _), Fintype.prod_prod_type, Finset.prod_comm]
  congr 1
  refine Finset.prod_congr rfl fun w _ => ?_
  show ∏ _i : Fin n, ‖(N : Fv E w.1)‖ = _
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

section chr
variable (χ : UnitaryLift.Psi v)
def chX (y : Fin n → SemilocalCompletion v) : AddChar (Fin n → SemilocalCompletion v) Circle where
  toFun x := ∏ w, χ w (evO w (y ⬝ᵥ star x))
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    simp only [star_add, dotProduct_add, map_add, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]
theorem dotProductChar_apply (y x : Fin n → SemilocalCompletion v) : (chX χ y x : ℂ) = semilocalAddChar₂ χ (y ⬝ᵥ star x) := by
  simp only [chX, AddChar.coe_mk, UnitaryLift.semilocalAddChar₂]
  exact map_prod Circle.coeHom _ _
theorem measurableSet_normBox (r : Ov v → ℝ) : MeasurableSet (normBox (n := n) r) := by
  have : normBox (n := n) r = ⋂ i, ⋂ w, {x : Fin n → SemilocalCompletion v | ‖evO w (x i)‖ ≤ r w} := by ext; simp [normBox]
  rw [this]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun w => (isClosed_le ?_ continuous_const).measurableSet
  exact continuous_norm.comp ((continuous_apply (A := fun w : Ov v => Fv E w.1) w).comp (continuous_apply i))
theorem add_mem_normBox_iff {r : Ov v → ℝ} {z : Fin n → SemilocalCompletion v} (hz : z ∈ normBox r) (x : Fin n → SemilocalCompletion v) : z + x ∈ normBox r ↔ x ∈ normBox r := by
  constructor
  · intro h i w
    have e : x i = (z + x) i + (-z i) := by simp
    rw [e, map_add, map_neg]
    exact SymplecticTransfer.norm_add_le_of_le_local (h i w) (by rw [norm_neg]; exact hz i w)
  · intro h i w
    rw [Pi.add_apply, map_add]; exact SymplecticTransfer.norm_add_le_of_le_local (hz i w) (h i w)
theorem int_char_box {N : ℕ} (hN : N ≠ 0) (y : Fin n → SemilocalCompletion v) :
    ∫ x in normBox (fun w => ‖(N : Fv E w.1)‖), semilocalAddChar₂ χ (y ⬝ᵥ star x) ∂semilocalVectorHaarMeasure n v =
      open Classical in if ∀ x ∈ normBox (fun w => ‖(N : Fv E w.1)‖), semilocalAddChar₂ χ (y ⬝ᵥ star x) = 1 then
        ((∏ w : Ov v, ‖(N : Fv E w.1)‖ ^ n : ℝ) : ℂ) else 0 := by
  split_ifs with h
  · rw [setIntegral_congr_fun (measurableSet_normBox _) (fun x hx => h x hx), setIntegral_const, Measure.real, normalizedVolume_normBox_natCast hN,
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _)]
    simp
  · push Not at h
    obtain ⟨z, hz, hz1⟩ := h
    simp only [← dotProductChar_apply]
    refine SymplecticTransfer.integral_char_zero (semilocalVectorHaarMeasure n v) (chX χ y) (add_mem_normBox_iff hz) fun e => hz1 ?_
    rw [← dotProductChar_apply, e]; rfl
end chr

end LocalCongruenceSections
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
namespace LocalCongruenceSections
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift (GG EvenUnitaryGroup OddUnitaryIndex EvenUnitaryIndex OddFormMatrix EvenFormMatrix ixE mat mG anisotropicDiagonalElement OddUnitaryBorelRadical oddUnitaryMap emb mH nH uX uG mkU Skew V Ov SemilocalCompletion evO cO cL cP chosenPlaceAbove₂ OddUnitaryIntegralPoints EvenUnitaryIntegralPoints PrincipalCongruenceOddUnitary SemilocalIntegralGL gw LocalOddUnitary LocalEvenUnitary LocalSiegelLevi abA tA semilocalVectorHaarMeasure semilocalAddChar₂ sectionExtendByZero sectionWhittakerIntegral)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {v : V E} {n : ℕ}

variable {χ : UnitaryLift.Psi v} {s : ℂ} {f : LocalEvenUnitary n v → UnitaryLift.FnL n v} {N : ℕ}
theorem isWhittaker_of_mem_span (hw : ∀ x, UnitaryLift.WhL χ (f x)) : ∀ W ∈ Submodule.span ℂ (Set.range f), UnitaryLift.WhL χ W := by
  intro W hW
  induction hW using Submodule.span_induction with
  | mem W h => obtain ⟨x, rfl⟩ := h; exact hw x
  | zero => intro u hu a; simp
  | add W W' _ _ h h' => intro u hu a; simp only [Pi.add_apply, h u hu a, h' u hu a, mul_add]
  | smul c W _ h => intro u hu a; simp only [Pi.smul_apply, h u hu a, smul_eq_mul]; ring
theorem sec_span (hs : UnitaryLift.IsSec ⊤ s f) : UnitaryLift.IsSec (Submodule.span ℂ (Set.range f)) s f :=
  ⟨fun x => Submodule.subset_span ⟨x, rfl⟩, hs.2.1, hs.2.2⟩
structure Facts (χ : UnitaryLift.Psi v) (s : ℂ) (f : LocalEvenUnitary n v → UnitaryLift.FnL n v) (N : ℕ) : Prop where
  val : ∀ x, ∀ j ∈ PrincipalCongruenceOddUnitary n v N, sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) f (UnitaryLift.emb x * j) = f x
  zero : ∀ g, (¬ ∃ x, (UnitaryLift.emb x)⁻¹ * g ∈ PrincipalCongruenceOddUnitary n v N) → sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) f g = 0
  lc : ∀ g, IsLocallyConstant (fun x => sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) f (uX x * g)) ∧
    HasCompactSupport fun x => sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) f (uX x * g)
  rinv : ∀ j ∈ PrincipalCongruenceOddUnitary n v N, SymplecticTransfer.rt j (sectionWhittakerIntegral χ (sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) f)) = sectionWhittakerIntegral χ (sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) f)
  eqv : ∀ x ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), ∀ g, sectionWhittakerIntegral χ (sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) f) (x * g) = semilocalAddChar₂ χ (UnitaryLift.whittakerArgument x) * sectionWhittakerIntegral χ (sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) f) g
  mG : ∀ a g, sectionWhittakerIntegral χ (sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) f) (mG a * g) = (abA a : ℂ) ^ (s + 1 + n / 2) *
      ∫ x, sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) f (uX x * g) a * semilocalAddChar₂ χ ((SymplecticTransfer.eA n _ ᵥ* a.val) ⬝ᵥ star x) ∂semilocalVectorHaarMeasure n v
theorem facts_of (hE : UnitaryLift.ExtensionByZeroAll) (hn : 1 ≤ n) (hL : IsWhittakerSectionOfLevel χ s f N) : Facts χ s f N := by
  obtain ⟨cJ, -, -, h, -⟩ := hE E n v χ hn hL.ok (PrincipalCongruenceOddUnitary n v N) (isOpen_congruenceSubgroup₆ hL.ne) (congruence_KN_le_KG N)
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := h (Submodule.span ℂ (Set.range f)) s f (sec_span hL.sec) (isWhittaker_of_mem_span hL.wh) hL.lvl
  exact ⟨h1, h2, h3, h4, h5, h6⟩
theorem ext_right (F : Facts χ s f N) (g : LocalOddUnitary n v) {j : LocalOddUnitary n v} (hj : j ∈ PrincipalCongruenceOddUnitary n v N) :
    sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) f (g * j) = sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) f g := by
  by_cases h : ∃ x, (UnitaryLift.emb x)⁻¹ * g ∈ PrincipalCongruenceOddUnitary n v N
  · obtain ⟨x, hx⟩ := h
    have e1 := F.val x _ (mul_mem hx hj)
    have e2 := F.val x _ hx
    rw [← mul_assoc, mul_inv_cancel_left] at e1
    rw [mul_inv_cancel_left] at e2
    rw [e1, e2]
  · rw [F.zero g h, F.zero]
    rintro ⟨x, hx⟩
    exact h ⟨x, by simpa [mul_assoc] using mul_mem hx (inv_mem hj)⟩
theorem extension_unipotentSection (F : Facts χ s f N) (hN : N ≠ 0) (h2 : 2 ∣ N) (x : Fin n → SemilocalCompletion v) :
    sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) f (uX x) = open Classical in if x ∈ normBox (fun w => ‖(N : Fv E w.1)‖) then f 1 else 0 := by
  split_ifs with hx
  · have := F.val 1 (uX x) (uX_mem_KN_of_norm_le hN h2 hx)
    rwa [map_one, one_mul] at this
  · exact F.zero _ fun ⟨h, hk⟩ => hx fun i w => norm_le_of_inv_emb_mul_uX_mem_KN hk i w
theorem cond_iff (hN : N ≠ 0) (y : Fin n → SemilocalCompletion v) :
    (∀ x ∈ normBox (fun w => ‖(N : Fv E w.1)‖), semilocalAddChar₂ χ (y ⬝ᵥ star x) = 1) ↔
      ∀ x : Fin n → SemilocalCompletion v, ‖x‖ ≤ 1 → semilocalAddChar₂ χ ((N : SemilocalCompletion v) * (y ⬝ᵥ x)) = 1 := by
  constructor
  · intro h x hx
    rw [vec_le zero_le_one] at hx
    have := h (fun i => (N : SemilocalCompletion v) * star (x i)) fun i w => by
      rw [map_mul, map_natCast, norm_mul, norm_evO_star]
      exact mul_le_of_le_one_right (norm_nonneg _) (hx i _)
    convert this using 2
    simp only [dotProduct, Finset.mul_sum, Pi.star_apply, star_mul, star_star, star_natCast]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro h z hz
    let Ni : SemilocalCompletion v := fun w => ((N : Fv E w.1))⁻¹
    have hNi : ((N : SemilocalCompletion v) * Ni) = 1 := funext fun w => mul_inv_cancel₀ (Nat.cast_ne_zero.2 hN : (N : Fv E w.1) ≠ 0)
    have := h (fun i => star (z i) * Ni) ((vec_le zero_le_one).2 fun i w => by
      rw [map_mul, norm_mul, norm_evO_star]
      have e : ‖evO w Ni‖ = ‖(N : Fv E w.1)‖⁻¹ := norm_inv _
      rw [e, ← div_eq_mul_inv, div_le_one (norm_natCast_completion_pos w hN), ← norm_natCast_conjPlace w N]
      exact hz i _)
    convert this using 2
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc y i * star (z i) = y i * star (z i) * ((N : SemilocalCompletion v) * Ni) := by rw [hNi, mul_one]
      _ = _ := by ring
theorem valA (F : Facts χ s f N) (hL : IsWhittakerSectionOfLevel χ s f N) (a : LocalSiegelLevi n v) :
    sectionWhittakerIntegral χ (sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) f) (mG a) = open Classical in
      if ∀ x : Fin n → SemilocalCompletion v, ‖x‖ ≤ 1 → semilocalAddChar₂ χ (N * ((SymplecticTransfer.eA n _ ᵥ* a.val) ⬝ᵥ x)) = 1 then
        ((∏ w : Ov v, ‖(N : Fv E w.1)‖ ^ n : ℝ) : ℂ) * (abA a : ℂ) ^ (s + 1 + n / 2) * f 1 a else 0 := by
  have e := F.mG a 1
  rw [mul_one] at e
  rw [e]
  set y := SymplecticTransfer.eA n _ ᵥ* a.val
  set B := normBox (n := n) (fun w => ‖(N : Fv E w.1)‖)
  have e2 : (fun x => sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) f (uX x * 1) a * semilocalAddChar₂ χ (y ⬝ᵥ star x)) =
      B.indicator (fun x => f 1 a * semilocalAddChar₂ χ (y ⬝ᵥ star x)) := by
    funext x
    rw [mul_one, extension_unipotentSection F hL.ne hL.two]
    by_cases hx : x ∈ B
    · rw [if_pos hx, Set.indicator_of_mem hx]
    · rw [if_neg hx, Set.indicator_of_notMem hx]; simp
  rw [e2, integral_indicator (measurableSet_normBox _), integral_const_mul, int_char_box χ hL.ne, ← cond_iff hL.ne]
  split_ifs <;> ring

theorem localChar_eq_one_of_integral (hL : IsWhittakerSectionOfLevel χ s f N) {z : SemilocalCompletion v} (hz : ∀ w, ‖evO w z‖ ≤ 1) : semilocalAddChar₂ χ z = 1 := by
  unfold UnitaryLift.semilocalAddChar₂
  refine Finset.prod_eq_one fun w _ => ?_
  rw [hL.triv w _ (hz w)]; rfl
theorem mem_KN_of_mem_KG_of_norm_eq_one (hN1 : ∀ w : Ov v, ‖(N : Fv E w.1)‖ = 1) {g : LocalOddUnitary n v} (hg : g ∈ OddUnitaryIntegralPoints n v) : g ∈ PrincipalCongruenceOddUnitary n v N :=
  mem_congruenceSubgroup_iff₅.2 ⟨hg, fun a b w => by
    rw [hN1, Matrix.sub_apply, map_sub, sub_eq_add_neg]
    refine SymplecticTransfer.norm_add_le_of_le_local ((mem_integralPoints_iff.1 hg w a b).1) ?_
    rw [norm_neg, one_apply]; split_ifs <;> simp⟩
theorem spherical_value_eq_one (F : Facts χ s f N) (hL : IsWhittakerSectionOfLevel χ s f N) (hN1 : ∀ w : Ov v, ‖(N : Fv E w.1)‖ = 1)
    (hf : ∀ k ∈ EvenUnitaryIntegralPoints n v, f k 1 = 1) {g : LocalOddUnitary n v} (hg : g ∈ OddUnitaryIntegralPoints n v) : sectionWhittakerIntegral χ (sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) f) g = 1 := by
  have e1 := congrFun (F.rinv g (mem_KN_of_mem_KG_of_norm_eq_one hN1 hg)) 1
  simp only [SymplecticTransfer.rt, one_mul] at e1
  rw [e1, show (1 : LocalOddUnitary n v) = mG 1 by unfold UnitaryLift.mG; rw [map_one, map_one], valA F hL, if_pos]
  · simp [hN1, UnitaryLift.abA, hf 1 (one_mem _)]
  · intro x hx
    refine localChar_eq_one_of_integral hL fun w => ?_
    rw [map_mul, map_natCast, norm_mul, hN1, one_mul, dotProduct, map_sum]
    refine SymplecticTransfer.norm_sum_le_of_le_local _ _ zero_le_one fun i _ => ?_
    rw [map_mul, norm_mul]
    refine mul_le_one₀ ?_ (norm_nonneg _) ((norm_evO_le₂ w _).trans (norm_le_pi_norm x i |>.trans hx))
    simp only [Units.val_one, vecMul_one, SymplecticTransfer.eA]
    split_ifs <;> simp

end LocalCongruenceSections
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
namespace LocalCongruenceSections
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift (GG EvenUnitaryGroup OddUnitaryIndex EvenUnitaryIndex OddFormMatrix EvenFormMatrix ixE mat mG anisotropicDiagonalElement OddUnitaryBorelRadical oddUnitaryMap emb mH nH uX uG mkU Skew V Ov SemilocalCompletion evO cO cL cP chosenPlaceAbove₂ OddUnitaryIntegralPoints EvenUnitaryIntegralPoints PrincipalCongruenceOddUnitary SemilocalIntegralGL gw LocalOddUnitary LocalEvenUnitary LocalSiegelLevi abA tA semilocalVectorHaarMeasure semilocalAddChar₂ sectionExtendByZero sectionWhittakerIntegral)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {v : V E} {n : ℕ}

section det
variable {K : Type} [NormedField K] [IsUltrametricDist K] {m : Type} [Fintype m] [DecidableEq m]
theorem prod_diag_sub {M : Matrix m m K} {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1) (hM : ∀ i j, ‖M i j‖ ≤ r)
    (s : Finset m) : ‖∏ i ∈ s, (1 + M) i i - 1‖ ≤ r := by
  induction s using Finset.induction_on with
  | empty => simp [hr0]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    set P := ∏ i ∈ s, (1 + M) i i
    have hP : ‖P‖ ≤ 1 := by
      have e : P = (P - 1) + 1 := by ring
      rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ih.trans hr) (by simp))
    have e : (1 + M) j j * P - 1 = (P - 1) + M j j * P := by
      simp only [Matrix.add_apply, one_apply_eq]; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih ?_)
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hP).trans (hM j j)
theorem det_one_add_ne {M : Matrix m m K} {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (hM : ∀ i j, ‖M i j‖ ≤ r) :
    (1 + M).det ≠ 0 := by
  have h1 : ∀ i j, ‖(1 + M) i j‖ ≤ 1 := fun i j => by
    rw [Matrix.add_apply]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ((hM i j).trans hr.le))
    rw [one_apply]; split_ifs <;> simp
  have key : ‖(1 + M).det - 1‖ ≤ r := by
    rw [det_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ 1)]
    simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id]
    rw [add_sub_right_comm]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (prod_diag_sub hr0 hr.le hM _) ?_)
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr0 fun σ hσ => ?_
    have hσ1 : σ ≠ 1 := Finset.ne_of_mem_erase hσ
    obtain ⟨i0, hi0⟩ : ∃ i0, σ i0 ≠ i0 := by
      by_contra h; push Not at h; exact hσ1 (Equiv.ext h)
    have hp : ‖∏ i, (1 + M) (σ i) i‖ ≤ r := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0), norm_mul]
      have e : (1 + M) (σ i0) i0 = M (σ i0) i0 := by simp [one_apply_ne hi0]
      rw [e]
      refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hM _ _)
      rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => h1 _ _
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
    · rwa [one_smul]
    · rwa [Units.neg_smul, one_smul, norm_neg]
  intro h0
  rw [h0, zero_sub, norm_neg, norm_one] at key
  linarith
end det

variable {χ : UnitaryLift.Psi v} {s : ℂ} {f : LocalEvenUnitary n v → UnitaryLift.FnL n v} {N : ℕ}
theorem mat_uX_mul_apply_inl_inr (x : Fin n → SemilocalCompletion v) (M : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (SemilocalCompletion v)) (i c) :
    (mat (uX x) * M) (.inl (.inr i)) c = M (.inl (.inr i)) c := by
  simp [mat_unipotentSection, mul_apply, Fintype.sum_sum_type, one_apply]
theorem mat_mul_evenUnitary (x y : LocalEvenUnitary n v) : mat (x * y) = mat x * mat y := rfl
theorem mat_bigCell (a : LocalSiegelLevi n v) (b β : Skew n (SemilocalCompletion v)) : mat (mH a * nH b * UnitaryLift.wH n _ * nH β) =
    fromBlocks (a.val * b.1) (a.val * b.1 * β.1 + a.val) ((a⁻¹).valᴴ) ((a⁻¹).valᴴ * β.1) := by
  rw [mat_mul_evenUnitary, mat_mul_evenUnitary, mat_mul_evenUnitary]
  rw [show mat (mH a) = fromBlocks a.val 0 0 (a⁻¹).valᴴ from rfl, show mat (nH b) = fromBlocks 1 b.1 0 1 from rfl,
    show mat (UnitaryLift.wH n (SemilocalCompletion v)) = fromBlocks 0 1 1 0 from rfl, show mat (nH β) = fromBlocks 1 β.1 0 1 from rfl]
  simp [fromBlocks_multiply, Matrix.mul_assoc]
def OffDiagonalBlock₂ (g : LocalOddUnitary n v) : Matrix (Fin n) (Fin n) (SemilocalCompletion v) := Matrix.of fun i j => mat g (.inl (.inr i)) (.inl (.inl j))
def UpperLeftBlock₅ (k : LocalOddUnitary n v) : Matrix (Fin n) (Fin n) (SemilocalCompletion v) := Matrix.of fun i j => mat k (.inl (.inl i)) (.inl (.inl j))
def LowerLeftBlock₄ (k : LocalOddUnitary n v) : Matrix (Fin n) (Fin n) (SemilocalCompletion v) := Matrix.of fun i j => mat k (.inl (.inr i)) (.inl (.inl j))
theorem offDiagonalBlock_eq_of_bigCell {x : Fin n → SemilocalCompletion v} {g k : LocalOddUnitary n v} {a : LocalSiegelLevi n v} {b β : Skew n (SemilocalCompletion v)}
    (e : uX x * g = UnitaryLift.emb (mH a * nH b * UnitaryLift.wH n _ * nH β) * k) :
    OffDiagonalBlock₂ g = (a⁻¹).valᴴ * (UpperLeftBlock₅ k + β.1 * LowerLeftBlock₄ k) := by
  ext i j
  have e1 : mat g (.inl (.inr i)) (.inl (.inl j)) = (mat (uX x) * mat g) (.inl (.inr i)) (.inl (.inl j)) :=
    (mat_uX_mul_apply_inl_inr x _ i _).symm
  rw [OffDiagonalBlock₂, Matrix.of_apply, e1, ← mat_mul, e, mat_mul, mat_emb, mat_bigCell]
  simp [mul_apply, Fintype.sum_sum_type, UpperLeftBlock₅, LowerLeftBlock₄]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  congr 1
  exact Finset.sum_comm
theorem mW_submatrix_hi_lo (w : Ov v) (g : LocalOddUnitary n v) :
    (mW w g).submatrix (hi n) (lo n) = ((OffDiagonalBlock₂ g).map (evO w)).submatrix Fin.revPerm id := by
  refine Matrix.ext fun i j => ?_
  have h1 : (ixE n).symm (hi n i) = .inl (.inr i.rev) := by rw [Equiv.symm_apply_eq, index_inl_inr_rev_eq_hi]
  have h2 : (ixE n).symm (lo n j) = .inl (.inl j) := by rw [Equiv.symm_apply_eq, index_inl_inl_eq_lo]
  change evO w (mat g ((ixE n).symm (hi n i)) ((ixE n).symm (lo n j))) = _
  rw [h1, h2]; rfl

theorem ex_supp {g : LocalOddUnitary n v} (F : Facts χ s f N) (hg : sectionWhittakerIntegral χ (sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) f) g ≠ 0) :
    ∃ x : Fin n → SemilocalCompletion v, ∃ h : LocalEvenUnitary n v, (UnitaryLift.emb h)⁻¹ * (uX x * g) ∈ PrincipalCongruenceOddUnitary n v N ∧
      sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) f (uX x * g) = f h ∧ f h 1 ≠ 0 := by
  by_contra hc
  push Not at hc
  apply hg
  have h0 : ∀ x, sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) f (uX x * g) 1 = 0 := by
    intro x
    by_cases hx : ∃ h : LocalEvenUnitary n v, (UnitaryLift.emb h)⁻¹ * (uX x * g) ∈ PrincipalCongruenceOddUnitary n v N
    · obtain ⟨h, hh⟩ := hx
      have e := F.val h _ hh
      rw [mul_inv_cancel_left] at e
      exact e ▸ hc x h hh e
    · rw [F.zero _ hx]; rfl
  simp [UnitaryLift.sectionWhittakerIntegral, h0]
theorem F3 (F : Facts χ s f N) (R : ℝ)
    (hsupp : ∀ x, f x ≠ 0 → ∃ (a : LocalSiegelLevi n v) (b β : Skew n (SemilocalCompletion v)), (∀ i j, ‖β.1 i j‖ ≤ R) ∧
      x = mH a * nH b * UnitaryLift.wH n _ * nH β)
    (hR : ∀ w : Ov v, ‖(N : Fv E w.1)‖ * max 1 R < 1) (g : LocalOddUnitary n v) (hg : sectionWhittakerIntegral χ (sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) f) g ≠ 0)
    (w : Ov v) : ((mW w g).submatrix (hi n) (lo n)).det ≠ 0 := by
  obtain ⟨x, h, hk, -, hf⟩ := ex_supp F hg
  obtain ⟨a, b, β, hβ, rfl⟩ := hsupp h fun e => hf (by rw [e]; rfl)
  set k := (UnitaryLift.emb (mH a * nH b * UnitaryLift.wH n _ * nH β))⁻¹ * (uX x * g)
  have ek : uX x * g = UnitaryLift.emb (mH a * nH b * UnitaryLift.wH n _ * nH β) * k := (mul_inv_cancel_left _ _).symm
  rw [mW_submatrix_hi_lo, det_permute, offDiagonalBlock_eq_of_bigCell ek]
  refine mul_ne_zero (by simp) ?_
  rw [Matrix.map_mul, det_mul]
  refine mul_ne_zero ?_ ?_
  · have := RingHom.map_det (evO w) ((a⁻¹).valᴴ)
    rw [RingHom.mapMatrix_apply] at this
    rw [← this]
    refine ((isUnit_det_of_left_inverse (B := (a.val)ᴴ) ?_).map (evO w)).ne_zero
    rw [← conjTranspose_mul, Units.inv_mul, conjTranspose_one]
  · set r := ‖(N : Fv E w.1)‖ * max 1 R
    have hr0 : 0 ≤ r := mul_nonneg (norm_nonneg _) (le_trans zero_le_one (le_max_left _ _))
    have hkN := (mem_congruenceSubgroup_iff₅.1 hk).2
    have e : (UpperLeftBlock₅ k + β.1 * LowerLeftBlock₄ k).map (evO w) = 1 + ((UpperLeftBlock₅ k - 1) + β.1 * LowerLeftBlock₄ k).map (evO w) := by
      simp only [Matrix.map_add _ (map_add (evO w)), Matrix.map_sub _ (map_sub (evO w)),
        Matrix.map_one (evO w) (map_zero _) (map_one _)]
      abel
    rw [e]
    refine det_one_add_ne hr0 (hR w) fun i j => ?_
    rw [Matrix.map_apply, Matrix.add_apply, map_add]
    refine SymplecticTransfer.norm_add_le_of_le_local ?_ ?_
    · have := hkN (.inl (.inl i)) (.inl (.inl j)) w
      rw [Matrix.sub_apply, one_apply] at this
      rw [Matrix.sub_apply, one_apply, UpperLeftBlock₅, Matrix.of_apply]
      simp only [Sum.inl.injEq] at this
      exact this.trans (le_mul_of_one_le_right (norm_nonneg _) (le_max_left _ _))
    · rw [mul_apply, map_sum]
      refine SymplecticTransfer.norm_sum_le_of_le_local _ _ hr0 fun l _ => ?_
      rw [map_mul, norm_mul]
      have h1 := hkN (.inl (.inr l)) (.inl (.inl j)) w
      rw [Matrix.sub_apply, one_apply_ne (by simp), sub_zero] at h1
      have h2 : ‖evO w (β.1 i l)‖ ≤ max 1 R := (norm_evO_le₂ w _).trans ((hβ i l).trans (le_max_right _ _))
      calc _ ≤ max 1 R * ‖(N : Fv E w.1)‖ := mul_le_mul h2 h1 (norm_nonneg _) (le_trans zero_le_one (le_max_left _ _))
        _ = r := mul_comm _ _

end LocalCongruenceSections
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
namespace LocalCongruenceSections
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift (GG EvenUnitaryGroup OddUnitaryIndex EvenUnitaryIndex OddFormMatrix EvenFormMatrix ixE mat mG anisotropicDiagonalElement OddUnitaryBorelRadical oddUnitaryMap emb mH nH uX uG mkU Skew V Ov SemilocalCompletion evO cO cL cP chosenPlaceAbove₂ OddUnitaryIntegralPoints EvenUnitaryIntegralPoints PrincipalCongruenceOddUnitary SemilocalIntegralGL gw LocalOddUnitary LocalEvenUnitary LocalSiegelLevi abA tA semilocalVectorHaarMeasure semilocalAddChar₂ sectionExtendByZero sectionWhittakerIntegral)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {v : V E} {n : ℕ}

section heis
variable {A : Type} [CommRing A] [StarRing A]
theorem mat_unipotentElement (x : Fin n → A) (b h) : mat (uG x b h) = fromBlocks (fromBlocks 1 b 0 1)
    (fromRows (replicateCol Unit (-star x)) 0) (fromCols 0 (replicateRow Unit x)) 1 := rfl
theorem unipotentProduct_hermitian_part {x y : Fin n → A} {b c : Matrix (Fin n) (Fin n) A} (hb : b + bᴴ = -vecMulVec (star x) x)
    (hc : c + cᴴ = -vecMulVec (star y) y) :
    (b + c - vecMulVec (star x) y) + (b + c - vecMulVec (star x) y)ᴴ = -vecMulVec (star (x + y)) (x + y) := by
  have e : (vecMulVec (star x) y)ᴴ = vecMulVec (star y) x := by
    ext i j; simp [vecMulVec_apply, mul_comm]
  rw [conjTranspose_sub, conjTranspose_add, e]
  have e2 : vecMulVec (star (x + y)) (x + y) = vecMulVec (star x) x + vecMulVec (star y) y +
      vecMulVec (star x) y + vecMulVec (star y) x := by
    ext i j; simp [vecMulVec_apply]; ring
  rw [e2]
  calc _ = (b + bᴴ) + (c + cᴴ) - vecMulVec (star x) y - vecMulVec (star y) x := by abel
    _ = _ := by rw [hb, hc]; abel
theorem unipotentElement_mul (x y : Fin n → A) (b c hb hc) :
    uG x b hb * uG y c hc = uG (x + y) (b + c - vecMulVec (star x) y) (unipotentProduct_hermitian_part hb hc) := by
  refine Subtype.ext (Units.ext ?_)
  change mat (uG x b hb) * mat (uG y c hc) = mat (uG (x + y) _ _)
  rw [mat_unipotentElement, mat_unipotentElement, mat_unipotentElement]
  ext ((i | i) | u) ((j | j) | u') <;>
    (simp [mul_apply, Fintype.sum_sum_type, one_apply, vecMulVec_apply]; try ring)
theorem unipotentElement_congr {x : Fin n → A} {b b' hb hb'} (e : b = b') : uG x b hb = uG x b' hb' := by subst e; rfl
theorem emb_siegelUnipotent (d : Skew n A) : UnitaryLift.emb (nH d) = uG 0 d.1 (by have h : d.1ᴴ = -d.1 := d.2; simp [h]) := by
  refine Subtype.ext (Units.ext ?_)
  change fromBlocks (fromBlocks 1 d.1 0 1) 0 0 1 = mat (uG _ _ _)
  rw [mat_unipotentElement]; ext ((i | i) | u) ((j | j) | u') <;> simp
variable [Invertible (2 : A)]
theorem star_half : star (⅟(2 : A)) = ⅟2 := by
  have := congrArg star (invOf_mul_self (2 : A))
  rw [star_mul', star_one, star_ofNat] at this
  exact (invOf_eq_left_inv this).symm
theorem hermitian_part_neg_half_vecMulVec (x : Fin n → A) : -(⅟(2 : A) • vecMulVec (star x) x) + (-(⅟(2 : A) • vecMulVec (star x) x))ᴴ =
    -vecMulVec (star x) x := by
  ext i j
  simp only [Matrix.add_apply, conjTranspose_apply, Matrix.neg_apply, vecMulVec_apply, Pi.star_apply,
    Matrix.smul_apply, smul_eq_mul, star_neg, star_mul', star_star, star_half]
  have := invOf_two_add_invOf_two (R := A)
  linear_combination (-(star (x i) * x j)) * this
theorem unipotentSection_eq (x : Fin n → A) : uX x = uG x (-(⅟(2 : A) • vecMulVec (star x) x)) (hermitian_part_neg_half_vecMulVec x) := rfl
def dH (x y : Fin n → A) : Skew n A := ⟨⅟(2 : A) • (vecMulVec (star x) y - vecMulVec (star y) x), by
  have e := star_half (A := A)
  show (⅟(2 : A) • (vecMulVec (star x) y - vecMulVec (star y) x))ᴴ = -(⅟(2 : A) • (vecMulVec (star x) y - vecMulVec (star y) x))
  ext i j; simp [vecMulVec_apply, e]; ring⟩
theorem unipotentSection_add (x y : Fin n → A) : uX (x + y) = UnitaryLift.emb (nH (dH x y)) * (uX x * uX y) := by
  rw [emb_siegelUnipotent, unipotentSection_eq, unipotentSection_eq, unipotentSection_eq, unipotentElement_mul, unipotentElement_mul]
  refine Subtype.ext (Units.ext ?_)
  change mat (uG _ _ _) = mat (uG _ _ _)
  rw [mat_unipotentElement, mat_unipotentElement, zero_add]
  congr 2
  have := invOf_two_add_invOf_two (R := A)
  ext i j
  simp [dH, vecMulVec_apply]
  linear_combination (-(star (x i) * y j)) * this
end heis

instance continuousStar_localEtale : ContinuousStar (SemilocalCompletion v) :=
  ⟨continuous_pi fun w => (DefiniteUnitaryGroup.continuous_localConj (UnitaryLift.cA E) (AutomorphyLiftingStatement.cPl_cPl w.1)).comp
    (continuous_apply (A := fun w : Ov v => Fv E w.1) (cO w))⟩
theorem continuous_mat_unipotentSection : Continuous fun y : Fin n → SemilocalCompletion v => mat (uX y) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  rcases a with ((i | i) | u) <;> rcases b with ((j | j) | u') <;> simp [mat_unipotentSection, one_apply] <;> fun_prop
theorem unipotentSection_zero : uX (0 : Fin n → SemilocalCompletion v) = 1 := by
  refine Subtype.ext (Units.ext ?_)
  change mat (uX 0) = 1
  rw [mat_unipotentSection]; ext ((i | i) | u) ((j | j) | u') <;> simp [one_apply]
theorem uX_mul_uX_neg (y : Fin n → SemilocalCompletion v) : uX y * uX (-y) = 1 := by
  have := unipotentSection_add y (-y)
  rw [add_neg_cancel, unipotentSection_zero] at this
  have e : dH y (-y) = 0 := by ext i j; simp [dH]
  have e2 : nH (0 : Skew n (SemilocalCompletion v)) = 1 := Subtype.ext (Units.ext (by
    change fromBlocks 1 (0 : Skew n (SemilocalCompletion v)).1 0 1 = 1; simp))
  rw [e, e2, map_one, one_mul] at this
  exact this.symm
theorem continuous_unipotentSection : Continuous fun y : Fin n → SemilocalCompletion v => uX y := by
  refine continuous_induced_rng.2 (Units.continuous_iff.2 ⟨continuous_mat_unipotentSection, ?_⟩)
  have e : ∀ y : Fin n → SemilocalCompletion v, Units.val ((uX y).1⁻¹) = mat (uX (-y)) := by
    intro y
    have : (uX y)⁻¹ = uX (-y) := inv_eq_of_mul_eq_one_right (uX_mul_uX_neg y)
    rw [← this]; rfl
  exact (continuous_mat_unipotentSection.comp continuous_neg).congr fun y => (e y).symm
theorem exists_nhds_conj_mem_congruenceSubgroup {N : ℕ} (hN : N ≠ 0) (g : LocalOddUnitary n v) : ∃ U ∈ nhds (0 : Fin n → SemilocalCompletion v), ∀ y ∈ U, g⁻¹ * uX y * g ∈ PrincipalCongruenceOddUnitary n v N := by
  have hc : Continuous fun y : Fin n → SemilocalCompletion v => g⁻¹ * uX y * g := (continuous_const.mul continuous_unipotentSection).mul continuous_const
  refine ⟨_, hc.continuousAt.preimage_mem_nhds ((isOpen_congruenceSubgroup₆ hN).mem_nhds ?_), fun y hy => hy⟩
  simp [unipotentSection_zero, one_mem]
variable {χ : UnitaryLift.Psi v} {s : ℂ} {f : LocalEvenUnitary n v → UnitaryLift.FnL n v} {N : ℕ}
theorem section_siegelUnipotent_mul (hs : UnitaryLift.IsSec ⊤ s f) (d : Skew n (SemilocalCompletion v)) (x : LocalEvenUnitary n v) : f (nH d * x) = f x := by
  have := hs.2.1 1 d x
  rw [map_one, one_mul] at this
  rw [this]
  simp [UnitaryLift.abA]
theorem extension_siegelUnipotent_mul (F : Facts χ s f N) (hs : UnitaryLift.IsSec ⊤ s f) (d : Skew n (SemilocalCompletion v)) (g : LocalOddUnitary n v) :
    sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) f (UnitaryLift.emb (nH d) * g) = sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) f g := by
  by_cases h : ∃ x, (UnitaryLift.emb x)⁻¹ * g ∈ PrincipalCongruenceOddUnitary n v N
  · obtain ⟨x, hx⟩ := h
    have e1 := F.val (nH d * x) _ hx
    have e2 := F.val x _ hx
    rw [map_mul, mul_assoc, mul_inv_cancel_left] at e1
    rw [mul_inv_cancel_left] at e2
    rw [e1, e2, section_siegelUnipotent_mul hs]
  · rw [F.zero g h, F.zero]
    rintro ⟨x, hx⟩
    exact h ⟨(nH d)⁻¹ * x, by simpa [mul_assoc] using hx⟩
theorem ext_shift (F : Facts χ s f N) (hs : UnitaryLift.IsSec ⊤ s f) {g : LocalOddUnitary n v} {y : Fin n → SemilocalCompletion v}
    (hy : g⁻¹ * uX y * g ∈ PrincipalCongruenceOddUnitary n v N) (x : Fin n → SemilocalCompletion v) :
    sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) f (uX (x + y) * g) = sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) f (uX x * g) := by
  have e : uX (x + y) * g = UnitaryLift.emb (nH (dH x y)) * (uX x * g) * (g⁻¹ * uX y * g) := by
    rw [unipotentSection_add]; group
  rw [e, ext_right F _ hy, extension_siegelUnipotent_mul F hs]

end LocalCongruenceSections
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
namespace LocalCongruenceSections
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift (GG EvenUnitaryGroup OddUnitaryIndex EvenUnitaryIndex OddFormMatrix EvenFormMatrix ixE mat mG anisotropicDiagonalElement OddUnitaryBorelRadical oddUnitaryMap emb mH nH uX uG mkU Skew V Ov SemilocalCompletion evO cO cL cP chosenPlaceAbove₂ OddUnitaryIntegralPoints EvenUnitaryIntegralPoints PrincipalCongruenceOddUnitary SemilocalIntegralGL gw LocalOddUnitary LocalEvenUnitary LocalSiegelLevi abA tA semilocalVectorHaarMeasure semilocalAddChar₂ sectionExtendByZero sectionWhittakerIntegral)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {v : V E} {n : ℕ}

variable {χ : UnitaryLift.Psi v}
theorem norm_localChar (z : SemilocalCompletion v) : ‖semilocalAddChar₂ χ z‖ = 1 := by
  unfold UnitaryLift.semilocalAddChar₂; rw [norm_prod]; exact Finset.prod_eq_one fun w _ => Circle.norm_coe _
theorem cont_psi (hok : UnitaryLift.IsUnramifiedAdditiveDatum χ) : Continuous fun x : Fin n → SemilocalCompletion v => (semilocalAddChar₂ χ (UnitaryLift.whittakerArgument (uX x)))⁻¹ := by
  refine Continuous.inv₀ ?_ fun x h => by simpa [h] using norm_localChar (χ := χ) (UnitaryLift.whittakerArgument (uX x))
  have ha : Continuous fun x : Fin n → SemilocalCompletion v => UnitaryLift.whittakerArgument (uX x) := by
    simp only [superdiagSum_eq_sum_lo]
    exact continuous_finsetSum _ fun i _ => (Units.continuous_val.comp (continuous_reindexGL₈.comp continuous_unipotentSection)).matrix_elem _ _
  unfold UnitaryLift.semilocalAddChar₂
  exact continuous_finsetProd _ fun w _ => continuous_subtype_val.comp ((hok.cont w).comp
    ((continuous_apply (A := fun w : Ov v => Fv E w.1) w).comp ha))
theorem box_cpt (B : ℝ) (hB : 0 ≤ B) : IsCompact (normBox (n := n) (fun _ : Ov v => B)) := by
  have : normBox (n := n) (fun _ : Ov v => B) = Metric.closedBall 0 B := by
    ext x; simp only [normBox, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right, vec_le hB]
  rw [this]; exact isCompact_closedBall _ _
theorem continuous_whittakerIntegral_param (hE : UnitaryLift.ExtensionByZeroAll) (hn : 1 ≤ n) (σ : ℝ → ℂ) (f : ℝ → LocalEvenUnitary n v → UnitaryLift.FnL n v) (N : ℕ)
    (hL : ∀ τ, IsWhittakerSectionOfLevel χ (σ τ) (f τ) N) (hc : ∀ x a, Continuous fun τ => f τ x a) (g : LocalOddUnitary n v) :
    Continuous fun τ => sectionWhittakerIntegral χ (sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) (f τ)) g := by
  have F := fun τ => facts_of hE hn (hL τ)
  have hN := (hL 0).ne
  obtain ⟨U, hU, hUK⟩ := exists_nhds_conj_mem_congruenceSubgroup hN g
  set Φ : ℝ → (Fin n → SemilocalCompletion v) → ℂ := fun τ x => sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) (f τ) (uX x * g) 1 with hΦ
  have hshift : ∀ τ x, ∀ y ∈ U, Φ τ (x + y) = Φ τ x := fun τ x y hy => by
    simp only [Φ, ext_shift (F τ) (hL τ).sec (hUK y hy)]
  set Bg : ℝ := ∑ a, ∑ b, ‖mat g⁻¹ a b‖
  have hBg : ∀ w a b, ‖evO w (mat g⁻¹ a b)‖ ≤ Bg := fun w a b => (norm_evO_le₂ w _).trans (by
    refine le_trans ?_ (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => norm_nonneg _) (Finset.mem_univ a))
    exact Finset.single_le_sum (fun b _ => norm_nonneg (mat g⁻¹ a b)) (Finset.mem_univ b))
  have hB0 : 0 ≤ Bg := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => norm_nonneg _
  have hsupp : ∀ τ x, Φ τ x ≠ 0 → x ∈ normBox (fun _ => Bg) := by
    intro τ x hx i w
    by_contra hc'
    apply hx
    have : ¬ ∃ h, (UnitaryLift.emb h)⁻¹ * (uX x * g) ∈ PrincipalCongruenceOddUnitary n v N := fun ⟨h, hk⟩ => hc' (norm_le_of_inv_emb_mul_uX_mul_mem_KN hk w (hBg w) i)
    simp [Φ, (F τ).zero _ this]
  obtain ⟨t, -, ht⟩ := (box_cpt (n := n) (v := v) Bg hB0).elim_nhds_subcover (fun x => (fun z => z - x) ⁻¹' U)
    (fun x _ => (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds (by simpa using hU))
  have hval : ∀ τ x, x ∈ normBox (fun _ => Bg) → ∃ c ∈ t, Φ τ x = Φ τ c := by
    intro τ x hx
    obtain ⟨c, hct, hcU⟩ := Set.mem_iUnion₂.1 (ht hx)
    refine ⟨c, hct, ?_⟩
    have := hshift τ c (x - c) hcU
    rwa [add_sub_cancel] at this
  have hcont : ∀ x, Continuous fun τ => Φ τ x := fun x => by
    simp only [Φ, UnitaryLift.sectionExtendByZero]
    split_ifs with h
    · exact hc _ 1
    · exact continuous_const
  have hlc : ∀ τ, Continuous (Φ τ) := fun τ => continuous_iff_continuousAt.2 fun x =>
    (continuousAt_const (y := Φ τ x)).congr (by
      have : (fun z => z - x) ⁻¹' U ∈ nhds x :=
        (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds (by simpa using hU)
      filter_upwards [this] with z hz
      have := hshift τ x (z - x) hz
      rw [add_sub_cancel] at this
      exact this.symm)
  rw [continuous_iff_continuousAt]
  intro τ0
  set M : ℝ := ∑ c ∈ t, ‖Φ τ0 c‖ + 1
  have hev : ∀ᶠ τ in nhds τ0, ∑ c ∈ t, ‖Φ τ c‖ < M :=
    (continuous_finsetSum _ fun c _ => (hcont c).norm).continuousAt.eventually_lt continuousAt_const (by simp [M])
  refine continuousAt_of_dominated (bound := (normBox (fun _ => Bg)).indicator fun _ => M) ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun τ => ((hlc τ).mul (cont_psi (hL τ).ok)).aestronglyMeasurable
  · filter_upwards [hev] with τ hτ
    refine Filter.Eventually.of_forall fun x => ?_
    change ‖Φ τ x * _‖ ≤ _
    rw [norm_mul, norm_inv, norm_localChar, inv_one, mul_one]
    by_cases h0 : Φ τ x = 0
    · rw [h0, norm_zero]; exact Set.indicator_nonneg (fun _ _ => by positivity) _
    · have hx := hsupp τ x h0
      obtain ⟨c, hc, e⟩ := hval τ x hx
      rw [Set.indicator_of_mem hx, e]
      exact (Finset.single_le_sum (fun c _ => norm_nonneg (Φ τ c)) hc).trans hτ.le
  · exact (integrableOn_const (box_cpt Bg hB0).measure_lt_top.ne).integrable_indicator (measurableSet_normBox _)
  · exact Filter.Eventually.of_forall fun x => ((hcont x).mul continuous_const).continuousAt

end LocalCongruenceSections
end UnitaryConverseTheorem
end
end
