import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ShortVariables.Statement
import Gln.AbcConjecture.Foundations.Preliminaries.Filtrations.Centering

open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)

namespace Sh
variable {A : Arith}
theorem clip_eq_self_of_within {L : Type} [RkLat L] {x : Fil L} {R : ℝ≥0} (h : x.Within R) : x.clip R = x := Fil.ext (funext fun a => by
  rw [Fil.step_clip_eq_ite]; split_ifs with u v
  exacts [(h.1 a u).symm, rfl, (h.2 a (not_le.1 v)).symm])
theorem red_lip (q : Nat.Primes) (x y : A.M.F) : dist (A.reduceFiltration q x) (A.reduceFiltration q y) ≤ dist x y :=
  ((Fil.mapVal_lip (A.red q) (A.reduction_length q) (A.red_top_unit q)).dist_le_mul x y).trans_eq (one_mul _)
theorem inner_le_inner_reduction (q : Nat.Primes) (x y : A.M.F) : ip x y ≤ ip (A.reduceFiltration q x) (A.reduceFiltration q y) := (Fil.inner_le_mapVal _ _ _ x y).1
theorem red_nrm (q : Nat.Primes) (x : A.M.F) : nrm (A.reduceFiltration q x) = nrm x := (Fil.inner_le_mapVal _ _ _ x x).2
theorem red_g (q : Nat.Primes) (g : Ren) (x : A.M.F) : A.reduceFiltration q (g • x) = g • A.reduceFiltration q x := Fil.ext (funext fun _ => A.red_act q g Unit _)
theorem red_on (q : Nat.Primes) {I} {x : A.M.F} (h : LivesOn I x) : LivesOn I (A.reduceFiltration q x) := fun g I' a b => by rw [← red_g, h g I' a b]
theorem red_smul (q : Nat.Primes) (c : ℝ≥0) (x : A.M.F) : A.reduceFiltration q (c • x) = c • A.reduceFiltration q x := Fil.mapVal_smul _ _ _ c x
theorem reduction_center (q : Nat.Primes) (x : A.M.F) : A.reduceFiltration q x.ctr = (A.reduceFiltration q x).ctr := by
  have : (A.reduceFiltration q x).mean = x.mean := by rw [Fil.mean, Fil.mean, Arith.reduceFiltration, Fil.law_mapVal]
  rw [Fil.ctr, Fil.ctr, this]; rfl
section
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K}
theorem dist_center_le_of_mean_eq_zero (x : W.M.F) {z : W.M.F} (h : z.mean = 0) : dist x.ctr z ≤ dist x z := by
  have := Fil.dist_centered_le₂ (L := W.M.Sub Unit) W.mass x z
  rwa [show z.ctr = z by rw [Fil.ctr, h, neg_zero, Fil.addConst_zero]] at this
theorem lipschitz_dist_projLivesOn_le (I : Finset Name) (x y : W.M.F) : dist (projLivesOn I x) (projLivesOn I y) ≤ dist x y :=
  ((Hadamard.proj_lip ((cone_livesOn I).1.cconv (cone_livesOn I).2)).dist_le_mul x y).trans_eq (one_mul _)
theorem blk_le {I I₁ σ J} (h : CopiesOf I I₁ σ J) {u : W.M.F} (hu : LivesOn (I ∪ I₁) u) {N : ℕ} (hN : 0 < N) :
    dist (sN (fun i => σ i • u) N) (projLivesOn I u) ≤ nrm u / √N := by
  have := Real.sqrt_le_sqrt (mean_blk h hu hN)
  rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (nrm_nonneg _)] at this
theorem boxSum_smul_eq (u : ℕ → W.M.F) (c : ℝ≥0) (N : ℕ) : JetTheory.boxSum (fun i => c • u i) N = c • JetTheory.boxSum u N := by
  induction N with
  | zero => exact (HCone.smul_zero c).symm
  | succ n h => rw [JetTheory.boxSum, JetTheory.boxSum, h, smul_box]
end
end Sh
open Sh
theorem projectionStatement_holds : ProjectionReductionStatement := by
  refine ⟨fun I₀ I U u h d => ?_, fun A p I₀ u => ?_⟩
  · obtain ⟨σ, J, c, -⟩ := exists_copies (I := I₀ ∪ U) (I₁ := I \ I₀) (Finset.disjoint_union_left.2 ⟨Finset.disjoint_sdiff, d.mono_right Finset.sdiff_subset⟩) ∅
    have c' : CopiesOf I₀ (I \ I₀) σ J := ⟨Finset.disjoint_sdiff, c.exch, fun i => (c.fresh i).mono_right
      (Finset.union_subset_union_left Finset.subset_union_left), c.disj⟩
    have l : LivesOn (I₀ ∪ I \ I₀) u := h.mono (by rw [Finset.union_sdiff_self_eq_union]; exact Finset.subset_union_right)
    refine dist_le_zero.1 (ge_of_tendsto (f := fun N : ℕ => 2 * nrm u / √N) (x := atTop)
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _) ((eventually_gt_atTop 0).mono fun N k => ?_))
    have := dist_triangle_left (projLivesOn (I₀ ∪ U) u) (projLivesOn I₀ u) (sN (fun i => σ i • u) N)
    have a := blk_le c (l.mono (Finset.union_subset_union_left Finset.subset_union_left)) k
    have b := blk_le c' l k
    rw [mul_div_assoc]; linarith
  · have a := proj_cone (cone_livesOn I₀).1 (cone_livesOn I₀).2 u
    have b := (proj_cone (cone_livesOn I₀).1 (cone_livesOn I₀).2 (A.reduceFiltration p u)).2.2.2.2 _ (red_on p a.1)
    have := inner_le_inner_reduction p u (projLivesOn I₀ u)
    rw [red_nrm] at b
    unfold projLivesOn at *; linarith [a.2.1]
theorem mean_statement_of_oneLevelLaws (hK : OneLevelLawsStatement) : MeanStatement := fun {A} dg => by
  obtain ⟨C, k⟩ := hK dg
  refine ⟨3 * C + 6, fun I₀ I I' H R N u R2 N0 NR H1 l => ?_⟩
  obtain ⟨σ, J, c, f⟩ := exists_copies (I := I₀) (I₁ := I \ I₀) Finset.disjoint_sdiff I'
  replace l := k.lo_mono _ (I₀ ∪ I \ I₀) _ _ _ _ _ (by rw [Finset.union_sdiff_self_eq_union]; exact Finset.subset_union_right) le_rfl le_rfl l
  obtain ⟨x, x1, -, x2, φ, x3, x4⟩ := k.lo_sum (I₀ ∪ (Finset.range N).biUnion J) H R N (fun i => (N : ℝ≥0)⁻¹ • σ i • u) R2 NR H1 fun i hi =>
    k.lo_smul _ _ _ _ _ R2 (inv_le_one_of_one_le₀ (by exact_mod_cast N0)) (k.lo_mono _ _ _ _ _ _ _
      (Finset.union_subset_union_right (Finset.subset_biUnion_of_mem J (Finset.mem_range.2 hi))) le_rfl le_rfl
      (k.low_exchange _ _ _ _ _ _ _ (c.exch i) (Finset.disjoint_union_right.2 ⟨c.disj₀, ((c.fresh i).mono_right Finset.subset_union_left).symm⟩) l))
  have R1 : 1 ≤ R := by linarith
  have r4 : 4 ≤ R ^ (C + 2) := le_trans (by nlinarith) (pow_le_pow_right₀ R1 (Nat.le_add_left 2 C))
  obtain ⟨r, er⟩ : ∃ r : ℝ≥0, (r : ℝ) = R ^ (C + 2) := ⟨⟨_, by positivity⟩, rfl⟩
  obtain ⟨y, -, -, y2, y3⟩ := k.lo_norm _ _ _ r x (by change (3 : ℝ) ≤ r; linarith) x1
  have w : x.Within r := er ▸ (k.lo_mono _ _ _ _ _ _ _ subset_rfl le_rfl (pow_le_pow_right₀ R1 (Nat.le_add_right C 2)) x1).2.1
  rw [show x.clip r = x from Sh.clip_eq_self_of_within w] at y2
  have e : R ^ (C * N) * H ≤ R ^ ((3 * C + 6) * N) * H := by gcongr; omega
  have i1 : (R ^ (C + 2))⁻¹ + R⁻¹ ≤ 1 := by
    linarith [inv_anti₀ (by norm_num) r4, inv_anti₀ (by norm_num) R2]
  rw [er] at y2 y3
  refine ⟨y, _, (Finset.disjoint_biUnion_left _ _ _).2 fun i _ => f i, k.lo_mono _ _ _ _ _ _ _ subset_rfl e (le_of_eq (by ring)) y3, ?_,
    φ, fun s => (x3 s).trans e, fun q => ?_⟩
  · rw [boxSum_smul_eq] at x2
    linarith [dist_triangle4 y x (sN (fun i => σ i • u) N) (projLivesOn I₀ u), blk_le c (k.lo_on _ _ _ _ l) N0, show dist x (sN _ N) ≤ _ from x2]
  · have := x4 q
    simp only [red_smul, red_g, boxSum_smul_eq] at this
    have b := blk_le c (red_on q (k.lo_on _ _ _ _ l)) N0
    rw [red_nrm] at b
    linarith [dist_triangle4 (A.reduceFiltration q y) (A.reduceFiltration q x) (sN (fun i => σ i • A.reduceFiltration q u) N) (projLivesOn I₀ (A.reduceFiltration q u)), red_lip q y x,
      show dist (A.reduceFiltration q x) (sN _ N) ≤ _ from this]

end JetModuleSystems.U
