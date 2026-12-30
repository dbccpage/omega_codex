import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.ChartConditions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisAdjoin

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise Topology
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
theorem re_small {t : X.Ω} {B J V r b} (h : IsSheetOverDisc X t B J V r b) {W} (hW : W ∈ SheetPlacesOverDisc X t V r b) {r' : Qb p} (h0 : r' ≠ 0) (l : ‖r'‖ ≤ ‖r‖) : IsSheetOverDisc X t B J W r' b := by
  have sb : Metric.closedBall (X.ev W t) ‖r'‖ ⊆ Metric.closedBall (X.ev V t) ‖r‖ := fun z hz =>
    (IsUltrametricDist.dist_triangle_max z (X.ev W t) _).trans (max_le (le_trans hz l) hW.1.2.2)
  have sp : SheetPlacesOverDisc X t W r' b ⊆ SheetPlacesOverDisc X t V r b := fun U hU => ⟨PP_mono sb hU.1, hU.2⟩
  refine ⟨h0, ⟨⟨hW.1.1, hW.1.2.1, Metric.mem_closedBall_self (norm_nonneg _)⟩, hW.2⟩, h.2.2.1, fun z hz => ?_, fun s hs U a b => h.2.2.2.2 s hs U (sp a) (sp b)⟩
  obtain ⟨a, ⟨U, hU, e⟩, k⟩ := h.2.2.2.1 z (sb hz)
  exact ⟨a, ⟨U, ⟨⟨hU.1.1, hU.1.2.1, e ▸ hz⟩, hU.2⟩, e⟩, k⟩
theorem fixer_insert_eq_of_affine_or_inverse_parameter {t : X.Ω} (ht : Transcendental (Qb p) t) (c : AnnulusChart X) (h : ∃ a b : Qb p, t = X.c a + X.c b * c.τ 0 ∨ t = X.c a + X.c b / c.τ 0) :
    X.PointwiseFixingSubgroup (insert t X.ConstantField₃) = X.PointwiseFixingSubgroup (insert (c.τ 0) X.ConstantField₃) := by
  obtain ⟨a, b, h⟩ := h
  have b0 : X.c b ≠ 0 := fun e => ht (by
    have : t = X.c a := by rcases h with h | h <;> simpa [e] using h
    exact isAlgebraic_Qb_iff_mem_Cs.2 ⟨a, this.symm⟩)
  ext s
  rw [mem_Fx_insert_Cs_iff, mem_Fx_insert_Cs_iff]
  refine and_congr_left fun k => ?_
  rcases h with rfl | rfl
  · rw [map_add, map_mul, k, k, add_right_inj, mul_right_inj' b0]
  · rw [map_add, div_eq_mul_inv, map_mul, k, k, add_right_inj, mul_right_inj' b0, map_inv₀, inv_inj]
theorem re_mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ_[p]} {ε : ℝ} (e : ε ≤ 1) (a : ∀ i j, ‖(A - 1) i j‖ ≤ ε) (b : ∀ i j, ‖(B - 1) i j‖ ≤ ε) (i j) : ‖(A * B - 1) i j‖ ≤ ε := by
  have z : 0 ≤ ε := (norm_nonneg _).trans (a i j)
  rw [show A * B - 1 = (A - 1) * (B - 1) + ((A - 1) + (B - 1)) by noncomm_ring, Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg z fun k _ => ?_)
    ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (a i j) (b i j))))
  rw [norm_mul]; exact (mul_le_mul (a i k) ((b k j).trans e) (norm_nonneg _) z).trans_eq (mul_one _)
variable (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2) {t : X.Ω} {B : Set (Qb p)} {J : Subgroup X.Au} {n : ℕ} {ρ : X.Au → Matrix (Fin n) (Fin n) ℂ_[p]} (h : IsUnramifiedContinuousRep X t B J ρ) (hJ : J ≤ X.PointwiseFixingSubgroup {t})
include h hJ
theorem re_le : J ≤ X.PointwiseFixingSubgroup (insert t X.ConstantField₃) := fun _ hs => Fx_insert_eq_inf t _ ▸ ⟨hJ hs, h.2.2.1 hs⟩
include ev hp
theorem re_open {ε : ℝ} (hε : 0 < ε) : ∃ S : Set X.Ω, S.Finite ∧ (∀ V ∈ X.PP t Bᶜ, ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • V = V → s ∈ X.PointwiseFixingSubgroup S) ∧
    ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s ∈ X.PointwiseFixingSubgroup S → s ∈ J ∧ ∀ i j, ‖(ρ s - 1) i j‖ ≤ ε := by
  have le := re_le h hJ
  obtain ⟨ht, -, -, h1, hm, hc, hu⟩ := h
  have e0 : 0 < min ε 1 := lt_min hε one_pos
  have o : ∀ s, ρ s = 1 → ∀ i j, ‖(ρ s - 1) i j‖ ≤ min ε 1 := fun s e i j => by rw [e, sub_self, Matrix.zero_apply, norm_zero]; exact e0.le
  let U : Subgroup X.Au := ⟨⟨⟨{s | s ∈ J ∧ (∀ i j, ‖(ρ s - 1) i j‖ ≤ min ε 1) ∧ ∀ i j, ‖(ρ s⁻¹ - 1) i j‖ ≤ min ε 1}, fun ha hb => ⟨mul_mem ha.1 hb.1, by
    rw [hm _ ha.1 _ hb.1]; exact re_mul (min_le_right _ _) ha.2.1 hb.2.1, by
    rw [mul_inv_rev, hm _ (inv_mem hb.1) _ (inv_mem ha.1)]; exact re_mul (min_le_right _ _) hb.2.2 ha.2.2⟩⟩, one_mem _, o _ h1, o _ (by rw [inv_one, h1])⟩,
    fun {s} hs => ⟨inv_mem hs.1, hs.2.2, by rw [inv_inv]; exact hs.2.1⟩⟩
  obtain ⟨T0, hT0, h0⟩ := hc _ e0
  have sb : T0 ∪ X.ConstantField₃ ⊆ insert t X.ConstantField₃ ∪ T0 := Set.union_subset Set.subset_union_right ((Set.subset_insert _ _).trans Set.subset_union_left)
  obtain ⟨T1, hT1, e, hf⟩ := exists_finite_eq_Fx_union ev hp ht (Set.mem_insert t X.ConstantField₃) hT0 (U := U)
    (fun s hs => ⟨(h0 s (pointwiseFixer_antitone sb hs)).1, (h0 s (pointwiseFixer_antitone sb hs)).2, (h0 _ (pointwiseFixer_antitone sb (inv_mem hs))).2⟩) fun s hs => le hs.1
  refine ⟨T1, hT1, fun V hV s hs sV => mem_pointwiseFixer_iff.2 (hf s ⟨(hu V hV s hs sV).1, o _ (hu V hV s hs sV).2,
    o _ (hu V hV _ (inv_mem hs) (inv_smul_eq_iff.2 sV.symm)).2⟩), fun s a b => ?_⟩
  have : s ∈ U := by rw [e, Fx_union_eq_inf]; exact ⟨a, b⟩
  exact ⟨this.1, fun i j => (this.2.1 i j).trans (min_le_left _ _)⟩
theorem isOpenUnramifiedOnChart_and_matrixCocycle (c : AnnulusChart X) (M : CompletedChartRing c) (y : c.Y0 ⊆ X.PP t Bᶜ) (k : ∃ a b : Qb p, t = X.c a + X.c b * c.τ 0 ∨ t = X.c a + X.c b / c.τ 0) :
    IsOpenUnramifiedOnChart J c ∧ IsContinuousMatrixCocycle₂ J c M fun s => (ρ s).map M.k := by
  have q := fixer_insert_eq_of_affine_or_inverse_parameter h.1 c k
  have le := re_le h hJ
  have q' := q.trans (Fx_insert_eq_inf _ _)
  have op : ∀ ε > 0, ∃ S ⊆ c.UnramifiedElements, S.Finite ∧ ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s ∈ X.PointwiseFixingSubgroup S → s ∈ J ∧ ∀ i j, ‖(ρ s - 1) i j‖ ≤ ε := fun ε hε =>
    (re_open ev hp h hJ hε).imp fun S hS => ⟨fun x hx V hV s hs sV => mem_pointwiseFixer_iff.1 (hS.2.1 V (y hV) s (q ▸ hs) sV) x hx, hS.1, hS.2.2⟩
  refine ⟨⟨q' ▸ le, (op 1 one_pos).imp fun S hS => ⟨hS.1, hS.2.1, fun s hs => (hS.2.2 s (q' ▸ ⟨hs.1, pointwiseFixer_antitone Set.subset_union_right hs.2⟩)
    (pointwiseFixer_antitone Set.subset_union_left hs.2)).1⟩⟩, fun s s' a b => ?_, fun δ hδ => (op δ hδ).imp fun S hS => ⟨hS.1, hS.2.1, fun s hs i j => ?_⟩⟩
  · simp only [Subgroup.coe_mul]
    rw [h.2.2.2.2.1 _ a _ b, Matrix.map_mul]
    congr 1; ext i j
    simp only [Matrix.map_apply]
    rw [M.k_act (fun _ hs _ m => smul_mem_Y_of_mem_G hs m), res_eq_one_iff_fixes_Cs.2 (h.2.2.1 a)]
    exact congrArg M.k (one_smul (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicAbsGaloisGroup p) _).symm
  · have : (ρ s).map M.k - 1 = (ρ s - 1).map M.k := by rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_sub, map_one]
    rw [this]; exact (M.k_norm _).trans ((hS.2.2 s (le hs.1) hs.2).2 i j)
end
end ProPGrothendieck.PadicSimpsonCocycles
