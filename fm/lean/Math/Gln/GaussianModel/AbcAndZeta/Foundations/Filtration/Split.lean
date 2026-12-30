import Gln.ForMathlib.ValuedLattice.RealFiltration.Map
import Gln.ForMathlib.CatZeroCone.Flat
import Gln.ForMathlib.CatZeroCone.Opposite

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace

variable {L L' : Type*} [CompleteMetricLattice L] [CompleteMetricLattice L']
  {x x' y z : RealFiltration L}

def Sublattice.IsDistributive {L : Type*} [Lattice L] (D : Sublattice L) : Prop :=
  ∀ A ∈ D, ∀ B ∈ D, ∀ C ∈ D, A ⊓ (B ⊔ C) = A ⊓ B ⊔ A ⊓ C

theorem RealFiltration.inf_sup_distrib_of_inner_indicator {S T U : L}
    (h : ⟪indicator S, indicator T ∔ indicator U⟫ =
      ⟪indicator S, indicator T⟫ + ⟪indicator S, indicator U⟫) : S ⊓ (T ⊔ U) = S ⊓ T ⊔ S ⊓ U := by
  have sorted : indicator (T ⊓ U) ∔ indicator (T ⊔ U) = indicator T ∔ indicator U := by
    simp [indicator_coneAdd_indicator]
  have submodular : val (S ⊓ T ⊓ (S ⊓ U)) + val (S ⊓ (T ⊔ U)) ≤ val (S ⊓ T) + val (S ⊓ U) := by
    simpa only [sorted, h, inner_indicator_indicator, inf_inf_distrib_left S] using
      inner_add_inner_le (indicator S) (indicator (T ⊓ U)) (indicator (T ⊔ U))
  exact (eq_of_le_of_val_le le_inf_sup (by linarith [val_sup_add_val_inf (S ⊓ T) (S ⊓ U)])).symm

open RealFiltration in
theorem EuclideanCone.IsFlat.exists_isDistributive {K : Set (RealFiltration L)} (hK : IsFlat K) :
    ∃ D : Sublattice L, D.IsDistributive ∧ IsFlat {x : RealFiltration L | x.StepsIn D} ∧
      ∀ x ∈ K, x.StepsIn D := by
  let M := centre K (commutant K)
  have flat : IsFlat M := hK.isFlat_centre
  have sub : K ⊆ M := fun x hx => ⟨hK.subset_commutant hx, fun _ _ _ _ h => h x hx⟩
  have steps {x} : x ∈ M ↔ ∀ a, indicator (x.step a) ∈ M := by
    simp only [M, centre, commutant, mem_ofPred_eq, inner_coneAdd_iff_forall_step (x := x)]
    grind
  have sup_eq (S T : L) : (indicator S ∔ indicator T).step 1 = S ⊔ T := by
    norm_num [indicator_coneAdd_indicator, step_sup, step_smul_indicator, step_indicator]
  have inf_eq (S T : L) : (indicator S ∔ indicator T).step 2 = S ⊓ T := by
    norm_num [indicator_coneAdd_indicator, step_sup, step_smul_indicator, step_indicator]
  let D : Sublattice L :=
    { carrier := {S | indicator S ∈ M}
      supClosed' S hS T hT := sup_eq S T ▸ steps.1 (flat.coneAdd_mem hS hT) _
      infClosed' S hS T hT := inf_eq S T ▸ steps.1 (flat.coneAdd_mem hS hT) _ }
  have eq : {x | x.StepsIn D} = M := Set.ext fun _ => steps.symm
  have distrib : D.IsDistributive := fun S hS T hT U hU =>
    inf_sup_distrib_of_inner_indicator (flat.subset_commutant hS hT hU)
  exact ⟨D, distrib, by rwa [eq], fun x hx => steps.1 (sub hx)⟩

namespace EuclideanCone.IsOpposite

open RealFiltration

variable (h : IsOpposite x x')
include h

theorem splits_iff_forall_step : Splits x x' z ↔ ∀ a, Splits x x' (indicator (z.step a)) := by
  simpa [Splits, show x ∔ x' = 0 from h, eq_comm] using
    inner_coneAdd_iff_forall_step (x := z) (y := x) (z := x')

end EuclideanCone.IsOpposite

namespace RealFiltration

variable (L) in
@[ext] structure Splitting where
  up : RealFiltration L
  down : RealFiltration L
  isOpposite : IsOpposite up down

namespace Splitting

variable (n m : Splitting L)

abbrev Splits (z : RealFiltration L) : Prop := EuclideanCone.Splits n.up n.down z

structure Commute : Prop where
  up : n.Splits m.up
  down : n.Splits m.down

noncomputable def below (a : ℝ) : L := ⨆ b ∈ Ioi (-a), n.down.step b

theorem below_mono : Monotone n.below := fun _ _ le => biSup_mono (Ioi_subset_Ioi (neg_le_neg le))

theorem disjoint_step_below (a : ℝ) : Disjoint (n.up.step a) (n.below a) := by
  refine disjoint_iff_inf_le.2 <|
    le_of_tendsto (tendsto_const_nhds.inf_nhds (n.down.tendsto_step_nhdsGT (-a))) ?_
  filter_upwards [self_mem_nhdsWithin] with b (lt : -a < b)
  have le := n.up.step_inf_step_le_step_coneAdd n.down a b
  rwa [n.isOpposite, step_zero, if_neg (by linarith)] at le

def translate (c : ℝ) : Splitting L where
  up := n.up.translate c
  down := n.down.translate (-c)
  isOpposite := by
    rw [IsOpposite, translate_coneAdd_translate, n.isOpposite, add_neg_cancel, translate_zero]

variable {n m}

theorem translate_splits_iff {c : ℝ} : (n.translate c).Splits x ↔ n.Splits x := by
  simp [EuclideanCone.Splits, translate, inner_translate, add_add_add_comm]

theorem Splits.step_le_inf_sup_inf (h : n.Splits z) (c a : ℝ) :
    z.step c ≤ z.step c ⊓ n.up.step a ⊔ z.step c ⊓ n.below a := by
  let u := ![z, n.up, n.down]
  have above (w) : ∑ i, ⟪u i, w⟫ ≤ ⟪z, w⟫ := by
    simpa [u, Fin.sum_univ_succ, inner_comm w] using n.isOpposite.inner_add_inner_nonpos w
  have short : ‖z‖ ^ 2 = ∑ j, ∑ i, ⟪u i, u j⟫ := by
    simp [u, Fin.sum_univ_succ, inner_comm _ z, inner_comm n.down n.up, h.inner_eq_neg, inner_self,
      n.isOpposite.inner_eq_neg_norm_sq, n.isOpposite.norm_eq]
  obtain ⟨K, flat, mem⟩ := exists_isFlat_of_norm_sq_le above short.le
  obtain ⟨D, distrib, -, steps⟩ := flat.exists_isDistributive
  set S := z.step c
  have le (t) (lt : t < a) : S ≤ S ⊓ n.up.step t ⊔ S ⊓ n.below a :=
    have spans : n.up.step t ⊔ n.down.step (-t) = ⊤ := by
      simpa [show n.up ∔ n.down = 0 from n.isOpposite, step_zero] using
        step_coneAdd_le_sup n.up n.down t (-t)
    calc S = S ⊓ (n.up.step t ⊔ n.down.step (-t)) := by rw [spans, inf_top_eq]
      _ = S ⊓ n.up.step t ⊔ S ⊓ n.down.step (-t) :=
          distrib _ (steps _ (mem 0) c) _ (steps _ (mem 1) t) _ (steps _ (mem 2) (-t))
      _ ≤ _ := by grw [below, ← le_biSup n.down.step (show -t ∈ Ioi (-a) by simpa)]
  exact ge_of_tendsto ((tendsto_const_nhds.inf_nhds (n.up.tendsto_step_nhdsLT a)).sup_nhds
    tendsto_const_nhds) (eventually_nhdsWithin_of_forall le)

theorem Splits.indicator_step (h : n.Splits x) (a : ℝ) : n.Splits (indicator (x.step a)) :=
  n.isOpposite.splits_iff_forall_step.1 h a

theorem Splits.translate (h : n.Splits x) (c : ℝ) : n.Splits (x.translate c) :=
  n.isOpposite.splits_iff_forall_step.2 fun _ => h.indicator_step _

end Splitting

end RealFiltration
