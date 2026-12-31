import Mathlib
noncomputable section
namespace ArtinSoluble.X.PoincareLemmaSymmetricSpace
open Set Function MeasureTheory Filter Topology ContinuousAlternatingMap
open scoped ContDiff
variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] {U : Set E} {F : E → ℝ → W} {y : E} {n : ℕ}

def IsSmoothNearCylinder (U : Set E) (F : E → ℝ → W) : Prop := ∀ y ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (uncurry F) (y, t)

namespace IsSmoothNearCylinder
variable (h : IsSmoothNearCylinder U F)
include h

theorem der : IsSmoothNearCylinder U fun y t => fderiv ℝ (F · t) y := fun y hy t ht =>
  ContDiffAt.fderiv (f := fun (z : E × ℝ) y => F y z.2) (n := ∞)
    ((h y hy t ht).comp ((y, t), y) (contDiffAt_snd.prodMk contDiffAt_fst.snd)) contDiffAt_fst le_rfl

theorem cont (hy : y ∈ U) : ContinuousOn (F y) (Icc 0 1) := fun t ht =>
  ((h y hy t ht).comp t (contDiffAt_const.prodMk contDiffAt_id)).continuousAt.continuousWithinAt

theorem int (hy : y ∈ U) : Integrable (F y) (volume.restrict (Icc 0 1)) := (h.cont hy).integrableOn_Icc

theorem hasFDerivAt (o : IsOpen U) (hy : y ∈ U) : HasFDerivAt (fun y => ∫ t in Icc 0 1, F y t) (∫ t in Icc 0 1, fderiv ℝ (F · t) y) y := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (h.der.cont hy)
  have b : ∀ᶠ z in 𝓝 y, ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ (F · t) z‖ ≤ C + 1 := isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
    (h.der y hy t ht).continuousAt.norm.eventually_le_const ((hC t ht).trans_lt (lt_add_one C))
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun y t => fderiv ℝ (F · t) y) (inter_mem (o.mem_nhds hy) b)
    (eventually_of_mem (o.mem_nhds hy) fun z m => (h.int m).1) (h.int hy) (h.der.int hy).1
    (ae_restrict_of_forall_mem measurableSet_Icc fun t ht z m => m.2 t ht) (integrable_const _)
    (ae_restrict_of_forall_mem measurableSet_Icc fun t ht z m =>
      (((h z m.1 t ht).comp (f := (·, t)) z (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasFDerivAt)

theorem contDiffOn (o : IsOpen U) : ContDiffOn ℝ ∞ (fun y => ∫ t in Icc 0 1, F y t) U := by
  refine contDiffOn_infty.2 fun n => ?_
  induction n generalizing W with
  | zero => exact contDiffOn_zero.2 fun y m => (h.hasFDerivAt o m).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen o]
    exact ⟨fun y m => (h.hasFDerivAt o m).differentiableAt.differentiableWithinAt, by simp, (ih h.der).congr fun y m => (h.hasFDerivAt o m).fderiv⟩

end IsSmoothNearCylinder

theorem flat [CompleteSpace W] (o : IsOpen U) (st : ∀ y ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, t • y ∈ U) {α : E → E [⋀^Fin (n + 1)]→L[ℝ] W}
    (sm : ∀ y ∈ U, ContDiffAt ℝ ∞ α y) (cl : ∀ y ∈ U, extDeriv α y = 0) :
    ∃ β : E → E [⋀^Fin n]→L[ℝ] W, ∀ y ∈ U, ContDiffAt ℝ ∞ β y ∧ extDeriv β y = α y := by
  obtain ⟨c, hc⟩ : ∃ c : (E [⋀^Fin (n + 1)]→L[ℝ] W) →L[ℝ] E →L[ℝ] E [⋀^Fin n]→L[ℝ] W, ∀ a x v, c a x v = a (Matrix.vecCons x v) :=
    ⟨(curryLeftLI (𝕜 := ℝ) (E := E) (F := W) (n := n)).toContinuousLinearMap, fun _ _ _ => rfl⟩
  let F (y : E) (t : ℝ) := t ^ n • c (α (t • y)) y
  have h : IsSmoothNearCylinder U F := fun y hy t ht => by
    have : ContDiffAt ℝ ∞ (fun z : E × ℝ => α (z.2 • z.1)) (y, t) := (sm _ (st y hy t ht)).comp (y, t) (contDiffAt_snd.smul contDiffAt_fst)
    exact (contDiffAt_snd.pow n).smul ((this.continuousLinearMap_comp c).clm_apply contDiffAt_fst)
  refine ⟨_, fun y hy => ⟨(h.contDiffOn o).contDiffAt (o.mem_nhds hy), ContinuousAlternatingMap.ext fun v => ?_⟩⟩
  obtain ⟨L, hL⟩ : ∃ L : (E →L[ℝ] E [⋀^Fin n]→L[ℝ] W) →L[ℝ] W, ∀ f, L f = alternatizeUncurryFin f v :=
    ⟨(apply ℝ E W v).comp (alternatizeUncurryFinCLM ℝ E W), fun _ => rfl⟩
  rw [extDeriv, (h.hasFDerivAt o hy).fderiv, ← hL, ← L.integral_comp_comm (h.der.int hy), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => t ^ (n + 1) • α (t • y) v) (fun t ht => ?_)
    ((L.continuous.comp_continuousOn (h.der.cont hy)).intervalIntegrable_of_Icc zero_le_one)).trans (by simp)
  have m := st y hy t (by simpa using ht)
  have d := ((sm _ m).differentiableAt (by simp)).hasFDerivAt
  have z := DFunLike.congr_fun (cl _ m) (Matrix.vecCons y v)
  rw [extDeriv] at z
  generalize fderiv ℝ α (t • y) = α' at d z
  have d1 : HasFDerivAt (fun y => α (t • y)) _ y := d.comp y ((hasFDerivAt_id y).const_smul t)
  have d2 : HasFDerivAt (F · t) _ y := ((c.hasFDerivAt.comp y d1).clm_apply (hasFDerivAt_id y)).const_smul (t ^ n)
  have d3 : HasDerivAt (fun t : ℝ => α (t • y) v) _ t :=
    ((d.continuousAlternatingMap_apply_const v).comp_hasDerivAt t ((hasDerivAt_id t).smul_const y) :)
  refine ((hasDerivAt_pow (n + 1) t).smul d3).congr_deriv ?_
  have r (i : Fin (n + 1)) : i.succ.removeNth (Matrix.vecCons y v) = Matrix.vecCons y (i.removeNth v) := Fin.cons_comp_succ_succAbove ..
  have z : α' y v = ∑ i : Fin (n + 1), (-1) ^ i.1 • α' (v i) (Matrix.vecCons y (i.removeNth v)) := by
    rw [alternatizeUncurryFin_apply, Fin.sum_univ_succ] at z
    simpa [r, pow_succ, add_neg_eq_zero] using z
  have e (i : Fin (n + 1)) : (-1) ^ i.1 • fderiv ℝ (F · t) y (v i) (i.removeNth v) =
      t ^ n • α (t • y) v + t ^ (n + 1) • (-1) ^ i.1 • α' (v i) (Matrix.vecCons y (i.removeNth v)) := by
    have := (α (t • y)).map_insertNth i (v i) (i.removeNth v)
    rw [Fin.insertNth_self_removeNth] at this
    rw [d2.fderiv, this]; simp [hc]; module
  rw [comp_apply, hL, alternatizeUncurryFin_apply, Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_const, ← Finset.smul_sum, ← z]
  simp; module

theorem smooth_of_apply [FiniteDimensional ℝ W] {α : E → W [⋀^Fin n]→L[ℝ] ℂ} (h : ∀ v, ContDiff ℝ ∞ (α · v)) : ContDiff ℝ ∞ α := by
  have b := Module.finBasis ℝ W
  let ev : (W [⋀^Fin n]→L[ℝ] ℂ) →ₗ[ℝ] (Fin n → Fin (Module.finrank ℝ W)) → ℂ := ⟨⟨fun a s => a (b ∘ s), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨l, hl⟩ := ev.exists_leftInverse_of_injective (LinearMap.ker_eq_bot_of_injective fun _ _ e =>
    toAlternatingMap_injective (b.ext_alternating fun s _ => congrFun e s))
  rw [show α = l.toContinuousLinearMap ∘ ev ∘ α from funext fun y => (LinearMap.congr_fun hl _).symm]
  exact l.toContinuousLinearMap.contDiff.comp (contDiff_pi.2 fun s => h _)

theorem smooth_apply [FiniteDimensional ℝ W] {α : E → W [⋀^Fin n]→L[ℝ] ℂ} (h : ∀ v, ContDiff ℝ ∞ (α · v)) {v : Fin n → E → W} (k : ∀ i, ContDiff ℝ ∞ (v i)) :
    ContDiff ℝ ∞ fun y => α y (v · y) := by
  have b := Module.finBasis ℝ W
  have e (y) : α y (v · y) = ∑ s : Fin n → _, (∏ i, b.repr (v i y) (s i)) • α y fun i => b (s i) := by
    simp only [← (α y).map_smul_univ]
    rw [← (α y).map_sum fun i j => b.repr (v i y) j • b j]; simp only [b.sum_repr]
  simp only [e]
  exact .sum fun s _ => (contDiff_prod (t := .univ) fun i _ => (b.coord (s i)).toContinuousLinearMap.contDiff.comp (k i)).smul (h fun i => b (s i))

end ArtinSoluble.X.PoincareLemmaSymmetricSpace
