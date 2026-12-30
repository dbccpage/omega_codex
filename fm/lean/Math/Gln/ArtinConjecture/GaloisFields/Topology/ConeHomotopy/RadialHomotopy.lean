import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.WedgeAndStokes
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
set_option autoImplicit false
open MeasureTheory Set ContinuousAlternatingMap
open scoped ContDiff Topology Interval
noncomputable section
namespace ArtinGaloisProofs.z4rad

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

section param
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  {U : Set (ℝ × E)} {s : Set E}

def d2 (g : ℝ × E → W) : ℝ × E → E →L[ℝ] W := fun z => (fderiv ℝ g z).comp (ContinuousLinearMap.inr ℝ ℝ E)

omit [FiniteDimensional ℝ E] [CompleteSpace W] in
theorem d2_smooth (hU : IsOpen U) {g : ℝ × E → W} (hg : ContDiffOn ℝ ∞ g U) : ContDiffOn ℝ ∞ (d2 g) U :=
  (hg.fderiv_of_isOpen hU (by simp)).clm_comp contDiffOn_const

omit [CompleteSpace W] in
theorem hasFDerivAt_param (hU : IsOpen U) (hs : IsOpen s) (hseg : Icc (0 : ℝ) 1 ×ˢ s ⊆ U) {g : ℝ × E → W}
    (hg : ContDiffOn ℝ ∞ g U) {x₀ : E} (hx : x₀ ∈ s) :
    HasFDerivAt (fun x => ∫ t in (0 : ℝ)..1, g (t, x)) (∫ t in (0 : ℝ)..1, d2 g (t, x₀)) x₀ := by
  obtain ⟨r, hr, hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hs.mem_nhds hx)
  have hK : Icc (0 : ℝ) 1 ×ˢ Metric.closedBall x₀ r ⊆ U := (prod_mono le_rfl hrs).trans hseg
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall x₀ r)).exists_bound_of_continuousOn
    ((d2_smooth hU hg).continuousOn.mono hK)
  have hI : Ι (0 : ℝ) 1 ⊆ Icc 0 1 := by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  have hc : ∀ x ∈ s, ContinuousOn (fun t : ℝ => g (t, x)) (Icc 0 1) := fun x hx =>
    hg.continuousOn.comp (by fun_prop) fun t ht => hseg ⟨ht, hx⟩
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun x t => d2 g (t, x)) (bound := fun _ => C) (Metric.closedBall_mem_nhds x₀ hr) ?_ ?_ ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [hs.mem_nhds hx] with x hx
    exact ((hc x hx).mono hI).aestronglyMeasurable measurableSet_uIoc
  · exact (hc x₀ hx).intervalIntegrable_of_Icc zero_le_one
  · exact (((d2_smooth hU hg).continuousOn.comp (by fun_prop) fun t ht => hseg ⟨ht, hx⟩).mono hI
      ).aestronglyMeasurable measurableSet_uIoc
  · exact .of_forall fun t ht x hx => hC _ ⟨hI ht, hx⟩
  · refine .of_forall fun t ht x hx => ?_
    have h1 : HasFDerivAt g (fderiv ℝ g (t, x)) (t, x) :=
      ((hg.contDiffAt (hU.mem_nhds (hK ⟨hI ht, hx⟩))).differentiableAt (by simp)).hasFDerivAt
    exact h1.comp x (hasFDerivAt_prodMk_right t x)

theorem contDiffOn_param (hU : IsOpen U) (hs : IsOpen s) (hseg : Icc (0 : ℝ) 1 ×ˢ s ⊆ U) (k : ℕ) :
    ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] (g : ℝ × E → W),
      ContDiffOn ℝ ∞ g U → ContDiffOn ℝ k (fun x => ∫ t in (0 : ℝ)..1, g (t, x)) s := by
  induction k with
  | zero =>
    intro W _ _ _ g hg
    exact contDiffOn_zero.2 fun x hx => (hasFDerivAt_param hU hs hseg hg hx).continuousAt.continuousWithinAt
  | succ k ih =>
    intro W _ _ _ g hg
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hs]
    refine ⟨fun x hx => (hasFDerivAt_param hU hs hseg hg hx).differentiableAt.differentiableWithinAt,
      by simp, (ih _ (d2 g) (d2_smooth hU hg)).congr fun x hx => (hasFDerivAt_param hU hs hseg hg hx).fderiv⟩

end param

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

def cur : (E [⋀^Fin (n + 1)]→L[ℝ] V) →L[ℝ] (E →L[ℝ] E [⋀^Fin n]→L[ℝ] V) :=
  (curryLeftLI (𝕜 := ℝ) (E := E) (F := V) (n := n)).toContinuousLinearMap

omit [FiniteDimensional ℝ E] in
theorem cartan (D : E →L[ℝ] E [⋀^Fin (n + 1)]→L[ℝ] V) (w : E) :
    alternatizeUncurryFin ((cur.comp D).flip w) = D w - (alternatizeUncurryFin D).curryLeft w := by
  ext v
  have h : ∀ i : Fin (n + 1), Fin.removeNth i.succ (Matrix.vecCons w v : Fin (n + 2) → E) =
      Matrix.vecCons w (Fin.removeNth i v) := fun i => funext fun j => by
    cases j using Fin.cases <;> simp [Fin.removeNth]
  simp only [ContinuousAlternatingMap.sub_apply, curryLeft_apply_apply, alternatizeUncurryFin_apply]
  rw [Fin.sum_univ_succ (n := n + 1)]
  simp only [h, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.val_zero, pow_zero, one_smul, Fin.val_succ,
    pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib, Fin.removeNth_zero]
  simp [cur]

end ArtinGaloisProofs.z4rad

open ArtinGaloisProofs.z4rad in
theorem ArtinGalois.StokesWedgeAlexanderWhitney.radialHomotopy_holds : ArtinGalois.StokesWedgeAlexanderWhitney.RadialHomotopyFormula := by
  unfold ArtinGalois.StokesWedgeAlexanderWhitney.RadialHomotopyFormula
  intro E V _ _ _ _ _ _ s hs hcv n om ⟨hom, hcl⟩ p hp
  let U : Set (ℝ × E) := (fun z : ℝ × E => p + z.1 • (z.2 - p)) ⁻¹' s
  have hU : IsOpen U := hs.preimage (by fun_prop)
  have hseg : Icc (0 : ℝ) 1 ×ˢ s ⊆ U := fun z hz => hcv.add_smul_sub_mem hp hz.2 hz.1
  let g : ℝ × E → E [⋀^Fin n]→L[ℝ] V := fun z =>
    z.1 ^ n • cur (om (p + z.1 • (z.2 - p))) (z.2 - p)
  have hg : ContDiffOn ℝ ∞ g U := by
    have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × E => om (p + z.1 • (z.2 - p))) U :=
      hom.comp (ContDiff.contDiffOn (by fun_prop)) fun z hz => hz
    exact (contDiff_fst.pow n).contDiffOn.smul
      (((cur (E := E) (V := V) (n := n)).contDiff.comp_contDiffOn h1).clm_apply (contDiff_snd.sub contDiff_const).contDiffOn)
  refine ⟨fun x => ∫ t in (0 : ℝ)..1, g (t, x),
    contDiffOn_infty.2 fun k => contDiffOn_param hU hs hseg k _ g hg, fun x hx v => ?_, fun x hx => ?_⟩
  · have hi : IntervalIntegrable (fun t => g (t, x)) volume 0 1 :=
      (hg.continuousOn.comp (by fun_prop) fun t ht => hseg ⟨ht, hx⟩).intervalIntegrable_of_Icc zero_le_one
    exact ((ContinuousAlternatingMap.apply ℝ E V v).intervalIntegral_comp_comm hi).symm
  · rw [extDeriv, (hasFDerivAt_param hU hs hseg hg hx).fderiv, ← alternatizeUncurryFinCLM_apply]
    have hi : IntervalIntegrable (fun t => d2 g (t, x)) volume 0 1 :=
      ((d2_smooth hU hg).continuousOn.comp (by fun_prop) fun t ht => hseg ⟨ht, hx⟩).intervalIntegrable_of_Icc
        zero_le_one
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ hi]
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun u : ℝ => u ^ (n + 1) • om (p + u • (x - p)))
        (alternatizeUncurryFinCLM ℝ E V (d2 g (t, x))) t := fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      have hy : p + t • (x - p) ∈ s := hseg (show (t, x) ∈ Icc (0 : ℝ) 1 ×ˢ s from ⟨ht, hx⟩)
      have hD : HasFDerivAt om (fderiv ℝ om (p + t • (x - p))) (p + t • (x - p)) :=
        ((hom.contDiffAt (hs.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
      have h0 : HasDerivAt (fun u : ℝ => p + u • (x - p)) (x - p) t := by
        simpa using ((hasDerivAt_id t).smul_const (x - p)).const_add p
      have h1 := (hasDerivAt_pow (n + 1) t).smul (hD.comp_hasDerivAt t h0)
      have hc : HasFDerivAt (fun z : E => p + t • (z - p)) (t • ContinuousLinearMap.id ℝ E) x :=
        (((hasFDerivAt_id x).sub_const p).const_smul t).const_add p
      have hb : HasFDerivAt (fun z => g (t, z)) _ x :=
        (((cur (E := E) (V := V) (n := n)).hasFDerivAt.comp x (hD.comp x hc)).clm_apply
          ((hasFDerivAt_id x).sub_const p)).const_smul (t ^ n)
      have ha : HasFDerivAt (fun z => g (t, z)) (d2 g (t, x)) x := by
        have := ((hg.contDiffAt (hU.mem_nhds (hseg (show (t, x) ∈ Icc (0 : ℝ) 1 ×ˢ s from ⟨ht, hx⟩)))).differentiableAt (by simp)).hasFDerivAt
        exact this.comp x (hasFDerivAt_prodMk_right t x)
      have hz : alternatizeUncurryFin (fderiv ℝ om (p + t • (x - p))) = 0 := hcl _ hy
      have hk := cartan (fderiv ℝ om (p + t • (x - p))) (x - p)
      rw [hz, curryLeft_zero, _root_.zero_apply, sub_zero] at hk
      rw [ha.unique hb, alternatizeUncurryFinCLM_apply]
      refine h1.congr_deriv ?_
      simp only [Function.comp_apply, id_eq, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id,
        ContinuousLinearMap.flip_smul, _root_.smul_apply, alternatizeUncurryFin_smul,
        alternatizeUncurryFin_add, hk, smul_add, smul_smul, ← pow_succ]
      simp [cur, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      module
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((Continuous.comp_continuousOn
      (alternatizeUncurryFinCLM ℝ E V).continuous
      ((d2_smooth hU hg).continuousOn.comp (by fun_prop) fun t ht => hseg ⟨ht, hx⟩)).intervalIntegrable_of_Icc
      zero_le_one)]
    simp
