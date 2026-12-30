import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli.LogDeriv
open Complex Set Filter Metric
open scoped Topology Real ContDiff

theorem fderiv_logDeriv_swap {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : ℂ × E → ℂ} {g : ℂ → ℂ} {z : ℂ} {e : E}
    (hf : AnalyticAt ℂ f (z, e)) (h0 : f (z, e) ≠ 0) (hg : DifferentiableAt ℂ g z) (v : E) :
    fderiv ℂ (fun p : ℂ × E => g p.1 * (fderiv ℂ f p (1, 0) / f p)) (z, e) (0, v) =
      g z * deriv (fun u => fderiv ℂ f (u, e) (0, v) / f (u, e)) z := by
  have hD : AnalyticAt ℂ (fderiv ℂ f) (z, e) := hf.fderiv
  set D2 := fderiv ℂ (fderiv ℂ f) (z, e)
  have hD2 : HasFDerivAt (fderiv ℂ f) D2 (z, e) := hD.differentiableAt.hasFDerivAt
  have hf1 : HasFDerivAt f (fderiv ℂ f (z, e)) (z, e) := hf.differentiableAt.hasFDerivAt
  have hsymm : D2 ((0 : ℂ), v) ((1 : ℂ), (0 : E)) = D2 ((1 : ℂ), (0 : E)) ((0 : ℂ), v) :=
    ((hf.contDiffAt (n := ω)).isSymmSndFDerivAt le_top) _ _
  have hL : HasDerivAt (fun t : ℂ => ((z, e + t • v) : ℂ × E)) ((0 : ℂ), v) 0 := by
    have := (hasDerivAt_const (0 : ℂ) z).prodMk (((hasDerivAt_id (0 : ℂ)).smul_const v).const_add e)
    simpa using this
  have hpt : ((z, e) : ℂ × E) = (fun t : ℂ => ((z, e + t • v) : ℂ × E)) 0 := by simp
  have hFd : DifferentiableAt ℂ (fun p : ℂ × E => g p.1 * (fderiv ℂ f p (1, 0) / f p)) (z, e) := by
    simp_rw [div_eq_mul_inv]
    exact (DifferentiableAt.comp (x := (z, e)) hg differentiableAt_fst).mul
      ((hD.differentiableAt.clm_apply (differentiableAt_const _)).mul (hf.differentiableAt.inv h0))
  have hlhs := hFd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hL hpt
  have hnum : HasDerivAt (fun t : ℂ => fderiv ℂ f (z, e + t • v) ((1 : ℂ), (0 : E)))
      (D2 ((0 : ℂ), v) ((1 : ℂ), (0 : E))) 0 := by
    have := (hD2.comp_hasDerivAt_of_eq (0 : ℂ) hL hpt).clm_apply (hasDerivAt_const (0 : ℂ) ((1 : ℂ), (0 : E)))
    simpa using this
  have hden : HasDerivAt (fun t : ℂ => f (z, e + t • v)) (fderiv ℂ f (z, e) ((0 : ℂ), v)) 0 :=
    hf1.comp_hasDerivAt_of_eq (0 : ℂ) hL hpt
  have hden0 : f (z, e + (0 : ℂ) • v) ≠ 0 := by simpa using h0
  have hlhs' := (hnum.div hden hden0).const_mul (g z)
  have e1 := hlhs.unique hlhs'
  have hM : HasDerivAt (fun u : ℂ => ((u, e) : ℂ × E)) ((1 : ℂ), (0 : E)) z :=
    (hasDerivAt_id z).prodMk (hasDerivAt_const z e)
  have hnum2 : HasDerivAt (fun u : ℂ => fderiv ℂ f (u, e) ((0 : ℂ), v))
      (D2 ((1 : ℂ), (0 : E)) ((0 : ℂ), v)) z := by
    have hc := hD2.comp_hasDerivAt z hM
    have := hc.clm_apply (hasDerivAt_const z ((0 : ℂ), v))
    convert this using 1 <;> first | rfl | rw [ContinuousLinearMap.map_zero, add_zero]
  have hden2 : HasDerivAt (fun u : ℂ => f (u, e)) (fderiv ℂ f (z, e) ((1 : ℂ), (0 : E))) z :=
    hf1.comp_hasDerivAt z hM
  have hq : HasDerivAt (fun u => fderiv ℂ f (u, e) ((0 : ℂ), v) / f (u, e))
      ((D2 ((1 : ℂ), (0 : E)) ((0 : ℂ), v) * f (z, e) -
        fderiv ℂ f (z, e) ((0 : ℂ), v) * fderiv ℂ f (z, e) ((1 : ℂ), (0 : E))) / f (z, e) ^ 2) z :=
    hnum2.div hden2 h0
  rw [e1, hq.deriv, hsymm]
  simp only [zero_smul, add_zero]
  ring

theorem circleIntegral_mul_deriv {h g : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hh : AnalyticOnNhd ℂ h (closedBall c r \ {c})) (hm : MeromorphicAt h c)
    (hg : AnalyticOnNhd ℂ g (closedBall c r)) :
    (2 * π * I)⁻¹ * ∮ z in C(c, r), g z * deriv h z = -planeResidue (fun z => h z * deriv g z) c := by
  have hgc : AnalyticAt ℂ g c := hg c (mem_closedBall_self hr.le)
  rw [← planeResidue_eq_circleIntegral (f := fun z => g z * deriv h z) hr (fun z hz => (hg z hz.1).mul (hh z hz).deriv)]
  have hev : (fun z => g z * deriv h z) =ᶠ[𝓝[≠] c]
      fun z => deriv (fun u => g u * h u) z + (-1) * (h z * deriv g z) := by
    have hmem : ball c r \ {c} ∈ 𝓝[≠] c := sdiff_mem_nhdsWithin_compl (ball_mem_nhds c hr) _
    filter_upwards [hmem] with z hz
    have hz' : z ∈ closedBall c r \ {c} := ⟨ball_subset_closedBall hz.1, hz.2⟩
    rw [deriv_fun_mul (hg z hz'.1).differentiableAt (hh z hz').differentiableAt]
    ring
  have hgm : MeromorphicAt (fun u => g u * h u) c := hgc.meromorphicAt.mul hm
  have hhg : MeromorphicAt (fun z => h z * deriv g z) c := hm.mul hgc.deriv.meromorphicAt
  have hhg' : MeromorphicAt (fun z => (-1 : ℂ) * (h z * deriv g z)) c :=
    (analyticAt_const (v := (-1 : ℂ))).meromorphicAt.mul hhg
  rw [planeResidue_congr hev, planeResidue_add hgm.deriv hhg', planeResidue_const_mul hhg, planeResidue_deriv hgm]
  ring

end AbcNumberFields.Torelli.LogDeriv
