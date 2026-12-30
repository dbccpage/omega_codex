import Gln.Functoriality.SmallRank.AutomorphicForms.MaassForms.LaplacianCalculus
open UpperHalfPlane Filter Topology Matrix
open scoped MatrixGroups ContDiff
noncomputable section
namespace MaassForm
theorem line_deriv (z u : ℂ) : HasDerivAt (fun t : ℝ => z + t * u) u 0 := by
  simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const u).const_add z
theorem IsSmoothOnUpperHalfPlane.hd {f : ℍ → ℂ} (h : IsSmoothOnUpperHalfPlane f) (u : ℂ) (z : ℍ) :
    HasDerivAt (fun t : ℝ => f (ofComplex (z + t * u))) (MaassForm.dd u f z) 0 := by
  have d := ((h.at z.im_pos).differentiableAt (by simp)).hasFDerivAt
  exact (d.comp_hasDerivAt_of_eq 0 (line_deriv z u) (by simp)).differentiableAt.hasDerivAt
variable {g : GL (Fin 2) ℝ} (hg : 0 < g.val.det)
def mo (g : GL (Fin 2) ℝ) (w : ℂ) : ℂ := num g w / denom g w
def mo' (g : GL (Fin 2) ℝ) (w : ℂ) : ℂ := g.val.det / denom g w ^ 2
include hg
theorem moebius_eq_smul_ofComplex {w : ℂ} (hw : 0 < w.im) : mo g w = (g • ofComplex w : ℍ) := by
  rw [coe_smul_of_det_pos (by simpa using hg), coe_ofComplex_of_im_pos hw, mo]
theorem IsSmoothOnUpperHalfPlane.smul {f : ℍ → ℂ} (h : IsSmoothOnUpperHalfPlane f) : IsSmoothOnUpperHalfPlane fun z => f (g • z) := by
  have c : ContDiffOn ℝ ∞ (mo g) {z | 0 < z.im} := by
    have a : ContDiffOn ℝ ∞ (num g) {z | 0 < z.im} := by unfold num; fun_prop
    have b : ContDiffOn ℝ ∞ (denom g) {z | 0 < z.im} := by unfold denom; fun_prop
    exact (a.mul (b.inv fun w hw => denom_ne_zero_of_im g (ne_of_gt hw))).congr
      fun w _ => div_eq_mul_inv _ _
  refine (h.comp c fun w hw => ?_).congr fun w hw => ?_
  · show 0 < (mo g w).im
    rw [moebius_eq_smul_ofComplex hg hw]; exact (g • ofComplex w).im_pos
  · simp only [Function.comp_apply, moebius_eq_smul_ofComplex hg hw, ofComplex_apply]
omit hg in
theorem hasDerivAt_mo (z : ℍ) : HasDerivAt (mo g) (mo' g z) z := by
  have h := denom_ne_zero g z
  have a : HasDerivAt (num g) (g 0 0 * 1) z := ((hasDerivAt_id (z : ℂ)).const_mul (g 0 0 : ℂ)).add_const (g 0 1 : ℂ)
  have b : HasDerivAt (denom g) (g 1 0 * 1) z := ((hasDerivAt_id (z : ℂ)).const_mul (g 1 0 : ℂ)).add_const (g 1 1 : ℂ)
  refine (a.div b h).congr_deriv (Eq.symm ?_)
  rw [mo', det_fin_two]; congr 1; simp [num, denom]; ring
theorem directionalDeriv_comp_smul {f : ℍ → ℂ} (h : IsSmoothOnUpperHalfPlane f) (u : ℂ) : dd u (fun z => f (g • z)) = fun z : ℍ =>
    (mo' g z * u).re * dd 1 f (g • z) + (mo' g z * u).im * dd Complex.I f (g • z) := by
  ext z
  have e0 : mo g z = (g • z : ℍ) := by rw [moebius_eq_smul_ofComplex hg z.im_pos, ofComplex_apply]
  have d := ((h.at (g • z).im_pos).differentiableAt (by simp)).hasFDerivAt
  have l : HasDerivAt (fun t : ℝ => mo g (z + t * u)) (mo' g z * u) 0 := by
    have := (hasDerivAt_mo (g := g) z).complexToReal_fderiv.comp_hasDerivAt_of_eq 0 (line_deriv z u) (by simp)
    exact this.congr_deriv (by simp)
  have k := d.comp_hasDerivAt_of_eq 0 l (by simp [e0])
  have e : (fun t : ℝ => f (g • ofComplex (z + t * u))) =ᶠ[𝓝 0]
      (f ∘ ofComplex) ∘ fun t : ℝ => mo g (z + t * u) :=
    (ev_line z u).mono fun t ht => by simp only [Function.comp_apply, moebius_eq_smul_ofComplex hg ht, ofComplex_apply]
  rw [dd, e.deriv_eq, k.deriv, directionalDeriv_eq_fderiv h, directionalDeriv_eq_fderiv h]
  generalize mo' g z * u = c
  conv_lhs => rw [show c = c.re • (1 : ℂ) + c.im • Complex.I by simp]
  rw [map_add, map_smul, map_smul]; simp
omit hg in
theorem mo'_line (z : ℍ) : ∃ q : ℂ, ∀ u : ℂ,
    HasDerivAt (fun t : ℝ => mo' g (ofComplex (z + t * u)) * u) (q * u * u) 0 := by
  have d : DifferentiableAt ℂ (mo' g) z := by
    unfold mo' denom
    exact DifferentiableAt.div (by fun_prop) (by fun_prop) (pow_ne_zero 2 (denom_ne_zero g z))
  refine ⟨deriv (mo' g) z, fun u => ?_⟩
  have := d.hasDerivAt.complexToReal_fderiv.comp_hasDerivAt_of_eq 0 (line_deriv z u) (by simp)
  refine HasDerivAt.mul_const (HasDerivAt.congr_of_eventuallyEq (by simpa using this) ?_) u
  exact (ev_line z u).mono fun t ht => by simp only [coe_ofComplex_of_im_pos ht]; rfl
theorem lap_smul {f : ℍ → ℂ} (h : IsSmoothOnUpperHalfPlane f) (z : ℍ) : hyperbolicLaplacian (fun z => f (g • z)) z = hyperbolicLaplacian f (g • z) := by
  obtain ⟨q, hq⟩ := mo'_line (g := g) z
  have key (u : ℂ) : dd u (dd u fun z => f (g • z)) z =
      ((q * u * u).re * dd 1 f (g • z) + (mo' g z * u).re * dd u (fun z => dd 1 f (g • z)) z) +
      ((q * u * u).im * dd Complex.I f (g • z) +
        (mo' g z * u).im * dd u (fun z => dd Complex.I f (g • z)) z) := by
    rw [directionalDeriv_comp_smul hg h]
    have r := (Complex.ofRealCLM.comp Complex.reCLM).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hq u)
    have i := (Complex.ofRealCLM.comp Complex.imCLM).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hq u)
    have := (r.mul (((h.dd 1).smul hg).hd u z)).add (i.mul (((h.dd Complex.I).smul hg).hd u z))
    refine this.deriv.trans ?_
    simp
  have n := normSq_denom_pos g z.im_pos.ne'
  have m : (mo' g z).re ^ 2 + (mo' g z).im ^ 2 = (g.val.det / Complex.normSq (denom g z)) ^ 2 := by
    rw [sq, sq, ← Complex.normSq_apply, mo']; simp [sq, div_mul_div_comm]
  have i : (g • z).im = g.val.det / Complex.normSq (denom g z) * z.im := by
    rw [UpperHalfPlane.im_smul_eq_div_normSq, GeneralLinearGroup.val_det_apply, abs_of_pos hg]; ring
  have m' := congrArg ((↑) : ℝ → ℂ) m
  rw [hyperbolicLaplacian, hyperbolicLaplacian, key, key, directionalDeriv_comp_smul hg (h.dd 1), directionalDeriv_comp_smul hg (h.dd 1), directionalDeriv_comp_smul hg (h.dd _),
    directionalDeriv_comp_smul hg (h.dd _), i, Complex.ofReal_mul, mul_pow, ← Complex.ofReal_pow (_ / _), ← m']
  simp
  ring
end MaassForm
