import Gln.ArtinConjecture.GaloisFields.Parts.Part10
import Gln.ArtinConjecture.GaloisFields.LFunctions.MeanValues.BasicEstimates
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.TraceWeightEstimate
open ArtinGalois.AW ArtinGalois.AW.Places

def xf {B : Base} (W : TowerWithFamilies B) (i : W.Fam) (p : B.P) (h : grp W.n (B.split (pl p))) : ℂ :=
  ((if B.split (pl p) then
      (if p.1.2.1 then conj ((((W.ζ i (pl p) : ℂ) • h.val.val) ^ deg p).trace)
        else (((W.ζ i (pl p) : ℂ) • h.val.val) ^ deg p).trace)
    else (h.val.val ^ deg p).trace) - mu p) / (Real.sqrt (deg p) : ℂ)

theorem x_eq_xf_apply_place {B : Base} (W : TowerWithFamilies B) (i : W.Fam) (p : B.P) (g : W.K) : W.x i p g = xf W i p (g (pl p)) := rfl

set_option maxHeartbeats 800000 in
theorem continuous_xf {B : Base} (W : TowerWithFamilies B) (i : W.Fam) (p : B.P) : Continuous (xf W i p) := by
  set n := W.n
  have hv : Continuous fun h : grp n (B.split (pl p)) => (h.val.val : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) :=
    Continuous.comp (continuous_subtype_val (p := fun M => M ∈ ArtinGalois.AW.OddUnitaryGroup n)) continuous_subtype_val
  have h1 : Continuous fun h : grp n (B.split (pl p)) =>
      ((((W.ζ i (pl p) : ℂ) • h.val.val) ^ deg p) : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ).trace :=
    Continuous.matrix_trace (Continuous.pow (f := fun h : grp n (B.split (pl p)) => (W.ζ i (pl p) : ℂ) • h.val.val)
      ((continuous_const (y := ((W.ζ i (pl p) : ℂ)))).smul hv) (deg p))
  have h2 : Continuous fun h : grp n (B.split (pl p)) =>
      ((h.val.val ^ deg p) : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ).trace :=
    Continuous.matrix_trace (Continuous.pow (f := fun h : grp n (B.split (pl p)) => h.val.val) hv (deg p))
  unfold xf
  split_ifs
  · exact ((Complex.continuous_conj.comp h1).sub continuous_const).div_const _
  · exact (h1.sub continuous_const).div_const _
  · exact (h2.sub continuous_const).div_const _

theorem norm_xf_le {B : Base} {c : Consts} {W : TowerWithFamilies B} (hW : W.Ax c) (i : W.Fam) (p : B.P)
    (h : grp W.n (B.split (pl p))) : ‖xf W i p h‖ ≤ W.N + 1 := by
  have hP := (ArtinGalois.MeanValueTheory.basicEstimates_holds).1.2.2.1 B c W hW.pl hW.a3
  have := ((hP.2 i).2.2.1 p (Function.update (fun _ => 1) (pl p) h)).2
  rw [x_eq_xf_apply_place, Function.update_self] at this
  exact this


theorem integrable_xf {B : Base} {c : Consts} {W : TowerWithFamilies B} (hW : W.Ax c) (i : W.Fam) (p : B.P) (μ : Measure (grp W.n (B.split (pl p))))
    [IsFiniteMeasure μ] : Integrable (xf W i p) μ :=
  Integrable.of_bound (continuous_xf W i p).aestronglyMeasurable (W.N + 1) (ae_of_all _ (norm_xf_le hW i p))

set_option maxHeartbeats 800000 in
theorem integral_xf_eq_zero (hT : ArtinGaloisProofs.TraceWeightEstimate.TrMean) (hWU : ArtinGalois.BaseChangeLemmaOfInputs.WeylSU) (hWS : ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic) {B : Base} {c : Consts}
    {W : TowerWithFamilies B} (hW : W.Ax c) (i : W.Fam) (p : B.P) (h2 : 2 * deg p ≤ W.n) :
    ∫ h, xf W i p h ∂(W.hμ (pl p)) = 0 := by
  haveI := hW.a3.prob (pl p)
  have hT' := hT hWU hWS W.n (B.split (pl p)) (deg p) p.1.2.2.pos h2 (W.hμ (pl p)) inferInstance (hW.a3.inv (pl p))
  set m := deg p with hm
  have hs0 : (Real.sqrt m : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero, Real.sqrt_eq_zero (by positivity)]
    exact_mod_cast p.1.2.2.pos.ne'
  set Tf : grp W.n (B.split (pl p)) → ℂ := fun h => (if B.split (pl p) then
      (if p.1.2.1 then conj ((((W.ζ i (pl p) : ℂ) • h.val.val) ^ m).trace)
        else (((W.ζ i (pl p) : ℂ) • h.val.val) ^ m).trace)
    else (h.val.val ^ m).trace) with hTf
  have hxf : xf W i p = fun h => (Tf h - mu p) / (Real.sqrt m : ℂ) := rfl
  have hTint : Integrable Tf (W.hμ (pl p)) := by
    have e : Tf = fun h => (Real.sqrt m : ℂ) * xf W i p h + mu p := by
      funext h; rw [hxf]; field_simp; ring
    rw [e]
    exact ((integrable_xf hW i p _).const_mul _).add (integrable_const _)
  have hsm : ∀ h : grp W.n (B.split (pl p)), (((W.ζ i (pl p) : ℂ) • h.val.val) ^ m).trace =
      (W.ζ i (pl p) : ℂ) ^ m * (h.val.val ^ m).trace := fun h => by
    rw [smul_pow, Matrix.trace_smul, smul_eq_mul]
  have hmean : ∫ h, Tf h ∂(W.hμ (pl p)) = mu p := by
    by_cases hs : B.split (pl p)
    · rw [if_pos hs] at hT'
      have hmu : mu p = 0 := by unfold mu; rw [if_neg (fun h => h.1 hs)]
      rw [hmu]
      have e0 : ∫ h, (((W.ζ i (pl p) : ℂ) • h.val.val) ^ m).trace ∂(W.hμ (pl p)) = 0 := by
        simp only [hsm]
        rw [integral_const_mul, hT', mul_zero]
      by_cases hb : p.1.2.1 = true
      · simp only [hTf, if_pos hs, if_pos hb]
        rw [integral_conj, e0, map_zero]
      · simp only [hTf, if_pos hs, if_neg hb]
        exact e0
    · rw [if_neg hs] at hT'
      simp only [hTf, if_neg hs]
      rw [hT']
      unfold mu
      by_cases ho : Odd m
      · rw [if_pos ho, if_pos ⟨hs, ho⟩]
      · rw [if_neg ho, if_neg (fun h => ho h.2)]
  rw [hxf, integral_div, integral_sub hTint (integrable_const _), integral_const, hmean]
  simp


theorem int_coord {B : Base} {c : Consts} {W : TowerWithFamilies B} (hW : W.Ax c) (v : B.V) (f : grp W.n (B.split v) → ℂ)
    (hf : Continuous f) : ∫ g, f (g v) ∂W.μK = ∫ h, f h ∂(W.hμ v) := by
  haveI : ∀ v, IsProbabilityMeasure (W.hμ v) := hW.a3.prob
  rw [← Measure.infinitePi_map_eval W.hμ v, integral_map (measurable_pi_apply v).aemeasurable hf.aestronglyMeasurable]
  rfl

theorem int_cross {B : Base} {c : Consts} {W : TowerWithFamilies B} (hW : W.Ax c) (v v' : B.V) (hvv : v ≠ v')
    (f : grp W.n (B.split v) → ℂ) (g : grp W.n (B.split v') → ℂ) (hf : Continuous f) (hg : Continuous g) :
    ∫ x, f (x v) * g (x v') ∂W.μK = (∫ h, f h ∂(W.hμ v)) * (∫ h, g h ∂(W.hμ v')) := by
  haveI : ∀ v, IsProbabilityMeasure (W.hμ v) := hW.a3.prob
  have hind := (iIndepFun_infinitePi (P := W.hμ) (X := fun v (h : grp W.n (B.split v)) => h)
    (fun v => measurable_id)).indepFun hvv
  have e := hind.integral_fun_comp_mul_comp (f := f) (g := g) (measurable_pi_apply v).aemeasurable
    (measurable_pi_apply v').aemeasurable hf.aestronglyMeasurable hg.aestronglyMeasurable
  rw [← int_coord hW v f hf, ← int_coord hW v' g hg]
  exact e

theorem integral_xf_eq_zero₂ (hT : ArtinGaloisProofs.TraceWeightEstimate.TrMean) (hWU : ArtinGalois.BaseChangeLemmaOfInputs.WeylSU) (hWS : ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic) {B : Base} {c : Consts}
    {W : TowerWithFamilies B} (hW : W.Ax c) (i : W.Fam) (p : B.P) (h2 : 2 * deg p ≤ W.n) :
    ∫ h, xf W i p h ∂(W.hμ (pl p)) = 0 := integral_xf_eq_zero hT hWU hWS hW i p h2

theorem cross0 (hT : ArtinGaloisProofs.TraceWeightEstimate.TrMean) (hWU : ArtinGalois.BaseChangeLemmaOfInputs.WeylSU) (hWS : ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic) {B : Base} {c : Consts}
    {W : TowerWithFamilies B} (hW : W.Ax c) (i : W.Fam) (p q : B.P) (h2 : 2 * deg p ≤ W.n) (hpq : pl p ≠ pl q) :
    ∫ g, W.x i p g * conj (W.x i q g) ∂W.μK = 0 := by
  have e := int_cross hW (pl p) (pl q) hpq (xf W i p) (fun h => conj (xf W i q h)) (continuous_xf W i p)
    (Complex.continuous_conj.comp (continuous_xf W i q))
  simp only [x_eq_xf_apply_place]
  rw [e, integral_xf_eq_zero hT hWU hWS hW i p h2, zero_mul]

end ArtinGaloisProofs.TraceWeightEstimate
