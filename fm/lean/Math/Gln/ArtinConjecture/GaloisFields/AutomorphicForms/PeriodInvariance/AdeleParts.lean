import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.StandardConjugation
import Gln.ArtinConjecture.GaloisFields.TraceFormula.KernelUnfolding.DeterminantInvariant
set_option autoImplicit false
open NumberField MeasureTheory NumberField.InfinitePlace NumberField.InfinitePlace.Completion IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PeriodTestFunction
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter DworkFamily.St

set_option linter.unusedSectionVars false
section selfDualEulerProduct_of_whittakerL1Bound
variable {k : Fld} [NumberField k] [IsCMField k]

def pI : RamanujanSelberg.Ad k →+* InfiniteAdeleRing k := RingHom.fst _ _
def pF : RamanujanSelberg.Ad k →+* FiniteAdeleRing (𝓞 k) k := RingHom.snd _ _

theorem ad_ext {x y : RamanujanSelberg.Ad k} (h1 : pI x = pI y) (h2 : pF x = pF y) : x = y := Prod.ext h1 h2
def pw (w : InfinitePlace k) : RamanujanSelberg.Ad k →+* w.Completion :=
  (Pi.evalRingHom (fun v : InfinitePlace k => v.Completion) w).comp pI
theorem ad_ext' {x y : RamanujanSelberg.Ad k} (h1 : ∀ w, pw w x = pw w y) (h2 : pF x = pF y) : x = y := Prod.ext (funext h1) h2

def e0 : RamanujanSelberg.Ad k := (1, 0)

theorem pI_e0 : pI (e0 (k := k)) = 1 := rfl
theorem pw_apply_e0 (w : InfinitePlace k) : pw w (e0 (k := k)) = 1 := rfl
theorem pF_apply_e0 : pF (e0 (k := k)) = 0 := rfl

def U (r : ℝ) : RamanujanSelberg.Ad k := (fun w => (ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).symm (r : ℂ), 0)

theorem pI_U (r : ℝ) (w : InfinitePlace k) :
    pw w (U (k := k) r) = (ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).symm (r : ℂ) := rfl
theorem pF_apply_U (r : ℝ) : pF (U (k := k) r) = 0 := rfl

theorem U_cont : Continuous (U (k := k)) := by
  refine Continuous.prodMk (continuous_pi fun w => ?_) continuous_const
  exact (isometryEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).symm.continuous.comp
    Complex.continuous_ofReal

theorem U_rat (q : ℚ) : U (k := k) (q : ℝ) = e0 * algebraMap k (RamanujanSelberg.Ad k) (q : k) := by
  refine ad_ext' (fun w => ?_) ?_
  · rw [map_mul, pw_apply_e0, one_mul, pI_U, Complex.ofReal_ratCast, map_ratCast]
    show _ = algebraMap k w.Completion (q : k)
    rw [map_ratCast]
  · rw [map_mul, pF_apply_e0, zero_mul, pF_apply_U]

theorem c_snd (hConj : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : ArtinGalois.AutomorphicAnalyticInputs.IsConj c) (x : RamanujanSelberg.Ad k)
    (hx : pF x = 0) : pF (c x) = 0 := by
  obtain ⟨-, hn⟩ := hConj k c hc
  refine FiniteAdeleRing.ext k fun w => ?_
  have h1 := hn x w
  have h2 : x.2 = 0 := hx
  rw [h2] at h1
  refine norm_eq_zero.1 (h1.trans ?_)
  rw [norm_eq_zero]
  rfl

theorem c_e0 (hConj : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : ArtinGalois.AutomorphicAnalyticInputs.IsConj c) :
    c e0 = e0 := by
  obtain ⟨hcc, -⟩ := hConj k c hc
  refine ad_ext' (fun w => ?_) (by rw [c_snd hConj c hc e0 rfl, pF_apply_e0])
  let p : RamanujanSelberg.Ad k := (Pi.single w 1, 0)
  have hy2 : pF (c p) = 0 := c_snd hConj c hc p rfl
  have hye : c p * e0 = c p := ad_ext (by rw [map_mul, pI_e0, mul_one]) (by rw [map_mul, pF_apply_e0, mul_zero, hy2])
  have h1 : p = p * c e0 := by
    conv_lhs => rw [← hcc p, ← hye, map_mul, hcc p]
  have h2 := congrArg (fun x : RamanujanSelberg.Ad k => pw w x) h1
  simp only [map_mul] at h2
  have hp : pw w p = 1 := by show (Pi.single w 1 : InfiniteAdeleRing k) w = 1; exact Pi.single_eq_same _ _
  rw [hp, one_mul] at h2
  rw [← h2, pw_apply_e0]

theorem c_U (hConj : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : ArtinGalois.AutomorphicAnalyticInputs.IsConj c) (r : ℝ) :
    c (U r) = U r := by
  have H := Rat.denseRange_cast.equalizer (hc.1.comp U_cont) U_cont (funext fun q : ℚ => by
    show c (U (q : ℝ)) = U (q : ℝ)
    rw [U_rat, map_mul, c_e0 hConj c hc, hc.2, map_ratCast])
  exact congrFun H r

def zA (r : ℝ) : RamanujanSelberg.Ad k := U r + (1 - e0)

theorem infiniteComponent_realAdele (r : ℝ) (w : InfinitePlace k) :
    pw w (zA (k := k) r) = (ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).symm (r : ℂ) := by
  rw [zA, map_add, map_sub, map_one, pw_apply_e0, sub_self, add_zero, pI_U]
theorem pF_apply_zA (r : ℝ) : pF (zA (k := k) r) = 1 := by
  rw [zA, map_add, map_sub, map_one, pF_apply_e0, sub_zero, pF_apply_U, zero_add]

theorem auxiliaryElement_mul (r s : ℝ) : zA (k := k) r * zA s = zA (r * s) := by
  refine ad_ext' (fun w => ?_) ?_
  · rw [map_mul, infiniteComponent_realAdele, infiniteComponent_realAdele, infiniteComponent_realAdele, Complex.ofReal_mul, map_mul]
  · rw [map_mul, pF_apply_zA, pF_apply_zA, pF_apply_zA, mul_one]

theorem zA_apply_one : zA (k := k) 1 = 1 := by
  refine ad_ext' (fun w => ?_) ?_
  · rw [infiniteComponent_realAdele, Complex.ofReal_one, map_one, map_one]
  · rw [pF_apply_zA, map_one]

def realIdele₂ (r : ℝ) (hr : r ≠ 0) : (RamanujanSelberg.Ad k)ˣ :=
  ⟨zA r, zA r⁻¹, by rw [auxiliaryElement_mul, mul_inv_cancel₀ hr, zA_apply_one], by rw [auxiliaryElement_mul, inv_mul_cancel₀ hr, zA_apply_one]⟩

theorem conj_realIdele (hConj : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : ArtinGalois.AutomorphicAnalyticInputs.IsConj c) (r : ℝ) (hr : r ≠ 0) :
    c (realIdele₂ (k := k) r hr).val = (realIdele₂ r hr).val := by
  show c (U r + (1 - e0)) = U r + (1 - e0)
  rw [map_add, map_sub, map_one, c_U hConj c hc, c_e0 hConj c hc]

theorem nA_apply_zU (r : ℝ) (hr : 0 < r) :
    ArtinGaloisProofs.IdeleNormCharacters₂.nA (realIdele₂ (k := k) r hr.ne') = r ^ (2 * Fintype.card (InfinitePlace k)) := by
  have hf : ArtinGaloisProofs.IdeleNormCharacters₂.fin (realIdele₂ (k := k) r hr.ne') = 1 := by
    ext1
    exact pF_apply_zA r
  rw [ArtinGaloisProofs.IdeleNormCharacters₂.nA, hf, AutomorphicRepresentationsGL.finiteIdelicNorm_one, mul_one, pow_mul, ← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun w _ => ?_
  have hw : IsComplex w := IsTotallyComplex.isComplex w
  rw [hw.mult_eq_two]
  congr 1
  show ‖pw w (zA (k := k) r)‖ = r
  rw [infiniteComponent_realAdele, ← (isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _)]
  have : extensionEmbedding w ((ringEquivComplexOfIsComplex hw).symm (r : ℂ)) = (r : ℂ) :=
    (ringEquivComplexOfIsComplex hw).apply_symm_apply _
  rw [this, Complex.norm_real, Real.norm_of_nonneg hr.le]
end selfDualEulerProduct_of_whittakerL1Bound
end ArtinGaloisProofs.PeriodTestFunction
