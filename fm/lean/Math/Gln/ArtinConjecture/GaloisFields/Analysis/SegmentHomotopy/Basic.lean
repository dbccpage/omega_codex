import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.SegmentHomotopy
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.ConeGeometry
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z6seg
open ArtinGalois.Z ArtinGalois.ConeSegmentHomotopy

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

lemma hermitianMatrix_map_add₂ (x y : Fin N → Fin N → ℝ) : hm (x + y) = hm x + hm y := by
  ext a b; simp only [hm, Matrix.of_apply, Pi.add_apply, Matrix.add_apply]; push_cast; ring

lemma hermitianMatrix_map_smul₂ (c : ℝ) (x : Fin N → Fin N → ℝ) : hm (c • x) = (c : ℂ) • hm x := by
  ext a b; simp only [hm, Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring

lemma hermitianCoords_map_add₃ (u v : Matrix (Fin N) (Fin N) ℂ) : un (u + v) = un u + un v := by
  funext a b; simp only [un, Matrix.add_apply, Pi.add_apply, Complex.add_re, Complex.add_im]; ring

lemma hermitianCoords_map_smul (c : ℝ) (u : Matrix (Fin N) (Fin N) ℂ) : un ((c : ℂ) • u) = c • un u := by
  funext a b; simp only [un, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul]; ring

variable (X : Setup K N)

lemma cone_convex : Convex ℝ X.cone := by
  intro x hx y hy a b ha hb hab σ
  have e : hm ((a • x + b • y) σ) = (a : ℂ) • hm (x σ) + (b : ℂ) • hm (y σ) := by
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hermitianMatrix_map_add₂, hermitianMatrix_map_smul₂, hermitianMatrix_map_smul₂]
  rw [e]
  by_cases ha' : 0 < a
  · exact ((hx σ).smul (by exact_mod_cast ha')).add_posSemidef ((hy σ).posSemidef.smul (by exact_mod_cast hb))
  · have hb' : 0 < b := by linarith [le_antisymm (not_lt.mp ha') ha]
    exact Matrix.PosDef.posSemidef_add ((hx σ).posSemidef.smul (by exact_mod_cast ha)) ((hy σ).smul (by exact_mod_cast hb'))

lemma cone_smul {x : X.H} (hx : x ∈ X.cone) {r : ℝ} (hr : 0 < r) : r • x ∈ X.cone := fun σ => by
  rw [Pi.smul_apply, hermitianMatrix_map_smul₂]; exact (hx σ).smul (by exact_mod_cast hr)

lemma seg_mem {z : X.H × X.H} (hz : z ∈ X.cone ×ˢ X.cone) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (1 - t) • z.2 + t • z.1 ∈ X.cone :=
  cone_convex X hz.2 hz.1 (by linarith [ht.2]) ht.1 (by ring)

def actLin (g : GL (Fin N) K) : X.H →ₗ[ℝ] X.H where
  toFun := X.act g
  map_add' x y := by
    funext σ; simp only [Setup.act, Pi.add_apply, hermitianMatrix_map_add₂, mul_add, add_mul, hermitianCoords_map_add₃]
  map_smul' c x := by
    funext σ; simp only [Setup.act, Pi.smul_apply, hermitianMatrix_map_smul₂, Matrix.mul_smul, Matrix.smul_mul, hermitianCoords_map_smul,
      RingHom.id_apply]

lemma actLin_apply (g : GL (Fin N) K) (x : X.H) : actLin X g x = X.act g x := rfl

def SegmentInterpolationMap (t : ℝ) : X.H × X.H →L[ℝ] X.H :=
  t • ContinuousLinearMap.fst ℝ X.H X.H + (1 - t) • ContinuousLinearMap.snd ℝ X.H X.H

def FstSubSnd : X.H × X.H →L[ℝ] X.H := ContinuousLinearMap.fst ℝ X.H X.H - ContinuousLinearMap.snd ℝ X.H X.H

lemma Lt_apply (t : ℝ) (z : X.H × X.H) : SegmentInterpolationMap X t z = (1 - t) • z.2 + t • z.1 := by
  simp [SegmentInterpolationMap, add_comm]

lemma fstSubSnd_apply (z : X.H × X.H) : FstSubSnd X z = z.1 - z.2 := by simp [FstSubSnd]

lemma Lt_mem {z : X.H × X.H} (hz : z ∈ X.cone ×ˢ X.cone) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    SegmentInterpolationMap X t z ∈ X.cone := by rw [Lt_apply]; exact seg_mem X hz ht

lemma norm_Lt_le {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : ‖SegmentInterpolationMap X t‖ ≤ 1 := by
  unfold SegmentInterpolationMap
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (by linarith [ht.2])]
  have h1 := ContinuousLinearMap.norm_fst_le ℝ X.H X.H
  have h2 := ContinuousLinearMap.norm_snd_le ℝ X.H X.H
  nlinarith [ht.1, ht.2]

lemma continuous_Lt : Continuous (SegmentInterpolationMap X) := by
  unfold SegmentInterpolationMap; fun_prop

section gen
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def ig {m : ℕ} (A : X.H → X.H [⋀^Fin (m + 1)]→L[ℝ] F) (t : ℝ) (z : X.H × X.H) :
    (X.H × X.H) [⋀^Fin m]→L[ℝ] F :=
  ContinuousAlternatingMap.compContinuousLinearMapCLM (SegmentInterpolationMap X t) ((A (SegmentInterpolationMap X t z)).curryLeft (FstSubSnd X z))

lemma ig_apply_eq_vecCons {m : ℕ} (A : X.H → X.H [⋀^Fin (m + 1)]→L[ℝ] F) (t : ℝ) (z : X.H × X.H) (v : Fin m → X.H × X.H) :
    ig X A t z v = A (SegmentInterpolationMap X t z) (Matrix.vecCons (FstSubSnd X z) fun i => SegmentInterpolationMap X t (v i)) := by
  simp [ig]; rfl

lemma continuousOn_ig_Icc {m : ℕ} {A : X.H → X.H [⋀^Fin (m + 1)]→L[ℝ] F} (hA : ContinuousOn A X.cone)
    {z : X.H × X.H} (hz : z ∈ X.cone ×ˢ X.cone) :
    ContinuousOn (fun t => ig X A t z) (Set.Icc (0:ℝ) 1) := by
  have hC : Continuous fun t => ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin m) (F := F) (SegmentInterpolationMap X t) :=
    ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.comp (continuous_Lt X)
  have hA' : ContinuousOn (fun t => A (SegmentInterpolationMap X t z)) (Set.Icc (0:ℝ) 1) :=
    hA.comp ((continuous_Lt X).clm_apply continuous_const).continuousOn fun t ht => Lt_mem X hz ht
  have hB : ContinuousOn (fun t => (A (SegmentInterpolationMap X t z)).curryLeft (FstSubSnd X z)) (Set.Icc (0:ℝ) 1) :=
    ((ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := X.H) (F := F) (n := m)).continuous.comp_continuousOn hA').clm_apply
      continuousOn_const
  exact hC.continuousOn.clm_apply hB

lemma homotopy_integrand_integrable {m : ℕ} {A : X.H → X.H [⋀^Fin (m + 1)]→L[ℝ] F} (hA : ContinuousOn A X.cone)
    {z : X.H × X.H} (hz : z ∈ X.cone ×ˢ X.cone) :
    Integrable (fun t => ig X A t z) (volume.restrict (Set.Ioc (0:ℝ) 1)) :=
  ((continuousOn_ig_Icc X hA hz).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self

end gen

lemma segΩ_eq {m : ℕ} (η : X.ValuedDifferentialForm (m + 1)) (a : FiniteAdelicGeneralLinear₂ K N) (z : X.H × X.H) :
    segΩ X η a z = ∫ t in Set.Ioc (0:ℝ) 1, ig X (η · a) t z := by
  rw [segΩ, intervalIntegral.integral_of_le zero_le_one]
  congr 1; funext t
  rw [ig, Lt_apply, fstSubSnd_apply]; rfl

lemma int_apply {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {μ : Measure ℝ} {f : ℝ → E [⋀^Fin m]→L[ℝ] F} (hf : Integrable f μ)
    (v : Fin m → E) : (∫ t, f t ∂μ) v = ∫ t, f t v ∂μ :=
  ((ContinuousAlternatingMap.apply ℝ E F v).integral_comp_comm hf).symm

lemma int_eval {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure ℝ} {f : ℝ → E [⋀^Fin m]→L[ℝ] F} (hf : Integrable f μ)
    (v : Fin m → E) : Integrable (fun t => f t v) μ :=
  (ContinuousAlternatingMap.apply ℝ E F v).integrable_comp hf

end ArtinGaloisProofs.z6seg
