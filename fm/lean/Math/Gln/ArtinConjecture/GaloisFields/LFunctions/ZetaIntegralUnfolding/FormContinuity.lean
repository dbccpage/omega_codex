import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralUnfolding.LatticeSumIntegrable
import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralUnfolding.LatticeSumDecay
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Filter Topology
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ThetaIntegralUnfolding
open ArtinGalois.Z


lemma hermitianMatrix_zero₄ {n : ℕ} : hm (0 : Fin n → Fin n → ℝ) = 0 := by
  ext a b; simp [hm]

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

lemma form_smul (X : Setup K N) (x x0 : X.H) (t : ℝ) : X.form x (t • x0) = t • X.form x x0 := by
  ext i j
  simp only [Setup.form, Matrix.of_apply, Pi.smul_apply, hermitianMatrix_smul_eq, Matrix.smul_apply]
  split_ifs
  · simp only [smul_eq_mul, Complex.real_smul]; ring
  · simp

lemma dform_aff (X : Setup K N) (x x0 : X.H) (w : X.H × X.H) (t : ℝ) :
    X.formDerivative x (t • x0) w = X.formDerivative x 0 w + t • (X.formDerivative x x0 w - X.formDerivative x 0 w) := by
  ext i j
  simp only [Setup.formDerivative, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, hermitianMatrix_smul_eq, hermitianMatrix_zero₄]
  split_ifs
  · simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, Complex.real_smul]; ring
  · simp

lemma coneDet_smul_card (X : Setup K N) (x : X.H) (t : ℝ) : X.detProduct₂ (t • x) = t ^ (N * X.Φ.card) * X.detProduct₂ x := by
  unfold Setup.detProduct₂
  simp only [Pi.smul_apply, hermitianMatrix_smul_eq, Matrix.det_smul, Fintype.card_fin]
  have e : ∀ z : ℂ, ((t : ℂ) ^ N * z).re = t ^ N * z.re := fun z => by
    rw [show (t : ℂ) ^ N = ((t ^ N : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  simp only [e, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe, pow_mul]

lemma inv_contOn (X : Setup K N) (σ : X.Φ) : ContinuousOn (fun x : X.H => (hm (x σ))⁻¹) X.cone := by
  intro x hx
  have h1 : Continuous (fun x : X.H => hm (x σ)) := (continuous_hm_coords (N := N)).comp (continuous_apply σ)
  exact ContinuousAt.comp_continuousWithinAt (f := fun x : X.H => hm (x σ)) (x := x)
    (inv_cont _ (det_hm_ne_zero_of_mem_cone X x hx σ)) h1.continuousWithinAt

def dG (X : Setup K N) (p : X.H × X.H × (X.H × X.H)) (I : X.Φ → Matrix (Fin N) (Fin N) ℂ) : X.ι → X.ι → ℂ :=
  fun i j => if i.1 = j.1 then hm (p.2.2.2 i.1) i.2.2 j.2.2 * I i.1 j.2.1 i.2.1 -
    hm (p.2.1 i.1) i.2.2 j.2.2 * (I i.1 * hm (p.2.2.1 i.1) * I i.1) j.2.1 i.2.1 else 0

lemma continuous_differentialWithInverse (X : Setup K N) : Continuous fun q : (X.H × X.H × (X.H × X.H)) × (X.Φ → Matrix (Fin N) (Fin N) ℂ) =>
    dG X q.1 q.2 := by
  have hh : Continuous (fun x : Fin N → Fin N → ℝ => hm x) := continuous_hm_coords
  refine continuous_pi fun i => continuous_pi fun j => ?_
  unfold dG
  split_ifs
  · fun_prop
  · fun_prop

lemma dform_contOn (X : Setup K N) : ContinuousOn (fun p : X.H × X.H × (X.H × X.H) => X.formDerivative p.1 p.2.1 p.2.2)
    (X.cone ×ˢ Set.univ) := by
  have hI : ContinuousOn (fun p : X.H × X.H × (X.H × X.H) => fun σ : X.Φ => (hm (p.1 σ))⁻¹) (X.cone ×ˢ Set.univ) :=
    continuousOn_pi.2 fun σ => (inv_contOn X σ).comp continuousOn_fst fun p hp => hp.1
  have h := (continuous_differentialWithInverse X).comp_continuousOn (continuousOn_id.prodMk hI)
  refine h.congr fun p _ => ?_
  rfl

def fG (X : Setup K N) (x' : X.H) (I : X.Φ → Matrix (Fin N) (Fin N) ℂ) : X.ι → X.ι → ℂ :=
  fun i j => if i.1 = j.1 then hm (x' i.1) i.2.2 j.2.2 * I i.1 j.2.1 i.2.1 else 0

lemma form_contOn (X : Setup K N) : ContinuousOn (fun p : X.H × X.H => (X.form p.1 p.2 : X.ι → X.ι → ℂ))
    (X.cone ×ˢ Set.univ) := by
  have hh : Continuous (fun x : Fin N → Fin N → ℝ => hm x) := continuous_hm_coords
  have hG : Continuous fun q : (X.H × X.H) × (X.Φ → Matrix (Fin N) (Fin N) ℂ) => fG X q.1.2 q.2 := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    unfold fG
    split_ifs
    · fun_prop
    · fun_prop
  have hI : ContinuousOn (fun p : X.H × X.H => fun σ : X.Φ => (hm (p.1 σ))⁻¹) (X.cone ×ˢ Set.univ) :=
    continuousOn_pi.2 fun σ => (inv_contOn X σ).comp continuousOn_fst fun p hp => hp.1
  refine (hG.comp_continuousOn (continuousOn_id.prodMk hI)).congr fun p _ => ?_
  rfl

def dlogWithInverse (X : Setup K N) (v : X.H) (I : X.Φ → Matrix (Fin N) (Fin N) ℂ) : ℂ := ∑ σ, (I σ * hm (v σ)).trace

lemma dlog_contOn (X : Setup K N) : ContinuousOn (fun p : X.H × X.H => X.dlog p.1 p.2) (X.cone ×ˢ Set.univ) := by
  have hh : Continuous (fun x : Fin N → Fin N → ℝ => hm x) := continuous_hm_coords
  have hG : Continuous fun q : (X.H × X.H) × (X.Φ → Matrix (Fin N) (Fin N) ℂ) => dlogWithInverse X q.1.2 q.2 := by
    unfold dlogWithInverse Matrix.trace Matrix.diag
    fun_prop
  have hI : ContinuousOn (fun p : X.H × X.H => fun σ : X.Φ => (hm (p.1 σ))⁻¹) (X.cone ×ˢ Set.univ) :=
    continuousOn_pi.2 fun σ => (inv_contOn X σ).comp continuousOn_fst fun p hp => hp.1
  refine (hG.comp_continuousOn (continuousOn_id.prodMk hI)).congr fun p _ => ?_
  rfl

end ArtinGaloisProofs.ThetaIntegralUnfolding
