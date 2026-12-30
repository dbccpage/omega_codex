import Gln.ArtinConjecture.GaloisFields.Analysis.RayForm.Multilinearity
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGalois.RayForm
open ArtinGalois.Z
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

lemma fm_add_right (X : Setup K N) (x y y' : X.H) : fm X x (y + y') = fm X x y + fm X x y' := by
  funext i j
  simp only [fm, Setup.form, Matrix.of_apply, Pi.add_apply, hmR_add, Matrix.add_apply]
  split_ifs <;> ring

lemma fm_smul_right (X : Setup K N) (x y : X.H) (c : ℝ) : fm X x (c • y) = c • fm X x y := fm_smul_right₂ X x y c

lemma fm_zero_right (X : Setup K N) (x : X.H) : fm X x 0 = 0 := by
  funext i j
  simp only [fm, Setup.form, Matrix.of_apply, Pi.zero_apply, hmR_zero, Matrix.zero_apply, zero_mul]
  split_ifs <;> rfl

lemma dform_fst_add (X : Setup K N) (x y y' e : X.H) :
    X.formDerivative x (y + y') (e, 0) = X.formDerivative x y (e, 0) + X.formDerivative x y' (e, 0) := by
  funext i j
  simp only [Setup.formDerivative, Pi.add_apply, hmR_add, Pi.zero_apply, hmR_zero, Matrix.zero_apply, zero_mul, zero_sub,
    Matrix.add_apply]
  split_ifs <;> ring

lemma dform_fst_smul (X : Setup K N) (x y e : X.H) (c : ℝ) :
    X.formDerivative x (c • y) (e, 0) = c • X.formDerivative x y (e, 0) := ArtinGaloisProofs.ThetaIntegralHolomorphy.dform_fst X x y e c

lemma dform_fst_zero (X : Setup K N) (x e : X.H) : X.formDerivative x 0 (e, 0) = 0 := by
  funext i j
  simp only [Setup.formDerivative, Pi.zero_apply, hmR_zero, Matrix.zero_apply, zero_mul, sub_zero]
  split_ifs <;> rfl

lemma dform_snd_any (X : Setup K N) (x y y' v : X.H) : X.formDerivative x y (0, v) = X.formDerivative x y' (0, v) := by
  funext i j
  simp only [Setup.formDerivative, Pi.zero_apply, hmR_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply, mul_zero,
    sub_zero]

abbrev EEi (X : Setup K N) : Type := (X.ι → X.ι → ℂ) × (X.ι → X.ι → X.ι → ℂ)

def RayFormAffineMap (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (e' : Fin X.q → X.H) (x : X.H) (u : Fin X.q' → X.H)
    (x' : X.H) : EEi X := (fm X x x', RayFormVectors X b e' x x' u)

def AwL (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (e' : Fin X.q → X.H) (x y : X.H) :
    X.ι → X.ι → X.ι → ℂ := fun i =>
  Sum.elim (fun j => X.formDerivative x y (e' j, 0)) (Sum.elim (fun _ => 0) fun _ => fm X x y) (b i)

def LinM (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (e' : Fin X.q → X.H) (x : X.H) :
    X.H →L[ℝ] EEi X := LinearMap.toContinuousLinearMap
  { toFun := fun y => (fm X x y, AwL X b e' x y)
    map_add' := fun y y' => by
      refine Prod.ext (fm_add_right X x y y') ?_
      funext i
      simp only [AwL, Prod.snd_add, Pi.add_apply]
      rcases b i with j | j | _
      · exact dform_fst_add X x y y' (e' j)
      · simp
      · exact fm_add_right X x y y'
    map_smul' := fun c y => by
      refine Prod.ext (fm_smul_right X x y c) ?_
      funext i
      simp only [AwL, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]
      rcases b i with j | j | _
      · exact dform_fst_smul X x y (e' j) c
      · simp
      · exact fm_smul_right X x y c }

lemma Lt_dec (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (e' : Fin X.q → X.H) (x : X.H)
    (u : Fin X.q' → X.H) (x' : X.H) : RayFormAffineMap X b e' x u x' = RayFormAffineMap X b e' x u 0 + LinM X b e' x x' := by
  refine Prod.ext ?_ ?_
  · show fm X x x' = fm X x 0 + fm X x x'
    rw [fm_zero_right, zero_add]
  · show RayFormVectors X b e' x x' u = RayFormVectors X b e' x 0 u + AwL X b e' x x'
    funext i
    simp only [RayFormVectors, AwL, Pi.add_apply]
    rcases b i with j | j | _
    · simp only [Sum.elim_inl]; rw [dform_fst_zero, zero_add]
    · simp only [Sum.elim_inr, Sum.elim_inl, add_zero]; exact dform_snd_any X x x' 0 (u j)
    · simp only [Sum.elim_inr]; rw [fm_zero_right, zero_add]

section itd
variable {E G F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma norm_iteratedFDeriv_comp_affine_le (R : G → F) {s : Set G} (hs : IsOpen s) (hR : ContDiffOn ℝ ∞ R s) (c : G) (g : E →L[ℝ] G)
    {x : E} (hx : c + g x ∈ s) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun y => R (c + g y)) x‖ ≤ ‖iteratedFDeriv ℝ k R (c + g x)‖ * ‖g‖ ^ k := by
  set R' : G → F := fun z => R (z + c)
  set s' : Set G := (fun z => z + c) ⁻¹' s
  have hs' : IsOpen s' := hs.preimage (continuous_id.add continuous_const)
  have hR' : ContDiffOn ℝ ∞ R' s' :=
    hR.comp (contDiff_id.add contDiff_const).contDiffOn (fun z hz => hz)
  have hgs : IsOpen (g ⁻¹' s') := hs'.preimage g.continuous
  have hxs : x ∈ g ⁻¹' s' := by show g x + c ∈ s; rwa [add_comm]
  have e1 : (fun y => R (c + g y)) = R' ∘ g := by
    funext y; simp only [R', Function.comp_apply, add_comm]
  rw [e1, ← iteratedFDerivWithin_of_isOpen k hgs hxs,
    g.iteratedFDerivWithin_comp_right hR' hs'.uniqueDiffOn hgs.uniqueDiffOn hxs (by exact_mod_cast le_top),
    iteratedFDerivWithin_of_isOpen k hs' hxs]
  have e2 : iteratedFDeriv ℝ k R' (g x) = iteratedFDeriv ℝ k R (g x + c) := iteratedFDeriv_comp_add_right k c (g x)
  rw [e2, add_comm (g x) c]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp

end itd

end ArtinGalois.RayForm
