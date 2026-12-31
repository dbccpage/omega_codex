import Gln.ArtinConjecture.GaloisFields.Analysis.DifferentialForms.SimplexFaces
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open MeasureTheory Set ArtinGalois.Z
open scoped ContDiff
noncomputable section
namespace ArtinGaloisProofs.SimplexStokesLemmas

section sts
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem stokes_simplex (O : Set E) (hO : IsOpen O) (n : ℕ) (β : E → E [⋀^Fin n]→L[ℝ] ℂ)
    (c : (Fin (n + 1) → ℝ) → E) (hβ : ContDiffOn ℝ ∞ β O)
    (hc : ∀ t ∈ Setup.simp (n + 1), ContDiffAt ℝ ∞ c t ∧ c t ∈ O) :
    simplexFormIntegral (extDeriv β) c = ∑ j : Fin (n + 2), (-1) ^ j.val * simplexFormIntegral β (c ∘ face j) := by
  let e : Fin (n + 1) → (Fin (n + 1) → ℝ) := fun i => Pi.single i 1
  let om : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) [⋀^Fin n]→L[ℝ] ℂ :=
    fun t => (β (c t)).compContinuousLinearMap (fderiv ℝ c t)
  let g : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℂ := fun k t => om t (k.removeNth e)
  let g' : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℂ := fun k t => fderiv ℝ (g k) t (e k)
  have hβa : ∀ t ∈ Setup.simp (n + 1), ContDiffAt ℝ ∞ β (c t) := fun t ht =>
    hβ.contDiffAt (hO.mem_nhds (hc t ht).2)
  have hgs : ∀ k, ∀ t ∈ Setup.simp (n + 1), ContDiffAt ℝ ∞ (g k) t := fun k t ht =>
    pull_smooth (hβa t ht) (hc t ht).1 _
  have hg : ∀ k, ContinuousOn (g k) (Setup.simp (n + 1)) := fun k t ht =>
    (hgs k t ht).continuousAt.continuousWithinAt
  have hg' : ∀ k, ContinuousOn (g' k) (Setup.simp (n + 1)) := fun k t ht =>
    (((hgs k t ht).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const).continuousWithinAt
  have hd : ∀ k τ s, k.insertNth τ s ∈ Setup.simp (n + 1) →
      HasDerivAt (fun u : ℝ => g k (k.insertNth u s)) (g' k (k.insertNth τ s)) τ := fun k τ s h => by
    have h2 : HasFDerivAt (g k) (fderiv ℝ (g k) (k.insertNth τ s)) (k.insertNth τ s) :=
      ((hgs k _ h).differentiableAt (by simp)).hasFDerivAt
    exact h2.comp_hasDerivAt τ (hasDerivAt_insert k τ s)
  have hL : ∀ t ∈ Setup.simp (n + 1), extDeriv β (c t) (fun i => fderiv ℝ c t (Pi.single i 1)) =
      ∑ k, (-1 : ℂ) ^ k.val * g' k t := fun t ht => by
    have h1 : DifferentiableAt ℝ om t :=
      (((hβa t ht).differentiableAt (by simp)).comp t
        ((hc t ht).1.differentiableAt (by simp))).continuousAlternatingMapCompContinuousLinearMap
        (((hc t ht).1.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp))
    have h2 := extDeriv_pullback (f := c) (x := t) ((hβa t ht).differentiableAt (by simp))
      (hc t ht).1 (by simp; skip)
    have h3 : extDeriv β (c t) (fun i => fderiv ℝ c t (Pi.single i 1)) = extDeriv om t e := by
      rw [h2]; rfl
    rw [h3, extDeriv_apply h1]
    simp only [neg_one_pow_zsmul_eq_smul, smul_eq_mul]
    rfl
  have hfd : ∀ j, ∀ s ∈ Setup.simp n, ∀ v, fderiv ℝ (c ∘ face j) s v = fderiv ℝ c (face j s) (faceLinearMap j v) := by
    intro j s hs v
    rw [(((hc _ (face_mem j hs)).1.differentiableAt (by simp)).hasFDerivAt.comp s (hasFDerivAt_face j s)).fderiv]
    rfl
  have hFs : ∀ k : Fin (n + 1), simplexFormIntegral β (c ∘ face k.succ) = ∫ s in Setup.simp n, g k (k.insertNth (0 : ℝ) s) := by
    intro k
    refine setIntegral_congr_fun (ArtinGaloisProofs.DeRhamCocycleStokes.simp_meas n) fun s hs => ?_
    simp only [Function.comp_apply, hfd _ s hs, faceLinearMap_succ, face_succ]
    rfl
  have hI : ∀ k, IntegrableOn (fun s => g k (Fin.cons (1 - ∑ i, s i) s)) (Setup.simp n) := fun k => by
    have hfun : (fun s => g k (Fin.cons (1 - ∑ i, s i) s)) = g k ∘ face 0 := funext fun s => by
      simp [face_zero]
    rw [hfun]
    exact ((hg k).comp (face_cont 0).continuousOn fun s hs => face_mem 0 hs).integrableOn_compact
      (ArtinGaloisProofs.DeRhamCocycleStokes.simp_compact n)
  have hF0 : simplexFormIntegral β (c ∘ face 0) =
      ∑ k : Fin (n + 1), (-1 : ℂ) ^ k.val * ∫ s in Setup.simp n, g k (Fin.cons (1 - ∑ i, s i) s) := by
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun k _ => (hI k).const_mul _]
    refine setIntegral_congr_fun (ArtinGaloisProofs.DeRhamCocycleStokes.simp_meas n) fun s hs => ?_
    simp only [Function.comp_apply, hfd _ s hs, faceLinearMap_zero]
    have h := ArtinGaloisProofs.DeRhamCocycleStokes.alt_sum (om (face 0 s)) e
    simp only [neg_one_pow_zsmul_eq_smul, smul_eq_mul] at h
    rw [face_zero] at h ⊢
    exact h.symm
  have hLHS : simplexFormIntegral (extDeriv β) c = ∫ t in Setup.simp (n + 1), ∑ k, (-1 : ℂ) ^ k.val * g' k t :=
    setIntegral_congr_fun (ArtinGaloisProofs.DeRhamCocycleStokes.simp_meas _) hL
  rw [hLHS, core g g' hg hg' hd]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, pow_zero, one_mul, hF0, hFs, pow_succ, mul_sub,
    Finset.sum_sub_distrib]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

end sts
end ArtinGaloisProofs.SimplexStokesLemmas
