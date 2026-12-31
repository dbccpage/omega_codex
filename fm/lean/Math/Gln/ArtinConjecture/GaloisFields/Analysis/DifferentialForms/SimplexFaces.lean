import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.DifferentialForms
import Gln.ArtinConjecture.GaloisFields.Analysis.StokesOnSimplices.StandardSimplex
import Gln.ArtinConjecture.GaloisFields.Analysis.StokesOnSimplices.AffineSimplexTopFace
set_option autoImplicit false
open MeasureTheory Set ArtinGalois.Z
open scoped ContDiff
noncomputable section
namespace ArtinGaloisProofs.SimplexStokesLemmas

theorem neg_one_pow_zsmul_eq_smul {W : Type*} [AddCommGroup W] [Module ℂ W] (k : ℕ) (v : W) :
    ((-1 : ℤ) ^ k) • v = ((-1 : ℂ) ^ k) • v := by
  rw [← Int.cast_smul_eq_zsmul ℂ]; simp

theorem top_face_zero {n : ℕ} (s : Fin n → ℝ) : ArtinGaloisProofs.DeRhamCocycleStokes.top 0 s = Fin.cons (1 - ∑ i, s i) s := by
  simp [ArtinGaloisProofs.DeRhamCocycleStokes.top]

theorem core {n : ℕ} (g g' : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℂ)
    (hg : ∀ k, ContinuousOn (g k) (Setup.simp (n + 1))) (hg' : ∀ k, ContinuousOn (g' k) (Setup.simp (n + 1)))
    (hd : ∀ k τ s, k.insertNth τ s ∈ Setup.simp (n + 1) →
      HasDerivAt (fun u : ℝ => g k (k.insertNth u s)) (g' k (k.insertNth τ s)) τ) :
    ∫ t in Setup.simp (n + 1), ∑ k, (-1 : ℂ) ^ k.val * g' k t =
      ∑ k : Fin (n + 1), (-1 : ℂ) ^ k.val * ((∫ s in Setup.simp n, g k (Fin.cons (1 - ∑ i, s i) s)) -
        ∫ s in Setup.simp n, g k (k.insertNth (0 : ℝ) s)) := by
  rw [integral_finsetSum _ (fun k _ => ((hg' k).integrableOn_compact (ArtinGaloisProofs.DeRhamCocycleStokes.simp_compact _)).const_mul _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, ArtinGaloisProofs.DeRhamCocycleStokes.stokes k (hg k) (hg' k) (hd k), ArtinGaloisProofs.DeRhamCocycleStokes.top_eq k (g k)]
  simp only [top_face_zero]

theorem face_zero {n : ℕ} (t : Fin n → ℝ) : face 0 t = Fin.cons (1 - ∑ i, t i) t := by
  simp [face]

theorem face_succ {n : ℕ} (k : Fin (n + 1)) (t : Fin n → ℝ) : face k.succ t = k.insertNth 0 t := by
  simp [face]

def faceLinearMap {n : ℕ} (j : Fin (n + 2)) : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  LinearMap.toContinuousLinearMap
  { toFun := fun v => face j v - face j 0
    map_add' := fun x y => by
      induction j using Fin.cases with
      | zero =>
        ext m; rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨p, rfl⟩
        · simp [face_zero, Finset.sum_add_distrib]; try ring
        · simp [face_zero]
      | succ k =>
        ext m; rcases Fin.eq_self_or_eq_succAbove k m with rfl | ⟨p, rfl⟩ <;> simp [face_succ]
    map_smul' := fun a x => by
      induction j using Fin.cases with
      | zero =>
        ext m; rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨p, rfl⟩
        · simp [face_zero]; rw [← Finset.mul_sum]
        · simp [face_zero]
      | succ k =>
        ext m; rcases Fin.eq_self_or_eq_succAbove k m with rfl | ⟨p, rfl⟩ <;> simp [face_succ] }

theorem face_eq {n : ℕ} (j : Fin (n + 2)) (t : Fin n → ℝ) : face j t = faceLinearMap j t + face j 0 := by
  simp [faceLinearMap]

theorem hasFDerivAt_face {n : ℕ} (j : Fin (n + 2)) (t : Fin n → ℝ) : HasFDerivAt (face j) (faceLinearMap j) t := by
  have h : face j = fun t => faceLinearMap j t + face j 0 := funext (face_eq j)
  rw [h]; exact (faceLinearMap j).hasFDerivAt.add_const _

theorem faceLinearMap_zero {n : ℕ} (i : Fin n) :
    faceLinearMap 0 (Pi.single i 1) = Pi.single i.succ (1 : ℝ) - Pi.single 0 1 := by
  ext m; rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨p, rfl⟩ <;> simp [faceLinearMap, face_zero, Pi.single_apply]

theorem faceLinearMap_succ {n : ℕ} (k : Fin (n + 1)) (i : Fin n) :
    faceLinearMap k.succ (Pi.single i 1) = Pi.single (k.succAbove i) (1 : ℝ) := by
  ext m; rcases Fin.eq_self_or_eq_succAbove k m with h | ⟨p, h⟩ <;> rw [h] <;>
    simp [faceLinearMap, face_succ, Pi.single_apply, (Fin.succAbove_ne k i).symm]

theorem face_mem {n : ℕ} (j : Fin (n + 2)) {t : Fin n → ℝ} (ht : t ∈ Setup.simp n) :
    face j t ∈ Setup.simp (n + 1) := by
  induction j using Fin.cases with
  | zero => rw [face_zero, ← top_face_zero]; exact ArtinGaloisProofs.DeRhamCocycleStokes.top_mem 0 ht
  | succ k => rw [face_succ]; exact ArtinGaloisProofs.DeRhamCocycleStokes.insert_zero_mem k ht

theorem face_cont {n : ℕ} (j : Fin (n + 2)) : Continuous (face j (n := n)) :=
  continuous_iff_continuousAt.2 fun t => (hasFDerivAt_face j t).continuousAt

theorem insert_eq {n : ℕ} (k : Fin (n + 1)) (u : ℝ) (s : Fin n → ℝ) :
    k.insertNth u s = k.insertNth (0 : ℝ) s + u • (Pi.single k (1 : ℝ) : Fin (n + 1) → ℝ) := by
  ext m; rcases Fin.eq_self_or_eq_succAbove k m with h | ⟨p, h⟩ <;> rw [h]
  · simp
  · simp [Pi.single_apply, Fin.succAbove_ne k p]

theorem hasDerivAt_insert {n : ℕ} (k : Fin (n + 1)) (τ : ℝ) (s : Fin n → ℝ) :
    HasDerivAt (fun u : ℝ => k.insertNth u s) (Pi.single k (1 : ℝ) : Fin (n + 1) → ℝ) τ := by
  rw [show (fun u : ℝ => k.insertNth u s) = fun u => k.insertNth (0 : ℝ) s + u • (Pi.single k (1 : ℝ) : Fin (n + 1) → ℝ)
    from funext fun u => insert_eq k u s]
  simpa using ((hasDerivAt_id τ).smul_const (Pi.single k (1 : ℝ) : Fin (n + 1) → ℝ)).const_add (k.insertNth (0 : ℝ) s)

theorem prod_int {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsCompact S) {F : ℝ × (Fin n → ℝ) → ℂ}
    (hF : ContinuousOn F (Icc 0 1 ×ˢ S)) :
    Integrable F ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict S)) := by
  rw [Measure.prod_restrict]
  exact (hF.integrableOn_compact (isCompact_Icc.prod hS)).mono_set (prod_mono Ioc_subset_Icc_self le_rfl)

theorem int_swap {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsCompact S) {F : ℝ × (Fin n → ℝ) → ℂ}
    (hF : ContinuousOn F (Icc 0 1 ×ˢ S)) :
    ∫ t in S, ∫ s in (0 : ℝ)..1, F (s, t) = ∫ s in (0 : ℝ)..1, ∫ t in S, F (s, t) := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  exact (integral_integral_swap (f := fun s t => F (s, t)) (prod_int hS hF)).symm

theorem int_param {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsCompact S) {F : ℝ × (Fin n → ℝ) → ℂ}
    (hF : ContinuousOn F (Icc 0 1 ×ˢ S)) : IntervalIntegrable (fun s => ∫ t in S, F (s, t)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact (prod_int hS hF).integral_prod_left

section pull
variable {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem pull_smooth {n : ℕ} {β : E → E [⋀^Fin n]→L[ℝ] ℂ} {c : D → E} {x : D}
    (hβ : ContDiffAt ℝ ∞ β (c x)) (hc : ContDiffAt ℝ ∞ c x) (v : Fin n → D) :
    ContDiffAt ℝ ∞ (fun y => (β (c y)).compContinuousLinearMap (fderiv ℝ c y) v) x := by
  let M := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ (fun _ : Fin n => D)
    (fun _ : Fin n => E) ℂ
  have hL : ContDiffAt ℝ ∞ (fun y => fun _ : Fin n => fderiv ℝ c y) x :=
    contDiffAt_pi.2 fun _ => hc.fderiv_right (by simp)
  have hA : ContDiffAt ℝ ∞ (fun y => (β (c y)).toContinuousMultilinearMap) x :=
    (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ :
      (E [⋀^Fin n]→L[ℝ] ℂ) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℂ).contDiff.comp_contDiffAt x
        (hβ.comp x hc)
  have hG := (M.contDiff.comp_contDiffAt x hL).clm_apply hA
  have h := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => D) ℂ v).contDiff.comp_contDiffAt x hG
  convert h using 1
  funext y
  simp [M, Function.comp_def]

end pull
end ArtinGaloisProofs.SimplexStokesLemmas
