import Gln.ArtinConjecture.GaloisFields.Analysis.StokesOnSimplices.StandardSimplex
import Gln.ArtinConjecture.GaloisFields.Analysis.StokesOnSimplices.AffineSimplexTopFace
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open ArtinGalois.Z
open scoped ContDiff Classical
noncomputable section
namespace ArtinGaloisProofs.DeRhamCocycleStokes
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) {n : ℕ}

theorem neg_one_pow_zsmul_eq_smul {W : Type*} [AddCommGroup W] [Module ℂ W] (k : ℕ) (v : W) :
    ((-1 : ℤ) ^ k) • v = ((-1 : ℂ) ^ k) • v := by
  rw [← Int.cast_smul_eq_zsmul ℂ]; simp

def coef (η : X.ValuedDifferentialForm n) (a : FiniteAdelicGeneralLinear₂ K N) (w : Fin n → X.H) (x : X.H) : X.δ → ℂ := η x a w

theorem coef_smooth {η : X.ValuedDifferentialForm n} {a : FiniteAdelicGeneralLinear₂ K N} (h : ContDiffOn ℝ ∞ (η · a) X.cone) (w : Fin n → X.H) :
    ContDiffOn ℝ ∞ (coef X η a w) X.cone := by
  let L : (X.H [⋀^Fin n]→L[ℝ] (X.δ → ℂ)) →L[ℝ] (X.δ → ℂ) := ContinuousAlternatingMap.apply ℝ X.H (X.δ → ℂ) w
  exact h.continuousLinearMap_comp L

theorem main {dual : Bool} {η : X.ValuedDifferentialForm n} (hη : X.Closed0 dual η) (a : FiniteAdelicGeneralLinear₂ K N) (y : Fin (n + 2) → X.H)
    (hy : ∀ i, y i ∈ X.cone) : ∑ k : Fin (n + 2), ((-1 : ℂ) ^ k.val) • X.straightSimplexDeRhamMap η a (y ∘ k.succAbove) = 0 := by
  have ho := ArtinGaloisProofs.StabilizerFiniteness.cone_open X
  let e : Fin (n + 1) → X.H := fun i => y i.succ - y 0
  let w : Fin (n + 1) → Fin n → X.H := fun k => e ∘ k.succAbove
  let g : Fin (n + 1) → (Fin (n + 1) → ℝ) → X.δ → ℂ := fun k t => coef X η a (w k) (X.pt y t)
  let g' : Fin (n + 1) → (Fin (n + 1) → ℝ) → X.δ → ℂ :=
    fun k t => fderiv ℝ (coef X η a (w k)) (X.pt y t) (e k)
  have hm : Set.MapsTo (X.pt y) (Setup.simp (n + 1)) X.cone := fun t ht => pt_mem X hy ht
  have hg : ∀ k, ContinuousOn (g k) (Setup.simp (n + 1)) := fun k =>
    (coef_smooth X (hη.smooth a) (w k)).continuousOn.comp (pt_cont X y).continuousOn hm
  have hg' : ∀ k, ContinuousOn (g' k) (Setup.simp (n + 1)) := fun k =>
    (((coef_smooth X (hη.smooth a) (w k)).continuousOn_fderiv_of_isOpen ho (by simp)).comp
      (pt_cont X y).continuousOn hm).clm_apply continuousOn_const
  have hd : ∀ k τ s, k.insertNth τ s ∈ Setup.simp (n + 1) →
      HasDerivAt (fun u : ℝ => g k (k.insertNth u s)) (g' k (k.insertNth τ s)) τ := fun k τ s h => by
    have h1 := (((coef_smooth X (hη.smooth a) (w k)).differentiableOn (by simp)).differentiableAt
      (ho.mem_nhds (hm h))).hasFDerivAt
    have h2 : HasDerivAt (fun u : ℝ => X.pt y (k.insertNth u s)) (e k) τ := by
      simp only [pt_insert X y k]
      simpa using ((hasDerivAt_id τ).smul_const (e k)).const_add (X.pt (y ∘ k.succ.succAbove) s)
    exact h1.comp_hasDerivAt τ h2
  have hc : ∀ t ∈ Setup.simp (n + 1), ∑ k : Fin (n + 1), ((-1 : ℂ) ^ k.val) • g' k t = 0 := fun t ht => by
    have h := extDeriv_apply (((hη.smooth a).differentiableOn (by simp)).differentiableAt (ho.mem_nhds (hm ht))) e
    rw [hη.closed a _ (hm ht)] at h
    simp only [neg_one_pow_zsmul_eq_smul] at h
    exact h.symm
  have ht : ∀ t, ∑ k : Fin (n + 1), ((-1 : ℂ) ^ k.val) • g k t = η (X.pt y t) a (fun i => e i.succ - e 0) := fun t => by
    simp only [← neg_one_pow_zsmul_eq_smul]; exact alt_sum (η (X.pt y t) a) e
  have hI : ∀ k, IntegrableOn (fun s => g k (top 0 s)) (Setup.simp n) := fun k =>
    ((hg k).comp (top_cont 0).continuousOn fun s hs => top_mem 0 hs).integrableOn_compact (simp_compact n)
  have hS : ∀ k, ∫ t in Setup.simp (n + 1), g' k t =
      (∫ s in Setup.simp n, g k (top 0 s)) - X.straightSimplexDeRhamMap η a (y ∘ k.succ.succAbove) := fun k => by
    rw [stokes k (hg k) (hg' k) (hd k), top_eq k (g k)]
    congr 1
    refine setIntegral_congr_fun (simp_meas n) fun s _ => ?_
    show η (X.pt y (k.insertNth (0 : ℝ) s)) a (w k) = _
    simp only [pt_insert, zero_smul, add_zero]
    congr 2
    funext i
    simp [w, e, Fin.succ_succAbove_succ]
  have h0 : ∑ k : Fin (n + 1), ((-1 : ℂ) ^ k.val) • ∫ t in Setup.simp (n + 1), g' k t = 0 := by
    simp only [← integral_smul]
    rw [← integral_finsetSum (f := fun k t => ((-1 : ℂ) ^ k.val) • g' k t) _
      fun k _ => Integrable.fun_smul ((-1 : ℂ) ^ k.val) ((hg' k).integrableOn_compact (simp_compact _))]
    exact setIntegral_eq_zero_of_forall_eq_zero hc
  have hT : ∑ k : Fin (n + 1), ((-1 : ℂ) ^ k.val) • ∫ s in Setup.simp n, g k (top 0 s) =
      X.straightSimplexDeRhamMap η a (y ∘ Fin.succ) := by
    simp only [← integral_smul]
    rw [← integral_finsetSum (f := fun k s => ((-1 : ℂ) ^ k.val) • g k (top 0 s)) _
      fun k _ => Integrable.fun_smul ((-1 : ℂ) ^ k.val) (hI k)]
    refine setIntegral_congr_fun (simp_meas n) fun s _ => ?_
    simp only [ht, top, pt_top]
    congr 2
    funext i
    simp [e]
  simp only [hS, smul_sub, Finset.sum_sub_distrib, hT] at h0
  rw [Fin.sum_univ_succ]
  simpa [Fin.succAbove_zero, pow_succ, sub_eq_add_neg] using h0

end ArtinGaloisProofs.DeRhamCocycleStokes

namespace ArtinGalois.Z
theorem deRhamCochainIsCocycle_holds : ArtinGalois.Z.DeRhamCochainIsCocycle := by
  unfold ArtinGalois.Z.DeRhamCochainIsCocycle
  intro K _ _ N X dual n η hη a y hy
  exact ArtinGaloisProofs.DeRhamCocycleStokes.main X hη a y hy
end ArtinGalois.Z
