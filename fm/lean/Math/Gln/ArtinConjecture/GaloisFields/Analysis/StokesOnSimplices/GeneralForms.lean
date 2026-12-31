import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.WedgeAndStokes
import Gln.ArtinConjecture.GaloisFields.Analysis.StokesOnSimplices.StandardSimplex
import Gln.ArtinConjecture.GaloisFields.Analysis.StokesOnSimplices.AffineSimplexTopFace
set_option autoImplicit false
open MeasureTheory Set
open ArtinGalois.Z ArtinGalois.StokesWedgeAlexanderWhitney ArtinGaloisProofs.DeRhamCocycleStokes
open scoped ContDiff
noncomputable section
namespace ArtinGaloisProofs.StokesNonClosed
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

theorem simplexPoint_mem_convexHull {y : Fin (n + 1) → E} {t : Fin n → ℝ} (ht : t ∈ Setup.simp n) :
    associatedPoint y t ∈ convexHull ℝ (range y) := by
  have e : associatedPoint y t = ∑ i, (Fin.cons (1 - ∑ j, t j) t : Fin (n + 1) → ℝ) i • y i := by
    simp only [associatedPoint, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, smul_sub, Finset.sum_sub_distrib,
      sub_smul, one_smul, Finset.sum_smul]
    abel
  rw [e]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ => ?_) ?_ fun i _ => subset_convexHull ℝ _ (mem_range_self i)
  · induction i using Fin.cases with
    | zero => simpa using ht.2
    | succ j => simpa using ht.1 j
  · simp [Fin.sum_univ_succ]

theorem continuous_simplexPoint (y : Fin (n + 1) → E) : Continuous (associatedPoint y) :=
  continuous_const.add (continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const)

theorem gpt_insertNth_eq_add_smul (y : Fin (n + 2) → E) (k : Fin (n + 1)) (τ : ℝ) (s : Fin n → ℝ) :
    associatedPoint y (k.insertNth τ s) = associatedPoint (y ∘ k.succ.succAbove) s + τ • (y k.succ - y 0) := by
  simp only [associatedPoint, Fin.sum_univ_succAbove _ k, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
    Function.comp_apply, Fin.succ_succAbove_zero, Fin.succ_succAbove_succ]
  abel

theorem gpt_insertNth_one_sub_sum (y : Fin (n + 2) → E) (s : Fin n → ℝ) :
    associatedPoint y ((0 : Fin (n + 1)).insertNth (1 - ∑ i, s i) s) = associatedPoint (y ∘ Fin.succ) s := by
  simp only [associatedPoint, Fin.insertNth_zero', Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Function.comp_apply,
    smul_sub, Finset.sum_sub_distrib, sub_smul, one_smul, Finset.sum_smul]
  abel

theorem sign_smul (k : ℕ) (v : V) : ((-1 : ℤ) ^ k) • v = ((-1 : ℝ) ^ k) • v := by
  rw [← Int.cast_smul_eq_zsmul ℝ]; simp

theorem main [CompleteSpace V] {u : Set E} (ho : IsOpen u) {om : E → E [⋀^Fin n]→L[ℝ] V}
    (hom : ContDiffOn ℝ 1 om u) (y : Fin (n + 2) → E) (hy : convexHull ℝ (range y) ⊆ u) :
    ∑ k : Fin (n + 2), ((-1 : ℝ) ^ k.val) • gI om (y ∘ k.succAbove) = gI (extDeriv om) y := by
  let e : Fin (n + 1) → E := fun i => y i.succ - y 0
  let w : Fin (n + 1) → Fin n → E := fun k => e ∘ k.succAbove
  let c : Fin (n + 1) → E → V := fun k x => om x (w k)
  have hc : ∀ k, ContDiffOn ℝ 1 (c k) u := fun k =>
    hom.continuousLinearMap_comp (ContinuousAlternatingMap.apply ℝ E V (w k))
  let g : Fin (n + 1) → (Fin (n + 1) → ℝ) → V := fun k t => c k (associatedPoint y t)
  let g' : Fin (n + 1) → (Fin (n + 1) → ℝ) → V := fun k t => fderiv ℝ (c k) (associatedPoint y t) (e k)
  have hm : MapsTo (associatedPoint y) (Setup.simp (n + 1)) u := fun t ht => hy (simplexPoint_mem_convexHull ht)
  have hg : ∀ k, ContinuousOn (g k) (Setup.simp (n + 1)) := fun k =>
    (hc k).continuousOn.comp (continuous_simplexPoint y).continuousOn hm
  have hg' : ∀ k, ContinuousOn (g' k) (Setup.simp (n + 1)) := fun k =>
    (((hc k).continuousOn_fderiv_of_isOpen ho le_rfl).comp (continuous_simplexPoint y).continuousOn hm).clm_apply continuousOn_const
  have hd : ∀ k τ s, k.insertNth τ s ∈ Setup.simp (n + 1) →
      HasDerivAt (fun r : ℝ => g k (k.insertNth r s)) (g' k (k.insertNth τ s)) τ := fun k τ s h => by
    have h1 := (((hc k).differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds (hm h))).hasFDerivAt
    have h2 : HasDerivAt (fun r : ℝ => associatedPoint y (k.insertNth r s)) (e k) τ := by
      simp only [gpt_insertNth_eq_add_smul y k]
      simpa using ((hasDerivAt_id τ).smul_const (e k)).const_add (associatedPoint (y ∘ k.succ.succAbove) s)
    exact h1.comp_hasDerivAt τ h2
  have hS : ∀ k, ∫ t in Setup.simp (n + 1), g' k t =
      (∫ s in Setup.simp n, g k (top 0 s)) - gI om (y ∘ k.succ.succAbove) := fun k => by
    rw [stokes k (hg k) (hg' k) (hd k), top_eq k (g k)]
    congr 1
    refine setIntegral_congr_fun (simp_meas n) fun s _ => ?_
    show om (associatedPoint y (k.insertNth (0 : ℝ) s)) (w k) = _
    simp only [gpt_insertNth_eq_add_smul, zero_smul, add_zero]
    congr 1
    funext i
    simp [w, e, Fin.succ_succAbove_succ]
  have hD : ∑ k : Fin (n + 1), ((-1 : ℝ) ^ k.val) • ∫ t in Setup.simp (n + 1), g' k t = gI (extDeriv om) y := by
    simp only [← integral_smul]
    rw [← integral_finsetSum (f := fun k t => ((-1 : ℝ) ^ k.val) • g' k t) _
      fun k _ => Integrable.fun_smul ((-1 : ℝ) ^ k.val) ((hg' k).integrableOn_compact (simp_compact _))]
    refine setIntegral_congr_fun (simp_meas _) fun t ht => ?_
    have h := extDeriv_apply ((hom.differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds (hm ht))) e
    simp only [sign_smul] at h
    exact h.symm
  have hT : ∑ k : Fin (n + 1), ((-1 : ℝ) ^ k.val) • ∫ s in Setup.simp n, g k (top 0 s) =
      gI om (y ∘ Fin.succ) := by
    simp only [← integral_smul]
    rw [← integral_finsetSum (f := fun k s => ((-1 : ℝ) ^ k.val) • g k (top 0 s)) _
      fun k _ => Integrable.fun_smul ((-1 : ℝ) ^ k.val)
        (((hg k).comp (top_cont 0).continuousOn fun s hs => top_mem 0 hs).integrableOn_compact (simp_compact n))]
    refine setIntegral_congr_fun (simp_meas n) fun s _ => ?_
    have h := alt_sum (om (associatedPoint y (top 0 s))) e
    simp only [sign_smul] at h
    refine h.trans ?_
    simp only [top, gpt_insertNth_one_sub_sum]
    congr 1
    funext i
    simp [e]
  rw [← hD]
  simp only [hS, smul_sub, Finset.sum_sub_distrib, hT]
  rw [Fin.sum_univ_succ]
  simp [Fin.succAbove_zero, pow_succ, sub_eq_add_neg]

end ArtinGaloisProofs.StokesNonClosed

namespace ArtinGalois.StokesWedgeAlexanderWhitney
theorem stokesStraightSimplex_holds : ArtinGalois.StokesWedgeAlexanderWhitney.StokesStraightSimplex := by
  unfold ArtinGalois.StokesWedgeAlexanderWhitney.StokesStraightSimplex
  intro E V _ _ _ _ _ _ s n om ho hom y hy
  exact ArtinGaloisProofs.StokesNonClosed.main ho hom y hy
end ArtinGalois.StokesWedgeAlexanderWhitney
