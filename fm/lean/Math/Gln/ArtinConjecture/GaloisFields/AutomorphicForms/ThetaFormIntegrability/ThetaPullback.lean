import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaFormIntegrability.Scaling
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Metric
open scoped Classical ComplexOrder ContDiff
noncomputable section
namespace ArtinGaloisProofs.OmegaIntegrability
open ArtinGalois.Z ArtinGalois.QuotientStokesForms ArtinGaloisProofs.StabilizerFiniteness ArtinGaloisProofs.ThetaIntegralHolomorphy
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

lemma bd_iter {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : E → G} {O S : Set E} (hO : IsOpen O) (hF : ContDiffOn ℝ ∞ F O) (hS : IsCompact S) (hSO : S ⊆ O)
    (k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ S, ∀ i ≤ k, ‖iteratedFDeriv ℝ i F p‖ ≤ B := by
  have h : ∀ i, ∃ B : ℝ, ∀ p ∈ S, ‖iteratedFDeriv ℝ i F p‖ ≤ B := by
    intro i
    have hc : ContinuousOn (fun p => iteratedFDeriv ℝ i F p) O :=
      ((hF.continuousOn_iteratedFDerivWithin (m := i) (by exact_mod_cast le_top) hO.uniqueDiffOn).congr
        fun p hp => (iteratedFDerivWithin_of_isOpen i hO hp).symm)
    exact hS.exists_bound_of_continuousOn (hc.mono hSO)
  choose B hB using h
  refine ⟨∑ i ∈ Finset.range (k + 1), |B i|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun p hp i hi => ?_⟩
  exact (hB i p hp).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |B i|)
    (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))))

lemma partial_le {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {F : X.H × X.H → G}
    (hF : ContDiffOn ℝ ∞ F (X.cone ×ˢ Set.univ)) (y : X.H) {x : X.H} (hx : x ∈ X.cone) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun x => F (x, y)) x‖ ≤ ‖iteratedFDeriv ℝ k F (x, y)‖ := by
  set Fy : X.H × X.H → G := fun q => F (q + (0, y)) with hFy
  have hO : IsOpen (X.cone ×ˢ (Set.univ : Set X.H)) := (cone_open X).prod isOpen_univ
  have hFyC : ContDiffOn ℝ ∞ Fy (X.cone ×ˢ Set.univ) := by
    refine hF.comp (by fun_prop : ContDiff ℝ ∞ fun q : X.H × X.H => q + (0, y)).contDiffOn ?_
    intro q hq; exact ⟨by simpa using hq.1, Set.mem_univ _⟩
  have hpre : (ContinuousLinearMap.inl ℝ X.H X.H) ⁻¹' (X.cone ×ˢ Set.univ) = X.cone := by ext; simp
  have e1 : (fun x => F (x, y)) = Fy ∘ (ContinuousLinearMap.inl ℝ X.H X.H) := by funext x; simp [hFy]
  have h := (ContinuousLinearMap.inl ℝ X.H X.H).iteratedFDerivWithin_comp_right hFyC hO.uniqueDiffOn
    (by rw [hpre]; exact (cone_open X).uniqueDiffOn) (x := x) (by simpa using hx) (i := k)
    (by exact_mod_cast le_top)
  rw [hpre, iteratedFDerivWithin_of_isOpen k (cone_open X) hx,
    iteratedFDerivWithin_of_isOpen k hO (by simpa using hx), ← e1] at h
  rw [h]
  have h2 : iteratedFDeriv ℝ k Fy ((ContinuousLinearMap.inl ℝ X.H X.H) x) = iteratedFDeriv ℝ k F (x, y) := by
    rw [hFy, iteratedFDeriv_comp_add_right]; simp
  rw [h2]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  calc _ ≤ ‖iteratedFDeriv ℝ k F (x, y)‖ * 1 := by
        gcongr
        exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => ContinuousLinearMap.norm_inl_le_one ℝ X.H X.H
    _ = _ := mul_one _

lemma dform_split (x x' : X.H) (w : X.H × X.H) :
    X.formDerivative x x' w = X.formDerivative x x' (w.1, 0) + X.formDerivative x x' (0, w.2) := by
  funext i j
  simp only [Setup.formDerivative, Pi.add_apply]
  split_ifs
  · simp [hermitianMatrix_zero₅]; ring
  · simp

def Θf (α : Frac X.ι) (w : X.ι → X.H × X.H) (y x : X.H) : ℂ :=
  theta α (fun i j => X.form x y i j) (fun i => X.formDerivative x y (w i))

lemma Θf_eq (α : Frac X.ι) (w : X.ι → X.H × X.H) (r : ℝ) (y x : X.H) :
    Θf X α w (r • y) x = ((max 1 r : ℝ) : ℂ) ^ Fintype.card X.ι * T X α (ThetaPieceScaling X r (Ψ3 X w (x, y))) := by
  have hs : (max 1 r : ℝ) ≠ 0 := (lt_of_lt_of_le one_pos (le_max_left 1 r)).ne'
  have hf : (fun i j => X.form x (r • y) i j) = r • (fun i j => X.form x y i j) := by
    have := form_smul X x y r
    funext i j; exact congrFun (congrFun this i) j
  have hd : (fun i => X.formDerivative x (r • y) (w i)) = ((max 1 r : ℝ) : ℂ) • ((max 1 r)⁻¹ •
      (r • (fun i => X.formDerivative x y ((w i).1, 0)) + fun i => X.formDerivative x y (0, (w i).2))) := by
    funext i a b
    rw [dform_split, dform_fst, dform_snd]
    have hs' : ((max 1 r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_inv]
    field_simp
  simp only [Θf, T, Lr_apply, Ψ3]
  rw [hf, hd, ArtinGaloisProofs.ThetaIntegralHolomorphy.theta_smul]

end ArtinGaloisProofs.OmegaIntegrability
