import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaSeriesBound.FiniteInvariance
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ThetaCentralInvariance
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter

variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

def ep (a : LieAlgebraBasisIndex k N) (τ : ℝ) : RamanujanSelberg.G k N := complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((τ : ℂ) • a.X)).unit

theorem ep_add_eq_mul (a : LieAlgebraBasisIndex k N) (τ σ : ℝ) : ep a (τ + σ) = ep a τ * ep a σ := by
  unfold ep; rw [← map_mul]; congr 1; apply Units.ext
  simp only [IsUnit.unit_spec, Units.val_mul]
  rw [show ((↑(τ + σ) : ℂ) • a.X) = (τ : ℂ) • a.X + (σ : ℂ) • a.X by push_cast; rw [add_smul]]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl a.X).smul_left _).smul_right _)

theorem expCurve_zero (a : LieAlgebraBasisIndex k N) : ep a 0 = 1 := by
  unfold ep; rw [← map_one (complexPlaceInclusion₂ a.1)]; congr 1; apply Units.ext; simp

theorem complexPlaceEmbedding_continuous (w : InfinitePlace k) : Continuous (complexPlaceInclusion₂ (r := N) w : GL (Fin N) ℂ → RamanujanSelberg.G k N) := by
  have he : Continuous (fun x : ℂ =>
      (InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).symm x) :=
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).symm.continuous
  have hι : Continuous (fun x : ℂ => ((Pi.single (M := fun v : InfinitePlace k => v.Completion) w
      ((InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).symm x), 0) : RamanujanSelberg.Ad k)) :=
    ((continuous_single w).comp he).prodMk continuous_const
  apply Continuous.units_map
  exact continuous_const.add ((continuous_id.sub continuous_const).matrix_map hι)

section continuous_exp_mul_logNormDet
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
theorem exp_path_cont (X : Matrix (Fin N) (Fin N) ℂ) :
    Continuous fun σ : ℝ => (Matrix.isUnit_exp ((σ : ℂ) • X)).unit := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact NormedSpace.exp_continuous.comp (Complex.continuous_ofReal.smul continuous_const)
  · have e : ∀ σ : ℝ, (↑((Matrix.isUnit_exp ((σ : ℂ) • X)).unit⁻¹) : Matrix (Fin N) (Fin N) ℂ) =
        NormedSpace.exp (-((σ : ℂ) • X)) := fun σ => by
      rw [Matrix.exp_neg, Matrix.coe_units_inv, IsUnit.unit_spec]
    simp only [Function.comp_def, e]
    exact NormedSpace.exp_continuous.comp (Complex.continuous_ofReal.smul continuous_const).neg
end continuous_exp_mul_logNormDet

theorem continuous_mul_expCurve (a : LieAlgebraBasisIndex k N) (y : RamanujanSelberg.G k N) : Continuous fun σ : ℝ => y * ep a σ :=
  continuous_const.mul ((complexPlaceEmbedding_continuous a.1).comp (exp_path_cont a.X))

theorem hasDerivAt_path (a : LieAlgebraBasisIndex k N) (h : RamanujanSelberg.G k N → ℂ)
    (hd : ∀ z, DifferentiableAt ℝ (fun σ : ℝ => h (z * ep a σ)) 0) (y : RamanujanSelberg.G k N) (τ : ℝ) :
    HasDerivAt (fun σ : ℝ => h (y * ep a σ)) (RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X h (y * ep a τ)) τ := by
  have h1 := (hd (y * ep a τ)).hasDerivAt
  have h2 : HasDerivAt (fun σ : ℝ => h (y * ep a τ * ep a σ)) (deriv (fun σ : ℝ => h (y * ep a τ * ep a σ)) 0) (τ - τ) := by
    rw [sub_self]; exact h1
  have h3 := h2.comp_sub_const τ τ
  have e : (fun x : ℝ => h (y * ep a τ * ep a (x - τ))) = fun σ => h (y * ep a σ) := by
    funext x; rw [mul_assoc, ← ep_add_eq_mul, add_sub_cancel]
  rw [e] at h3
  exact h3

section series
variable {ι : Type} (f : ι → RamanujanSelberg.G k N → ℂ)

theorem hasDer_series
    (hmaj : ∀ (l : List (LieAlgebraBasisIndex k N)) (C : Set (RamanujanSelberg.G k N)), IsCompact C →
      ∃ u : ι → ℝ, Summable u ∧ ∀ s, ∀ y ∈ C, ‖der l (f s) y‖ ≤ u s)
    (hd : ∀ s (l : List (LieAlgebraBasisIndex k N)) (a : LieAlgebraBasisIndex k N) z, DifferentiableAt ℝ (fun σ : ℝ => der l (f s) (z * ep a σ)) 0)
    (a : LieAlgebraBasisIndex k N) (l : List (LieAlgebraBasisIndex k N)) (y : RamanujanSelberg.G k N) :
    HasDerivAt (fun σ : ℝ => ∑' s, der l (f s) (y * ep a σ))
      (∑' s, RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (der l (f s)) (y * ep a 0)) 0 := by
  have hC : IsCompact ((fun σ : ℝ => y * ep a σ) '' Metric.closedBall 0 1) :=
    (isCompact_closedBall 0 1).image (continuous_mul_expCurve a y)
  obtain ⟨u, hu, hub⟩ := hmaj (a :: l) _ hC
  obtain ⟨u0, hu0, hub0⟩ := hmaj l _ hC
  let g : ι → ℝ → ℂ := fun s σ => der l (f s) (y * ep a σ)
  let g' : ι → ℝ → ℂ := fun s σ => RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (der l (f s)) (y * ep a σ)
  have hg : ∀ s σ, σ ∈ Metric.ball (0 : ℝ) 1 → HasDerivAt (g s) (g' s σ) σ :=
    fun s σ _ => hasDerivAt_path a (der l (f s)) (hd s l a) y σ
  have hg' : ∀ s σ, σ ∈ Metric.ball (0 : ℝ) 1 → ‖g' s σ‖ ≤ u s :=
    fun s σ hσ => hub s _ ⟨σ, Metric.ball_subset_closedBall hσ, rfl⟩
  have h0 : (0 : ℝ) ∈ Metric.ball (0 : ℝ) 1 := Metric.mem_ball_self one_pos
  have hs0 : Summable fun s => g s 0 :=
    Summable.of_norm_bounded hu0 fun s => hub0 s _ ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩
  exact hasDerivAt_tsum_of_isPreconnected (g := g) (g' := g') hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) 1).isPreconnected hg hg' h0 hs0 h0

theorem der_tsum
    (hmaj : ∀ (l : List (LieAlgebraBasisIndex k N)) (C : Set (RamanujanSelberg.G k N)), IsCompact C →
      ∃ u : ι → ℝ, Summable u ∧ ∀ s, ∀ y ∈ C, ‖der l (f s) y‖ ≤ u s)
    (hd : ∀ s (l : List (LieAlgebraBasisIndex k N)) (a : LieAlgebraBasisIndex k N) z, DifferentiableAt ℝ (fun σ : ℝ => der l (f s) (z * ep a σ)) 0)
    (l : List (LieAlgebraBasisIndex k N)) : der l (fun y => ∑' s, f s y) = fun y => ∑' s, der l (f s) y := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    funext y
    show RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (der l fun y => ∑' s, f s y) y = ∑' s, RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (der l (f s)) y
    rw [ih]
    have h := (hasDer_series f hmaj hd a l y).deriv
    rw [expCurve_zero, mul_one] at h
    exact h

theorem der_tsum_cont
    (hmaj : ∀ (l : List (LieAlgebraBasisIndex k N)) (C : Set (RamanujanSelberg.G k N)), IsCompact C →
      ∃ u : ι → ℝ, Summable u ∧ ∀ s, ∀ y ∈ C, ‖der l (f s) y‖ ≤ u s)
    (hd : ∀ s (l : List (LieAlgebraBasisIndex k N)) (a : LieAlgebraBasisIndex k N) z, DifferentiableAt ℝ (fun σ : ℝ => der l (f s) (z * ep a σ)) 0)
    (hc : ∀ s (l : List (LieAlgebraBasisIndex k N)), Continuous (der l (f s))) (l : List (LieAlgebraBasisIndex k N)) :
    Continuous (der l fun y => ∑' s, f s y) := by
  rw [der_tsum f hmaj hd l]
  refine continuous_iff_continuousAt.2 fun y => ?_
  obtain ⟨K, hKc, hK⟩ := exists_compact_mem_nhds y
  obtain ⟨u, hu, hub⟩ := hmaj l K hKc
  exact (continuousOn_tsum (fun s => (hc s l).continuousOn) hu fun s x hx => hub s x hx).continuousAt hK

theorem der_tsum_diff
    (hmaj : ∀ (l : List (LieAlgebraBasisIndex k N)) (C : Set (RamanujanSelberg.G k N)), IsCompact C →
      ∃ u : ι → ℝ, Summable u ∧ ∀ s, ∀ y ∈ C, ‖der l (f s) y‖ ≤ u s)
    (hd : ∀ s (l : List (LieAlgebraBasisIndex k N)) (a : LieAlgebraBasisIndex k N) z, DifferentiableAt ℝ (fun σ : ℝ => der l (f s) (z * ep a σ)) 0)
    (l : List (LieAlgebraBasisIndex k N)) (a : LieAlgebraBasisIndex k N) (y : RamanujanSelberg.G k N) :
    DifferentiableAt ℝ (fun σ : ℝ => der l (fun y => ∑' s, f s y) (y * ep a σ)) 0 := by
  rw [der_tsum f hmaj hd l]
  exact (hasDer_series f hmaj hd a l y).differentiableAt
end series

end ArtinGaloisProofs.ThetaCentralInvariance
