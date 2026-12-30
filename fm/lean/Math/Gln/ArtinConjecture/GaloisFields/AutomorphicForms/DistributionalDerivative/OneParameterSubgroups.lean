import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.EquivariantMapDerivatives
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OneParameterDerivative
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}
def ee (a : LieAlgebraBasisIndex k r) (t : ℝ) : RamanujanSelberg.G k r := complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit
theorem oneParameterSubgroup_add₂ (a : LieAlgebraBasisIndex k r) (s t : ℝ) : ee a (s + t) = ee a s * ee a t := by
  rw [ee, ee, ee, ← map_mul]
  congr 1
  apply Units.ext
  simp only [IsUnit.unit_spec, Units.val_mul]
  push_cast
  rw [add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl a.X).smul_left _).smul_right _)
theorem oneParameterSubgroup_zero₄ (a : LieAlgebraBasisIndex k r) : ee a 0 = 1 := by
  rw [ee, ← map_one (complexPlaceInclusion₂ (r := r) a.1)]
  congr 1
  apply Units.ext
  simp
theorem oneParameterSubgroup_mul_neg (a : LieAlgebraBasisIndex k r) (t : ℝ) : ee a t * ee a (-t) = 1 := by
  rw [← oneParameterSubgroup_add₂, add_neg_cancel, oneParameterSubgroup_zero₄]
theorem emb_cont {A B : Type} [CommRing A] [CommRing B] [TopologicalSpace A] [TopologicalSpace B]
    [IsTopologicalRing A] [IsTopologicalRing B] {n : ℕ} (ι : A →ₙ+* B) (hι : Continuous ι) : Continuous (RamanujanSelberg.emb (n := n) ι) :=
  Continuous.units_map _ (continuous_const.add ((continuous_id.sub continuous_const).matrix_map hι))
theorem continuous_complexEmbedding₂ (p : InfinitePlace k) : Continuous (complexPlaceInclusion₂ (r := r) p) := by
  unfold complexPlaceInclusion₂ RamanujanSelberg.infinitePlaceEmbedding
  refine emb_cont _ ?_
  refine Continuous.prodMk ?_ continuous_const
  refine (continuous_single p).comp ?_
  exact (InfinitePlace.Completion.isometryEquivComplexOfIsComplex (IsTotallyComplex.isComplex p)).symm.continuous
theorem continuous_oneParameterSubgroup₂ (a : LieAlgebraBasisIndex k r) : Continuous (ee a) := by
  unfold ee
  refine (continuous_complexEmbedding₂ a.1).comp ?_
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · have e : (fun t : ℝ => (((Matrix.isUnit_exp ((t : ℂ) • a.X)).unit : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)) =
        fun t : ℝ => NormedSpace.exp ((t : ℂ) • a.X) := funext fun t => IsUnit.unit_spec _
    show Continuous (fun t : ℝ => (((Matrix.isUnit_exp ((t : ℂ) • a.X)).unit : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ))
    rw [e]
    open scoped Matrix.Norms.Operator in
    exact NormedSpace.exp_continuous.comp ((continuous_ofReal.smul continuous_const))
  · have e : (fun t : ℝ => ((((Matrix.isUnit_exp ((t : ℂ) • a.X)).unit : GL (Fin r) ℂ)⁻¹ : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)) =
        fun t : ℝ => NormedSpace.exp (-((t : ℂ) • a.X)) := by
      funext t
      refine Units.inv_eq_of_mul_eq_one_right ?_
      rw [IsUnit.unit_spec, ← Matrix.exp_add_of_commute _ _ ((Commute.refl ((t : ℂ) • a.X)).neg_right), add_neg_cancel]
      open scoped Matrix.Norms.Operator in exact NormedSpace.exp_zero
    show Continuous (fun t : ℝ => ((((Matrix.isUnit_exp ((t : ℂ) • a.X)).unit : GL (Fin r) ℂ)⁻¹ : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ))
    rw [e]
    open scoped Matrix.Norms.Operator in
    exact NormedSpace.exp_continuous.comp ((continuous_ofReal.smul continuous_const).neg)
theorem ee_neg_mul_ee (a : LieAlgebraBasisIndex k r) (t : ℝ) : ee a (-t) * ee a t = 1 := by
  rw [← oneParameterSubgroup_add₂, neg_add_cancel, oneParameterSubgroup_zero₄]
theorem hasDerivAt_mul_oneParameterSubgroup {f : RamanujanSelberg.G k r → ℂ} (hf : IsSmoothAtInfinity₃ f) (a : LieAlgebraBasisIndex k r) (y : RamanujanSelberg.G k r) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => f (y * ee a t)) (RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X f (y * ee a t₀)) t₀ := by
  have h0 : HasDerivAt (fun s : ℝ => f (y * ee a t₀ * ee a s)) (RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X f (y * ee a t₀)) (t₀ - t₀) := by
    rw [sub_self]; exact ((hf []).2 a (y * ee a t₀)).hasDerivAt
  have h1 := HasDerivAt.comp_sub_const t₀ t₀ h0
  have e : (fun t : ℝ => f (y * ee a t)) = fun x => f (y * ee a t₀ * ee a (x - t₀)) := by
    funext t; rw [mul_assoc, ← oneParameterSubgroup_add₂, add_sub_cancel]
  rw [e]; exact h1
theorem lie_supp (β : RamanujanSelberg.G k r → ℂ) (a : LieAlgebraBasisIndex k r) (y : RamanujanSelberg.G k r) (hy : y ∉ tsupport β) :
    RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X β y = 0 := by
  have h1 : β =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 hy
  have hc : Continuous (fun t : ℝ => y * ee a t) := continuous_const.mul (continuous_oneParameterSubgroup₂ a)
  have h2 : Filter.Tendsto (fun t : ℝ => y * ee a t) (𝓝 0) (𝓝 y) := by
    have := hc.tendsto 0; simp only [oneParameterSubgroup_zero₄, mul_one] at this; exact this
  have h3 : (fun t : ℝ => β (y * ee a t)) =ᶠ[𝓝 0] fun _ => (0 : ℂ) := h2.eventually h1
  show deriv (fun t : ℝ => β (y * ee a t)) 0 = 0
  rw [h3.deriv_eq]; simp
end ArtinGaloisProofs.OneParameterDerivative
