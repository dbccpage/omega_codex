import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.ExactWeightStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Frame.RootDifferences
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.JordanBlocks.UnipotentClosure

noncomputable section
namespace ProPGrothendieck.SO.A
open Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open ProPGrothendieck.SO.F (continuous_log_and_tendsto_difference_quotient log_form_isForm lg_add_smul_of_form log_zero_form formSubmodule)
open ProPGrothendieck.SO.C (exists_surface_generators_dual_basis)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {U : Subgroup Y.Q} {k : MulAut Y.Q} {v w : Y.Q → ℂ_[p]}
def functionalOnValues (φ : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p]) (v : Y.Q → ℂ_[p]) : Y.Q → ℂ_[p] := fun y => algebraMap ℚ_[p] ℂ_[p] (φ (v y))
theorem tendsto_algebraMap_functional (φ : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p]) {S : Submodule ℚ_[p] ℂ_[p]} [FiniteDimensional ℚ_[p] S] {α : Type} {f : Filter α} [f.NeBot] {z : α → ℂ_[p]} {c : ℂ_[p]}
    (hz : ∀ i, z i ∈ S) (t : Tendsto z f (𝓝 c)) : Tendsto (fun i => algebraMap ℚ_[p] ℂ_[p] (φ (z i))) f (𝓝 (algebraMap ℚ_[p] ℂ_[p] (φ c))) := by
  have cS : c ∈ S := (Submodule.closed_of_finiteDimensional S).mem_of_tendsto t (Eventually.of_forall hz)
  have g : Continuous (φ.comp S.subtype) := LinearMap.continuous_of_finiteDimensional _
  have t' : Tendsto (fun i => (⟨z i, hz i⟩ : S)) f (𝓝 ⟨c, cS⟩) := tendsto_subtype_rng.2 t
  exact ((continuous_algebraMap ℚ_[p] ℂ_[p]).tendsto _).comp ((g.tendsto _).comp t')
theorem exists_finiteDimensional_values (o : IsOpen (U : Set Y.Q)) (a : IsZeroExtendedHom U v) : ∃ S : Submodule ℚ_[p] ℂ_[p], FiniteDimensional ℚ_[p] S ∧ ∀ y, v y ∈ S := by
  obtain ⟨h, x, l, -, b⟩ := exists_surface_generators_dual_basis Y o
  refine ⟨Submodule.span ℚ_[p] (Set.range fun i => v (x i)), FiniteDimensional.span_of_finite _ (Set.finite_range _), fun y => ?_⟩
  rw [b.2 v a y]
  refine Submodule.sum_mem _ fun i _ => ?_
  have e : zC p (l i y) * v ((Subtype.val ∘ x) i) = ((l i y : ℤ_[p]) : ℚ_[p]) • v (x i) := by
    rw [Algebra.smul_def]
    rfl
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
theorem Ho_functionalOnValues (φ : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p]) (o : IsOpen (U : Set Y.Q)) (a : IsZeroExtendedHom U v) : IsZeroExtendedHom U (functionalOnValues φ v) := by
  obtain ⟨S, _, hS⟩ := exists_finiteDimensional_values o a
  exact ⟨continuous_iff_continuousAt.2 fun y => tendsto_algebraMap_functional φ hS (a.1.tendsto y), fun y n => by simp [functionalOnValues, a.2.1 y n],
    fun x u y w => by simp [functionalOnValues, a.2.2 x u y w]⟩
theorem lg_functionalOnValues (φ : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p]) (hk : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k) (o : IsOpen (U : Set Y.Q)) (a : IsZeroExtendedHom U v) : lg k (functionalOnValues φ v) = functionalOnValues φ (lg k v) := by
  obtain ⟨S, _, hS⟩ := exists_finiteDimensional_values o a
  have e : ∀ (i : ℕ) (c : ℂ_[p]), ((p : ℂ_[p]) ^ i)⁻¹ * c = (((p : ℚ_[p]) ^ i)⁻¹ : ℚ_[p]) • c := fun i c => by
    rw [Algebra.smul_def]
    simp
  refine funext fun y => Tendsto.limUnder_eq ((tendsto_algebraMap_functional φ (S := S) (fun i => ?_) ((continuous_log_and_tendsto_difference_quotient hk o a).2 y)).congr fun i => ?_)
  · rw [e]
    exact S.smul_mem _ (S.sub_mem (hS _) (hS _))
  · rw [e, map_smul, map_sub, smul_eq_mul, map_mul, map_sub]
    simp [functionalOnValues]
def hasBaseFieldValues (v : Y.Q → ℂ_[p]) : Prop := ∀ y, v y ∈ (algebraMap ℚ_[p] ℂ_[p]).range
theorem hasBaseFieldValues_functionalOnValues (φ : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p]) (v : Y.Q → ℂ_[p]) : hasBaseFieldValues (functionalOnValues φ v) := fun _ => ⟨_, rfl⟩
theorem hasBaseFieldValues_lg (hk : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k) (o : IsOpen (U : Set Y.Q)) (a : IsZeroExtendedHom U v) (r : hasBaseFieldValues v) : hasBaseFieldValues (lg k v) := fun y => by
  have cl : IsClosed (Set.range (algebraMap ℚ_[p] ℂ_[p])) := (algebraMap_isometry ℚ_[p] ℂ_[p]).isClosedEmbedding.isClosed_range
  refine cl.mem_of_tendsto ((continuous_log_and_tendsto_difference_quotient hk o a).2 y) (Eventually.of_forall fun i => ?_)
  obtain ⟨c, hc⟩ := r ((k ^ p ^ i) y)
  obtain ⟨d, hd⟩ := r y
  exact ⟨((p : ℚ_[p]) ^ i)⁻¹ * (c - d), by simp [hc, hd]⟩
theorem log_form_add (hk : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k) (o : IsOpen (U : Set Y.Q)) (a : IsZeroExtendedHom U v) (b : IsZeroExtendedHom U w) : lg k (v + w) = lg k v + lg k w := by
  simpa using lg_add_smul_of_form hk o a b 1
theorem lg_smul_of_Ho (hk : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k) (o : IsOpen (U : Set Y.Q)) (a : IsZeroExtendedHom U v) (c : ℂ_[p]) : lg k (c • v) = c • lg k v := by
  simpa [log_zero_form] using lg_add_smul_of_form hk o (formSubmodule U).zero_mem a c
end ProPGrothendieck.SO.A
