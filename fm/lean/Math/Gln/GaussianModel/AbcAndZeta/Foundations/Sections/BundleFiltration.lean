import Gln.ForMathlib.ValuedLattice.RealFiltration.Rescale
import Gln.GaussianModel.AbcAndZeta.Foundations.Sections.HarderNarasimhan
import Gln.GaussianModel.AbcAndZeta.Foundations.Filtration.Split

open Filter Topology RankModule ValuedModule MetricLattice CatZeroCone EuclideanCone RealFiltration
open scoped NNReal RealInnerProductSpace

namespace ParabolicBundle

variable {K : Type} [Field K] [Infinite K] {M : RankModule K}

namespace Subbundle

variable {x : Subbundle M}

variable (x) in
noncomputable def quotientDegree : ℝ := ⨆ e, x.sectionDeficit e

theorem quotientDegree_const (U : M.Sub Unit) : (const M U).quotientDegree = 0 := by
  simp only [quotientDegree, sectionDeficit, sections_const, MetricLatticeHom.val_map]
  simp [dim_pow, val_eq_dim]

@[simp] theorem quotientDegree_bot :
    quotientDegree (⊥ : Subbundle M) = 0 := (const M).map_bot ▸ quotientDegree_const ⊥

@[simp] theorem quotientDegree_top :
    quotientDegree (⊤ : Subbundle M) = 0 := (const M).map_top ▸ quotientDegree_const ⊤

theorem tendsto_sectionDeficit (hx : x ∈ Subbundle.finiteDegree M) :
    Tendsto x.sectionDeficit atTop (𝓝 x.quotientDegree) :=
  tendsto_atTop_ciSup x.monotone_sectionDeficit hx

end Subbundle

namespace BundleFiltration

open Subbundle

variable (ξ : BundleFiltration M) (z : M.Filtration)

noncomputable def degree : ℝ := lovasz Subbundle.quotientDegree ξ

theorem degree_nonneg : 0 ≤ ξ.degree := MeasureTheory.integral_nonneg fun _ => by
  simpa [layerCakeIntegrand, apply_ite quotientDegree] using!
    Real.iSup_nonneg fun _ => Subbundle.sectionDeficit_nonneg _

theorem degree_smul (c : ℝ≥0) : degree (c • ξ) = c * ξ.degree := lovasz_smul ..

theorem degree_const : degree (z.map (Subbundle.const M)) = 0 := by
  simp only [degree, lovasz_map, Subbundle.quotientDegree_const]
  simp [lovasz, layerCakeIntegrand]

structure HasFiniteDegreeSteps : Prop where
  isFinite : ξ.IsFinite
  stepsIn : ξ.StepsIn (Subbundle.finiteDegree M)

namespace HasFiniteDegreeSteps

variable {ξ z} (hξ : ξ.HasFiniteDegreeSteps)

include hξ in
protected theorem smul (c : ℝ≥0) : HasFiniteDegreeSteps (c • ξ) :=
  ⟨hξ.isFinite.smul c, hξ.stepsIn.smul top_mem_finiteDegree bot_mem c⟩

protected theorem const (finite : z.IsFinite) : HasFiniteDegreeSteps (z.map (Subbundle.const M)) :=
  ⟨finite.map _, fun _ => const_mem _⟩

include hξ in
protected theorem pullback (φ : RationalMap K) : HasFiniteDegreeSteps (ξ.map (pullback φ)) :=
  ⟨hξ.isFinite.map _, fun a => pullback_mem_finiteDegree φ (hξ.stepsIn a)⟩

include hξ in
theorem degree_pullback_le (φ : RationalMap K) :
    degree (ξ.map (pullback φ)) ≤ φ.degree * ξ.degree := by
  rw [degree, degree, lovasz_map, ← lovasz_const_mul]
  exact hξ.isFinite.lovasz_mono
    (by simp [MetricLatticeHom.map_bot]) (by simp [MetricLatticeHom.map_top])
    fun a => ciSup_le
      fun e => by grw [sectionDeficit_pullback_le, le_ciSup (hξ.stepsIn a) e, quotientDegree]

theorem dense : Dense {ξ : BundleFiltration M | ξ.HasFiniteDegreeSteps} :=
  (dense_isFinite_and_stepsIn dense_finiteDegree top_mem_finiteDegree bot_mem).mono
    (Set.ofPred_subset_ofPred.2 fun _ ⟨finite, steps, _⟩ => ⟨finite, steps⟩)

end HasFiniteDegreeSteps

end BundleFiltration

open Subbundle

variable (e : ℕ) (z : M.Filtration) {x : Subbundle M}

local notation "τ" => Fin.valEmbedding.trans (Infinite.natEmbedding (OnePoint K))

variable (x) in
noncomputable def Subbundle.interpolation : M.Sub (Fin e) :=
  (Sub.box fun i : Σ _ : Fin e, Fin 1 => fibre (τ i.1) x).comap (jointJetMatrix τ _ e)

theorem dim_interpolation : dim (x.interpolation e) = e * val x :=
  (dim_comap_jointJetMatrix τ (by simp) _).trans
    (by simp [-OrderHom.toFun_eq_coe, dim_box, dim_fibre])

theorem sections_le_interpolation : x.sections e ≤ x.interpolation e :=
  fun f hf => Sub.mem_comap.2 <| Sub.mem_box.2 fun ⟨_, 0⟩ =>
    Sub.mem_toSubmodule.2 (map_evalMatrix_sections_le _ e _ (Sub.mem_map.2 ⟨f, hf, rfl⟩))

theorem interpolation_const (S : M.Sub Unit) : (const M S).interpolation e = S.pow (Fin e) := by
  refine .symm (eq_of_le_of_dim_le ((sections_const S).ge.trans (sections_le_interpolation e)) ?_)
  rw [dim_interpolation, MetricLatticeHom.val_map]
  simp [dim_pow, val_eq_dim]

variable {O A : Type} [CommRing O] [CommRing A] [Algebra O K] {σ : O →+* A} {N : RankModule A}
  (r : M.Reduction σ N) (e : ℕ+)

noncomputable def reducedInterpolation :
    MetricLatticeHom (Subbundle M) (Rescaled (N.Sub (Fin e)) e) where
  toFun x := r.toMetricLatticeHom _ (x.interpolation e)
  monotone' _ _ le :=
    r.isLax.monotone (Sub.comap_mono _ (Sub.box_mono fun _ => (fibre _).mono le))
  val_map x := show val (r.toMetricLatticeHom _ _) / _ = _ by
    rw [MetricLatticeHom.val_map, val_eq_dim, dim_interpolation, mul_div_cancel_left₀ _ (by simp)]
  map_top := by
    rw [← (const M).map_top, interpolation_const, Sub.top_pow]
    exact (r.toMetricLatticeHom _).map_top

theorem map_const_map_reducedInterpolation : (z.map (const M)).map (reducedInterpolation r e) =
    ((r.mapFiltration z).pow (Fin e)).rescale e := by
  rw [← r.map_pow]
  exact RealFiltration.ext fun _ => congrArg (r.toMetricLatticeHom _) (interpolation_const ..)

end ParabolicBundle
