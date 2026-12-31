import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.GenericPoint.RationalLineDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.MonicFamily

noncomputable section
namespace ProPGrothendieck.SO.F
open PowerSeries ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Multiplicative
open scoped MvPowerSeries.WithPiTopology
theorem genericIndependence_holds : GLi := by
  rintro p _ Q _ _ _ _ _ _ U h z χ x _ p2 hP uv rfl hx x0
  obtain ⟨f, uz⟩ := SO.U.monicFamily_exists_ub (p := p)
  have inj := (algebraMap ℚ_[p] ℂ_[p]).injective
  have cx : Continuous x := (algebraMap_isometry ℚ_[p] ℂ_[p]).isEmbedding.continuous_iff.2 hx.1
  obtain ⟨y₀, -, mx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty cx.norm.continuousOn
  have c0 : x y₀ ≠ 0 := fun e => x0 (funext fun y => by simpa [e] using mx (Set.mem_univ y))
  have m0 : y₀ ∈ U := by_contra fun m => c0 (by simpa using hx.2.1 _ m)
  let l : U →* Multiplicative ℤ_[p] := .mk' (fun y => ofAdd ⟨x y / x y₀, by rw [norm_div]; exact div_le_one_of_le₀ (mx (Set.mem_univ _)) (norm_nonneg _)⟩) fun a b =>
    Subtype.ext ((congrArg (· / x y₀) (inj ((hx.2.2 _ a.2 _ b.2).trans (map_add _ _ _).symm))).trans (add_div ..))
  have cl : Continuous l := ((cx.comp continuous_subtype_val).div_const _).subtype_mk _
  have f1 : ∀ a, MvPowerSeries.constantCoeff (f a) = 1 := fun a => closure_minimal (t := {a | _}) ((Subgroup.closure_le (MvPowerSeries.constantCoeff.toMonoidHom.comp f).ker).2 (by rintro _ ⟨i, rfl⟩; exact (congrArg MvPowerSeries.constantCoeff (uz.2.2.2.2.1 i)).trans (by simp)))
    (isClosed_eq ((MvPowerSeries.WithPiTopology.continuous_constantCoeff _).comp uz.2.2.2.1) continuous_const) (uz.2.2.2.2.2 a)
  obtain ⟨π, ⟨c, e⟩, -⟩ := (t_conj_range_of_uv foxVectorStatement_holds p2 hP uv).2.2.2 Unit ((f.comp l).comp (Subgroup.subtype _)) ((uz.2.2.2.1.comp cl).comp continuous_subtype_val) fun _ => f1 _
  refine ⟨π, c, fun η m => ?_⟩
  let s : Multiplicative ℤ_[p] →* Multiplicative (Unit → ℤ_[p]) := .mk' (fun a _ => a.toAdd) fun _ _ => rfl
  have m' : η.comp s ∈ FiniteOrderCharacters₂ p _ := m.comp_continuous (continuous_pi fun _ => continuous_id)
  obtain ⟨ε, a, b⟩ := le_ev uz (x := fun a => zC p a.toAdd * algebraMap _ _ (x y₀)) (SurfaceActionWeightCriterion.continuous_zC.mul continuous_const) (fun a b => by simp [add_mul]) m'
  refine ⟨(η.comp s).comp l, ε, m'.comp_continuous cl, fun y o => (congrArg (η.comp s) (Subtype.ext (div_eq_zero_iff.2 (.inl (by simpa using o))) : l y = 1)).trans (map_one _), fun n o => n ?_, a, ?_, fun y => ?_⟩
  · exact (congrArg (η.comp s) (Subtype.ext (div_self c0) : l ⟨y₀, m0⟩ = ofAdd 1)).symm.trans (DFunLike.congr_fun o _)
  · have := congrArg constantCoeff (b (ofAdd 1))
    rw [uz.2.2.2.2.1 (), map_add, map_add, map_one, map_one] at this
    exact this.trans (by rw [← coeff_zero_eq_constantCoeff_apply, map_smul, coeff_rescale]; simp; rfl)
  · refine (congrArg ε (DFunLike.congr_fun e ⟨y, trivial⟩)).trans ((b (l y)).trans ?_)
    rw [show zC p (l y).toAdd = algebraMap _ ℂ_[p] (x y / x y₀) from rfl, ← map_mul, div_mul_cancel₀ _ c0]; rfl
end ProPGrothendieck.SO.F
