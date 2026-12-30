import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Weights.DualityStatement
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.AbelianWeights

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Weights
open Filter Topology ProPGrothendieck AnabelianReciprocityLaw
open AnabelianReciprocityLaw.Weights.AbelianWeights (exists_isOpenMap_forall exists_cohomology_coefficient)

variable {p g : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {X : Extension K}

theorem coefficients_of_fromCurves (kummer : FreeCase.TorsionBasesCyclotomicTwist) (duality : LayersAreDual p) (hΔ : IsProSurfaceGroup p g X.Δ)
    (hX : X.cuspGroups = ∅) (h : ∀ (Y : X.Level) (V : Y.Layer p), FromCurves V.ρ) :
    MonodromyTensorLemmas.E.B.LayerTraceIsCurveCoefficient p X.Δ.subtype X.proj := by
  intro O
  obtain ⟨Y, hY⟩ := X.exists_level_geom O
  obtain ⟨V, hV⟩ := duality g K X Y O hΔ hX hY
  obtain ⟨D, w, b, B, hb, near⟩ := h Y V
  have : MeasureValuedCocycles.Pf Y.R := Extension.profinite_E (X := Y.toExtension)
  obtain ⟨Γ, _, _, _, f, hf, of, act⟩ :=
    exists_isOpenMap_forall ((Y.continuous_proj.tendsto' 1 1 (map_one _)).eventually near)
  choose u M hu hM trace using act
  let j : Γ →* X.E := (SubgroupClass.subtype Y.R).comp f
  have hj : Continuous j := hf.subtype_val
  obtain ⟨F, _, _, _, C, ρ, B', ⟨σ, a, smooth, act⟩, near⟩ :=
    exists_cohomology_coefficient kummer Y.τ.toRingEquiv (π := X.proj.comp j) (X.continuous.comp hj)
      (fun γ => Y.proj_apply (f γ)) hb hu hM (B.map (algebraMap _ _))
  obtain ⟨U, _, _, _, g, hg, og, dual⟩ :=
    exists_isOpenMap_forall ((continuous_inv.tendsto' (1 : Γ) 1 inv_one).eventually near)
  refine ⟨U, F, _, _, ‹_›, _, _, ‹_›, j.comp g, _, C, σ.comp g, a ∘ g, ρ ∘ g, B', hj.comp hg,
    ((Y.R.isOpen.isOpenMap_subtype_val.comp of).comp og).isOpen_range,
    fun i => ⟨(smooth i).1, fun z hz => ⟨((smooth i).2 z hz).1.preimage hg, fun x y => ?_⟩⟩,
    fun x => ⟨act (g x), fun y => ?_, fun H η hη => ?_⟩⟩
  · rw [Function.comp_apply, map_mul]
    exact ((smooth i).2 z hz).2 _ _
  · exact ⟨⟨MulAut.conjNormal (j (g x)) y.1, (hY _).1 <|
      mul_mem (mul_mem (f (g x)).2 ((hY _).2 y.2)) (inv_mem (f (g x)).2)⟩, rfl⟩
  · have h₁ := congrArg (algebraMap (PadicAlgCl p) ℂ_[p]) (trace (g x)⁻¹)
    have h₂ := dual x
    rw [inv_inv] at h₂
    rw [AddMonoidHom.map_trace, AddMonoidHom.map_trace, Matrix.map_mul, map_inv, map_inv] at h₁
    refine (hV H (f (g x)) η (fun l => ?_) hη.2).trans (h₁.trans h₂)
    exact (Set.ext_iff.1 hη.1 l).trans ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, nofun⟩⟩

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Weights
