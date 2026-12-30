import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.Statements
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Basic
import Gln.AnabelianGeometry.ReciprocityLaw.LocalToGlobal

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Reduction
open NumberField Filter Matrix

theorem isHomology_of_model {K k : Type} [Field K] [NumberField K] [Field k] {X : Extension K}
    {Y : X.Level} [Algebra Y.L k] {ℓ : ℕ} [Fact ℓ.Prime] (V : Y.Layer ℓ)
    (M : Y.toExtension.Model k) : IsHomology M.C M.θ V.ρ := by
  obtain ⟨hind, hspan⟩ := V.cohomology_model M
  have h : Submodule.span ℚ_[ℓ] (Set.range fun i (s : M.C.geometric) =>
      V.cls (Y.inclusion (M.f s)) i) = cohomology M.C ℓ := by
    ext l
    refine (Submodule.mem_span_range_iff_exists_fun _).trans (.trans ?_ (hspan l))
    simp [funext_iff, dotProduct, eq_comm]
  refine ⟨(Module.Basis.span hind).map (.ofEq _ _ h), fun s σ hσ x y hy => ?_⟩
  obtain rfl : σ = Y.proj (M.f s) :=
    AlgEquiv.ext fun z => M.θ.injective ((hσ z).trans (M.proj_apply s z).symm)
  simp only [Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply, Module.Basis.span_apply, hy,
    map_mul, map_inv]
  exact V.cls_conj (M.f s) _

theorem goodReduction_of (good : LocalGoodReduction) : Step.GoodReduction := by
  intro K _ _ X hX Y p _ V
  filter_upwards [eventually_natCast_notMem Y.L p] with w hp ⟨v, hv, hw⟩ hV
  obtain ⟨M⟩ := Y.mem_curvePlaces hX hv hw
  obtain ⟨P, hP, h⟩ := good Y.L w M.C M.θ p _ V.ρ M.θ_algebraMap hp (isHomology_of_model V M) hV
  exact ⟨P, hP, fun ℓ _ V' hℓ => h ℓ _ V'.ρ hℓ (isHomology_of_model V' M)⟩

theorem compatibleOfCurve_of (base : Step.BaseChange) (ramified : HomologyFinitelyRamified)
    (good : Step.GoodReduction) : Step.CompatibleOfCurve := by
  intro K _ _ X hX M Y
  obtain ⟨V⟩ := hX.nonempty_layer Y 2
  obtain ⟨N⟩ := (M.nonempty_of_isAlgebraic Y.L).elim (Y.nonempty_model hX)
  filter_upwards [good K X hX Y 2 V,
    ramified Y.L N.C N.θ 2 _ V.ρ N.θ_algebraMap (isHomology_of_model V N)] with w h hV
  exact h ⟨w.under (𝓞 K), base K X hX M _, ⟨rfl⟩⟩ hV

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Reduction
