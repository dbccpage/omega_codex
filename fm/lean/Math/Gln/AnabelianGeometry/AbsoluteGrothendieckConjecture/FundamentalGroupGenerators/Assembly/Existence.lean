import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.InertiaImages
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.MaximalProPExtension

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.GeneratorsAssembly
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
section
variable {k : Type} [Field k] {M : Type} [Field M] [Algebra k M] {Ω : Type} [Field Ω] [Algebra M Ω]
def as_I (S : Finset (Place k M)) : Subgroup (Ω ≃ₐ[M] Ω) where
  carrier := {γ | InAll S γ}
  one_mem' := fun N _ _ _ => N.one_mem
  mul_mem' := fun ha hb N a b d => N.mul_mem (ha N a b d) (hb N a b d)
  inv_mem' := fun ha N a b d => N.inv_mem (ha N a b d)

theorem as_I_normal (S : Finset (Place k M)) : (as_I (Ω := Ω) S).Normal :=
  ⟨fun _ h g N a b d => a.conj_mem _ (h N a b d) g⟩

theorem as_I_closed (S : Finset (Place k M)) : IsClosed (as_I (Ω := Ω) S : Set (Ω ≃ₐ[M] Ω)) := by
  have : (as_I (Ω := Ω) S : Set (Ω ≃ₐ[M] Ω)) =
      ⋂ N : {N : Subgroup (Ω ≃ₐ[M] Ω) // N.Normal ∧ IsOpen (N : Set (Ω ≃ₐ[M] Ω)) ∧
        ∀ (V : Place k M) (O : ValuationSubring Ω) (δ : Ω ≃ₐ[M] Ω), V ∉ S → CurveSurfaceGroup.Ine V O δ → δ ∈ N},
        (N.1 : Set (Ω ≃ₐ[M] Ω)) := by
    ext γ
    rw [Set.mem_iInter]
    exact ⟨fun h N => h N.1 N.2.1 N.2.2.1 N.2.2.2, fun h N a b d => h ⟨N, a, b, d⟩⟩
  rw [this]
  exact isClosed_iInter fun N => Subgroup.isClosed_of_isOpen _ N.2.2.1
end

theorem as_ex : FundamentalGroupExists := by
  intro k _ M _ _ _ Ω _ _ _ S
  have := CurveSurfaceGroup.isGalois_of_isAlgClosure_charZero₂ M Ω
  have := as_I_normal (Ω := Ω) S
  have hc := as_I_closed (Ω := Ω) S
  exact ⟨(Ω ≃ₐ[M] Ω) ⧸ as_I S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    CurveSurfaceGroup.totallyDisconnectedSpace_quotient_of_isClosed₄ _ hc, QuotientGroup.mk' _, QuotientGroup.continuous_mk, QuotientGroup.mk'_surjective _,
    fun γ => QuotientGroup.eq_one_iff γ⟩

end
end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.GeneratorsAssembly
