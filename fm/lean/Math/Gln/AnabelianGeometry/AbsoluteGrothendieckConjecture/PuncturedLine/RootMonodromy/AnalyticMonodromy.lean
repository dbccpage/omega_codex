import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.RootMonodromy.ActionOnRoots
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Inertia.MonodromyAtInfinity

namespace AbsoluteGrothendieck.PuncturedLineGroup.RootMonodromy
open Polynomial AbsoluteGrothendieck.CurveFundamentalGroupGenerators AbsoluteGrothendieck.CurveFundamentalGroupGenerators.GeneratorGluing AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section

attribute [local instance 10] IntegralClosureInertia.polAlg

theorem generatorsActOnRootsByExp_analytic : GeneratorsActOnRootsByExp := by
  classical
  intro L _ _ _ _ _ _ m a ha hun
  obtain ⟨Δ, hP⟩ := IntegralClosureInertia.prim_all L
  have hS : Setup (IntegralClosureInertia.rho L) (IntegralClosureInertia.xg L) (Finset.univ.image a ∪ Δ.roots.toFinset) :=
    primitiveElementGivesCovering_holds _ _ _ _ _ _ Δ _ hP fun u hu =>
      Finset.mem_union_right _ (Multiset.mem_toFinset.2 ((mem_roots hP.ne).2 hu))
  have key : ∀ (P : IntegralClosureInertia.PolynomialIntegralClosure₂ L →ₐ[ℂ] ℂ) (γ : L ≃ₐ[RatFunc ℂ] L), Rel (IntegralClosureInertia.rho L) γ P P →
      ∃ V : Place ℂ L, LiesOver V (X - C (P (IntegralClosureInertia.xg L))) ∧ Keeps γ V := by
    intro P γ hr
    obtain ⟨V, hV⟩ := IntegralClosureInertia.place_of P
    exact ⟨V, IntegralClosureInertia.lies _ _ rfl P V.1 hV _ rfl, fun z => IntegralClosureInertia.keeps_iff _ _ IntegralClosureInertia.coe_rho P V.1 hV γ hr z⟩
  obtain ⟨c, D1, g, hc, hS1, h1, h2, h3, h4⟩ := exists_generators_monodromy_on_roots hS a ha
    (fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ i))) (fun P γ q hr => by
      obtain ⟨V, v1, v2⟩ := key P γ hr
      exact hun _ V γ q v1 v2)
  refine ⟨g, fun i => ?_, h2, In.in_inertiaAtInfty L _ _ _ c D1 _ hc rfl IntegralClosureInertia.coe_rho (fun z => ?_) hS1 h3,
    fun i M r hr => ?_⟩
  · obtain ⟨P, p1, p2⟩ := h1 i
    rw [← p1]
    exact key P _ p2
  · exact IntegralClosureInertia.frac z
  · have hm : r ∈ IntegralClosureInertia.PolynomialIntegralClosure₂ L := by
      have h0 : r ^ (M : ℕ) ∈ IntegralClosureInertia.PolynomialIntegralClosure₂ L := by
        rw [hr]
        exact sub_mem (IntegralClosureInertia.xg L).2 (Subalgebra.algebraMap_mem _ _)
      exact IntegralClosureInertia.mem_polynomialIntegralClosure_iff.2 ((IntegralClosureInertia.mem_polynomialIntegralClosure_iff.1 h0).of_pow M.pos)
    have e := congrArg Subtype.val (h4 i M ⟨r, hm⟩ (Subtype.ext hr))
    rw [← Algebra.smul_def]
    exact e

end
end AbsoluteGrothendieck.PuncturedLineGroup.RootMonodromy
