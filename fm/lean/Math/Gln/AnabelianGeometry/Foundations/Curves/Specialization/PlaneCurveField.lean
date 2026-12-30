import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace PlaneCurveFieldExistence

open Polynomial

variable {k0 : Type} [Field k0]

theorem comp_eq (L0 : Type) [Field L0] [Algebra (RatFunc k0) L0] [Algebra k0 L0]
    [IsScalarTower k0 (RatFunc k0) L0] :
    (algebraMap (RatFunc k0) L0).comp (algebraMap k0[X] (RatFunc k0)) =
      Polynomial.eval₂RingHom (algebraMap k0 L0) (algebraMap (RatFunc k0) L0 RatFunc.X) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp only [RingHom.coe_comp, Function.comp_apply, RatFunc.algebraMap_C, coe_eval₂RingHom,
      eval₂_C]
    rw [← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
  · simp [RatFunc.algebraMap_X]

theorem exists_field (G : k0[X][X]) (hG : G ≠ 0) (h1 : 1 ≤ G.natDegree) :
    ∃ (L0 : Type) (_ : Field L0) (_ : Algebra k0 L0) (t y : L0),
      Transcendental k0 t ∧ G.eval₂ (Polynomial.eval₂RingHom (algebraMap k0 L0) t) y = 0 ∧
      IntermediateField.adjoin k0 ({t, y} : Set L0) = ⊤ := by
  classical
  set φ := algebraMap k0[X] (RatFunc k0)
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  set Gk := G.map φ
  have hGk0 : Gk ≠ 0 := by
    intro h; apply hG
    exact Polynomial.map_injective φ hφ (by rw [Polynomial.map_zero]; exact h)
  have hdeg : Gk.natDegree = G.natDegree := natDegree_map_eq_of_injective hφ G
  have hnu : ¬ IsUnit Gk := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨H, hH, hHd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hGk0
  have : Fact (Irreducible H) := ⟨hH⟩
  refine ⟨AdjoinRoot H, inferInstance, inferInstance,
    algebraMap (RatFunc k0) (AdjoinRoot H) RatFunc.X, AdjoinRoot.root H, ?_, ?_, ?_⟩
  · exact (transcendental_algebraMap_iff (algebraMap (RatFunc k0) (AdjoinRoot H)).injective).2
      RatFunc.transcendental_X
  · rw [← comp_eq, ← Polynomial.eval₂_map]
    change aeval (AdjoinRoot.root H) Gk = 0
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    exact hHd
  · set t := algebraMap (RatFunc k0) (AdjoinRoot H) RatFunc.X
    set B := IntermediateField.adjoin k0 ({t, AdjoinRoot.root H} : Set (AdjoinRoot H))
    have htB : t ∈ B := IntermediateField.subset_adjoin _ _ (by simp)
    have hyB : AdjoinRoot.root H ∈ B := IntermediateField.subset_adjoin _ _ (by simp)
    have polarization_condition : ∀ p : k0[X], algebraMap (RatFunc k0) (AdjoinRoot H) (φ p) ∈ B := by
      intro p
      have h := congrArg (fun f => f p) (comp_eq (k0 := k0) (AdjoinRoot H))
      simp only [RingHom.coe_comp, Function.comp_apply, coe_eval₂RingHom] at h
      rw [h]
      have hle : Algebra.adjoin k0 ({t} : Set (AdjoinRoot H)) ≤ B.toSubalgebra :=
        Algebra.adjoin_le (by simpa using htB)
      exact hle (Polynomial.aeval_mem_adjoin_singleton k0 t)
    have hK : ∀ c : RatFunc k0, algebraMap (RatFunc k0) (AdjoinRoot H) c ∈ B := by
      intro c
      rw [← RatFunc.num_div_denom c, map_div₀]
      exact B.div_mem (polarization_condition _) (polarization_condition _)
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Algebra.adjoin (RatFunc k0) ({AdjoinRoot.root H} : Set (AdjoinRoot H)) := by
      rw [AdjoinRoot.adjoinRoot_eq_top]; trivial
    refine Algebra.adjoin_induction (fun z hz => ?_) (fun c => hK c)
      (fun _ _ _ _ h1 h2 => B.add_mem h1 h2) (fun _ _ _ _ h1 h2 => B.mul_mem h1 h2) hx
    rw [Set.mem_singleton_iff.1 hz]; exact hyB

end PlaneCurveFieldExistence
end G
end PadicSections
