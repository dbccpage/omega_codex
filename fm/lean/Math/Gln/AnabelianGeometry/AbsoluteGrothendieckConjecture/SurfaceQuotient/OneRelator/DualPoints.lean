import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.OneRelator.Characters

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section

theorem exists_dual_points_separating {K X : Type} [Field K] (V : Submodule K (X → K)) [Module.Finite K V] (S : Set X)
    (hS : ∀ f ∈ V, (∀ z ∈ S, f z = 0) → f = 0) :
    ∃ (d : ℕ) (y : Fin d → X) (ψ : Fin d → X → K), (∀ i, y i ∈ S) ∧ (∀ i, ψ i ∈ V) ∧
      (∀ i j, ψ i (y j) = if i = j then 1 else 0) ∧ ∀ f ∈ V, (∀ i, f (y i) = 0) → f = 0 := by
  classical
  let E : X → Module.Dual K V := fun z => (LinearMap.proj z).comp V.subtype
  have hsp : Submodule.span K (E '' S) = ⊤ := by
    by_contra hne
    obtain ⟨F, hF0, hF⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne)
      inferInstance
    obtain ⟨v, rfl⟩ := (Module.evalEquiv K V).surjective F
    apply hF0
    have hv : v = 0 := Subtype.ext (hS v.1 v.2 fun z hz => by
      have h : Module.evalEquiv K V v (E z) ∈ (⊥ : Submodule K K) :=
        hF ▸ Submodule.mem_map_of_mem (Submodule.subset_span ⟨z, hz, rfl⟩)
      exact (Submodule.mem_bot K).1 h)
    rw [hv, map_zero]
  obtain ⟨s, hs, hspan, hli⟩ := exists_linearIndependent K (E '' S)
  let bs : Module.Basis s K (Module.Dual K V) :=
    Module.Basis.mk hli (by rw [Subtype.range_coe, hspan, hsp])
  have : Finite s := Module.Finite.finite_basis bs
  let e : Fin (Nat.card s) ≃ s := (Finite.equivFin s).symm
  choose y hyS hy using fun i : Fin (Nat.card s) => hs (e i).2
  have hb : ∀ (i : Fin (Nat.card s)) (v : V), bs (e i) v = (v : X → K) (y i) := by
    intro i v
    have h : bs (e i) = E (y i) := (Module.Basis.mk_apply hli _ (e i)).trans (hy i).symm
    rw [h]
    rfl
  refine ⟨Nat.card s, y, fun i => ((Module.evalEquiv K V).symm (bs.dualBasis (e i)) : V), hyS,
    fun i => Subtype.property _, fun i j => ?_, fun f hf h0 => ?_⟩
  · beta_reduce
    rw [← hb, Module.apply_evalEquiv_symm_apply, Module.Basis.dualBasis_apply_self]
    simp only [e.injective.eq_iff, eq_comm]
  · have h : Module.Dual.eval K V ⟨f, hf⟩ = 0 := bs.ext fun t => by
      obtain ⟨i, rfl⟩ := e.surjective t
      exact (hb i ⟨f, hf⟩).trans (h0 i)
    have h' : (⟨f, hf⟩ : V) = 0 :=
      (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => LinearMap.congr_fun h φ
    exact congrArg Subtype.val h'

variable (p : ℕ) [Fact p.Prime]

theorem on_dual {Φ : Type} [Group Φ] [TopologicalSpace Φ] (R B : Subgroup Φ) (hfin : Finite (on_V p R B)) :
    ∃ (d : ℕ) (y : Fin d → Φ) (ψ : Fin d → Φ → ZMod p), (∀ i, y i ∈ B) ∧ (∀ i, ψ i ∈ on_V p R B) ∧
      (∀ i j, ψ i (y j) = if i = j then 1 else 0) ∧
      ∀ f ∈ on_V p R B, (∀ i, f (y i) = 0) → f = 0 := by
  have : Module.Finite (ZMod p) (on_V p R B) := Module.Finite.of_finite
  refine exists_dual_points_separating (on_V p R B) (B : Set Φ) fun f hf h0 => funext fun z => ?_
  by_cases hz : z ∈ B
  · exact h0 z hz
  · exact hf.2.2.2 z hz

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
