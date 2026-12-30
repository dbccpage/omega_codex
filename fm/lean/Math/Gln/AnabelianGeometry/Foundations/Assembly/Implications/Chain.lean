import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.TraceAlongChain

noncomputable section

namespace PadicSections
namespace G
namespace StableImageTraceChain

theorem sq_step {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]
    (T : Module.End R M) (G G' : Submodule R M) (hle : G' ≤ G)
    [Module.Free R G] [Module.Finite R G] [Module.Free R G'] [Module.Finite R G']
    (hT : ∀ x ∈ G, T x ∈ G') (hG : ∀ x ∈ G, T x ∈ G) (hG' : ∀ x ∈ G', T x ∈ G') :
    LinearMap.trace R G (T.restrict hG) = LinearMap.trace R G' (T.restrict hG') := by
  let f : G →ₗ[R] G' := (T.domRestrict G).codRestrict G' (fun x => hT x x.2)
  let g : G' →ₗ[R] G := Submodule.inclusion hle
  have h1 : g ∘ₗ f = T.restrict hG := by ext x; rfl
  have h2 : f ∘ₗ g = T.restrict hG' := by ext x; rfl
  rw [← h1, ← h2]
  exact LinearMap.trace_comp_comm' f g

theorem chain_holds : PadicSections.G.StableImageTrace.Chain := by
  intro R _ _ M _ _ T F N N' hN hmono hfree _ hdown hst
  have key : ∀ m, (h : N ≤ m) →
      LinearMap.trace R (F m) (T.restrict (hst m h)) =
        LinearMap.trace R (F N) (T.restrict (hst N le_rfl)) := by
    intro m h
    induction m, h using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      have := (hfree m).1; have := (hfree m).2
      have := (hfree (m + 1)).1; have := (hfree (m + 1)).2
      rw [← ih]
      apply sq_step T (F (m + 1)) (F m) (hmono m)
      intro x hx
      have := hdown (m + 1) (Nat.lt_succ_of_le hm) x hx
      simpa using this
  exact key N' hN

end StableImageTraceChain
end G
end PadicSections
