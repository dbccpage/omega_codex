import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Algebra
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.GaloisActionLemmas.Part09

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

theorem actionSecondImplication_holds : actionSecondImplication := by
  intro c1 c3 nl desc av J L u S x y g h hS hu hx hg hh
  refine eq_of_forall_finite_quotient_eq (G (Lf S)) g h fun Γ _ _ _ _ ρ => ?_
  obtain ⟨Y, _, p, e, hp, he, hm⟩ := c3 (Lf S) Γ ρ (nl S hS.1).1
  obtain ⟨f, hf, hinj⟩ := desc S Y p hS.1 hp hS.2 y
  have hr : p (e (x, 1)) = x := he _
  obtain ⟨s, ⟨hs, ms⟩, -⟩ := c1 _ Y p hp (e (x, 1)) y g (by rw [hr]; exact hg.1)
  obtain ⟨s', ⟨hs', ms'⟩, -⟩ := c1 _ Y p hp (e (x, 1)) y h (by rw [hr]; exact hh.1)
  obtain ⟨w, hw, hJ⟩ : ∃ w ∈ IntegralOverRatPolynomial, J w = f (e (x, 1)) := by
    obtain ⟨q, hq, hc, h0⟩ := hf
    refine (av.2.2.2.2.2.2.2 J u hu).2.1 q _ hq hc ?_
    have := h0 (e (x, 1))
    rwa [hr, hx] at this
  have e1 := hg.2 Y p hp f hf _ s hr hs ms w hw hJ
  have e2 := hh.2 Y p hp f hf _ s' hr hs' ms' w hw hJ
  have hss : s = s' := hinj hs hs' (e1.symm.trans e2)
  subst hss
  obtain ⟨⟨z, b⟩, rfl⟩ := e.surjective s
  exact mul_right_cancel ((hm _ _ _ _ _ ms).symm.trans (hm _ _ _ _ _ ms'))

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
