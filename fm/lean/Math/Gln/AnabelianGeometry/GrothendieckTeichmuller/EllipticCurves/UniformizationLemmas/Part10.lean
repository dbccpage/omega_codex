import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.UniformizationLemmas.Part01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas

noncomputable section
open Classical UpperHalfPlane Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem uniformizationStatement3_holds : uniformizationStatement3 := by
  intro ry e K J _ _ a φ hφ
  obtain ⟨χ, Ψ, ψ, -, h1, h2⟩ := ry e K J a.ρ a.α a.β a.η a.two
  have hψ : ∀ z, ψ z = a.ψ z := by
    intro z
    ext1 y
    obtain ⟨p1, p2⟩ := (a.h z).2.2.1 y
    obtain ⟨q1, q2⟩ := (h1 z).2.1 y
    exact Subtype.ext (Prod.ext (q1.trans p1.symm) (funext fun j => (q2 j).trans (p2 j).symm))
  have hΨ : Ψ = a.Ψ := by
    ext1 z
    rw [(h1 z).2.2.1, (a.h z).2.2.2, hψ]
  let σ : C(X Unit, RationalTupleSpace a.ρ) :=
    ⟨fun w => ⟨(w, φ w), (hφ w).1, fun i => (hφ w).2 _⟩,
      (continuous_id.prodMk φ.continuous).subtype_mk _⟩
  have hχ : χ.comp σ = φ := by
    ext1 w
    exact (h1 (σ w)).1
  refine ⟨σ, fun _ => rfl, fun w => ?_, fun w w' p hp q hq => ?_⟩
  · obtain ⟨p1, p2⟩ := (a.h (σ w)).2.2.1 (fb0 _ _)
    rw [← (a.h (σ w)).2.2.2] at p1 p2
    refine ⟨p1.trans (hφ w).1, fun j => (p2 j).trans ?_⟩
    change v0 + (a.α j : ℝ) • ((φ w).1.2 none - v0) + (a.β j : ℝ) • w.1.2 () = _
    rw [(hφ w).2, a.two.val j, add_sub_cancel_left, smul_smul, add_assoc, ← add_smul]
    push_cast
    rfl
  · have := h2 (σ w') (σ w) _ (P.map σ (P.inv hp)) q (by rw [hψ]; exact hq)
    rw [hψ, ← profinitePathMap_comp, ← profinitePathMap_comp, hχ, hΨ] at this
    have e1 : (e.w (profinitePathMap φ p⁻¹), e.w (profinitePathMap (a.Ψ.comp σ) p⁻¹)) = (e.pr φ (a.Ψ.comp σ) p)⁻¹ := by
      simp only [El.pr, El.w, map_inv, Prod.inv_mk]
    rw [e1, inv_inv] at this
    exact this

end PadicSections.GrothendieckTeichmullerTheory.R
