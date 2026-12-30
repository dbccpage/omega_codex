import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Statements.Part05

noncomputable section
namespace ProPGrothendieck.GrothendieckReductions
open Filter Topology HilbertEigenformVarieties
theorem auxiliary_claim_of_inputs (iv : TorusEmbeddingLifting) (li : AdditiveDifferentiableLiftLinear) : TA := by
  intro F g A σ k N Λ' Θ Θ' a B hB th cd im h
  obtain ⟨Φ, _, _, -, -, H⟩ := A.ok.th k
  obtain ⟨H1, H2⟩ := H σ
  let G : TorusAmbientSpace g → Fin N → ℂ := fun y i => Φ σ (Θ · i) y
  have dG : Differentiable ℂ G := differentiable_pi.2 fun i => (H1 _ (th i)).1
  let a' : TorusAmbientSpace g →+ TorusAmbientSpace g ⧸ Λ' := a.comp (AddMonoidHom.comp (A.α σ⁻¹) (QuotientAddGroup.mk' A.Λ))
  have mu : ∀ s t (q : TorusAmbientSpace g ⧸ A.Λ), s * t = 1 → A.α s (A.α t q) = q := fun s t q e => by
    change (A.α s * A.α t) q = q
    rw [← map_mul, e, map_one]; rfl
  have key : ∀ y, ∃ (z : TorusAmbientSpace g) (c : ℂ), a' y = z ∧ Θ' z = c • G y := fun y => by
    obtain ⟨x, e⟩ := QuotientAddGroup.mk_surjective (A.α σ⁻¹ y)
    obtain ⟨z, f⟩ := QuotientAddGroup.mk_surjective (a' y)
    obtain ⟨c, o⟩ := h x z ((congrArg a e).trans f.symm)
    obtain ⟨d, d0, u⟩ := H2 x y (by rw [e, mu _ _ _ (mul_inv_cancel σ)])
    refine ⟨z, c / d, f.symm, o.trans (funext fun i => ?_)⟩
    have : G y i = d * σ (Θ x i) := u _ (th i)
    simp only [Pi.smul_apply, Function.comp, smul_eq_mul, this]
    field_simp
  obtain ⟨z, c, -, e⟩ := key 0
  obtain ⟨R, r⟩ := iv g N Λ' Θ' B hB cd im (G 0) (fun o => (im z).1 (by rw [e, o, smul_zero])) fun o => o.self_of_nhds ⟨z, c, e⟩
  have : DiscreteTopology Λ' := hB ▸ inferInstance
  obtain ⟨f, o⟩ := li g Λ' a' (R ∘ G) ((dG.continuous.continuousAt.eventually r).mono fun y u => ⟨u.1.comp y (dG y),
    let ⟨z, c, b, e⟩ := key y; b.trans (QuotientAddGroup.eq_iff_sub_mem.2 (u.2 z c e)).symm⟩)
  exact ⟨f, fun x y e => (congrArg a ((mu _ _ _ (inv_mul_cancel σ)).symm.trans (congrArg (A.α σ⁻¹) e))).trans (o y)⟩
end ProPGrothendieck.GrothendieckReductions
