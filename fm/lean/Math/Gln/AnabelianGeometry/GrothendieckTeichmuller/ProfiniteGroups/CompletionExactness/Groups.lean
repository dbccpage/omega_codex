import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionExactness.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace P1

theorem p1_gr : ClosedSubgroupIsGraph := by
  intro P Q _ _ _ _ _ _ Γ hΓ h1
  have ex : ∀ p : Γ.map (MonoidHom.fst P Q), ∃ q, (p.1, q) ∈ Γ := by
    rintro ⟨_, ⟨p, q⟩, h, rfl⟩
    exact ⟨q, h⟩
  choose f hf using ex
  have key : ∀ (p : Γ.map (MonoidHom.fst P Q)) q, (p.1, q) ∈ Γ ↔ f p = q := by
    intro p q
    refine ⟨fun h => ?_, fun h => h ▸ hf p⟩
    have h2 := Γ.mul_mem (Γ.inv_mem (hf p)) h
    rw [Prod.inv_mk, Prod.mk_mul_mk, inv_mul_cancel] at h2
    exact inv_mul_eq_one.1 (h1 _ h2)
  have hc : Continuous f := by
    rw [continuous_iff_isClosed]
    intro C hC
    have h3 := (isClosedMap_fst_of_compactSpace _
      (hΓ.inter (hC.preimage continuous_snd))).preimage
      (continuous_subtype_val (p := fun p => p ∈ Γ.map (MonoidHom.fst P Q)))
    convert h3 using 1
    ext p
    constructor
    · intro h
      exact ⟨(p.1, f p), ⟨hf p, h⟩, rfl⟩
    · rintro ⟨⟨a, q⟩, ⟨h, hq⟩, e⟩
      have e' : a = p.1 := e
      subst e'
      have : f p = q := (key p q).1 h
      show f p ∈ C
      rw [this]
      exact hq
  exact ⟨⟨MonoidHom.mk' f fun a b => (key _ _).1 (Γ.mul_mem (hf a) (hf b)), hc⟩, key⟩

end P1
end PadicSections.GrothendieckTeichmullerTheory
