import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FreeProL.Statement

namespace PadicSections
namespace G

theorem cgA1Idx_meet {G F : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group F] (π : F →* G) (hd : Dense (Set.range π)) (H : Subgroup G) (hH : IsOpen (H : Set G))
    (g : G) : ∃ w : F, g⁻¹ * π w ∈ H := by
  have ho : IsOpen ((fun y => g⁻¹ * y) ⁻¹' (H : Set G)) := hH.preimage (continuous_const_mul _)
  obtain ⟨y, hyU, w, rfl⟩ := hd.inter_open_nonempty _ ho ⟨g, by simp [H.one_mem]⟩
  exact ⟨w, hyU⟩

theorem cgA1Idx_holds : DenseHomPreservesIndex := by
  intro G F _ _ _ _ π hd H hH
  let e : F ⧸ H.comap π → G ⧸ H := Quotient.map' π (fun a b h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    simpa [Subgroup.mem_comap, map_mul, map_inv] using h)
  have hinj : Function.Injective e := by
    rintro ⟨a⟩ ⟨b⟩ h
    apply Quotient.sound'
    have h' := Quotient.exact' h
    rw [QuotientGroup.leftRel_apply] at h' ⊢
    simpa [Subgroup.mem_comap, map_mul, map_inv] using h'
  have hsurj : Function.Surjective e := by
    rintro ⟨g⟩
    obtain ⟨w, hw⟩ := cgA1Idx_meet π hd H hH g
    refine ⟨Quotient.mk'' w, ?_⟩
    apply Quotient.sound'
    rw [QuotientGroup.leftRel_apply]
    simpa using H.inv_mem hw
  simp only [Subgroup.index]
  exact Nat.card_congr (Equiv.ofBijective e ⟨hinj, hsurj⟩)

end G
end PadicSections
