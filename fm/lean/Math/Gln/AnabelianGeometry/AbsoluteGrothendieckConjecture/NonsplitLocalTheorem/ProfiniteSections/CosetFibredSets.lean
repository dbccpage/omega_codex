import Mathlib

namespace AbsoluteGrothendieck.CrossedProductExtension.ProfiniteSections
open Set

variable {E G : Type} [Group E] [TopologicalSpace E] [Group G] [TopologicalSpace G]

def IsClosedCosetFibred (π : E →* G) (C : Set G) (s0 : C → E) (Z : Set E) (N : Subgroup E) : Prop :=
  IsClosed Z ∧ IsClosed (N : Set E) ∧ N ≤ π.ker ∧ (∀ c : C, s0 c ∈ Z) ∧ (∀ g : G, ∃ z ∈ Z, π z = g) ∧
    (∀ x ∈ Z, ∀ y ∈ Z, π x = π y → x⁻¹ * y ∈ N) ∧ ∀ x ∈ Z, ∀ m ∈ N, x * m ∈ Z

theorem good_univ [T1Space G] (π : E →* G) (C : Set G) (s0 : C → E) (hπ : Continuous π)
    (hs : Function.Surjective π) : IsClosedCosetFibred π C s0 univ π.ker := by
  have hk : ((π.ker : Subgroup E) : Set E) = π ⁻¹' {1} := by ext x; simp
  refine ⟨isClosed_univ, hk ▸ isClosed_singleton.preimage hπ, le_rfl, fun _ => mem_univ _,
    fun g => ?_, fun x _ y _ h => ?_, fun _ _ _ _ => mem_univ _⟩
  · obtain ⟨z, hz⟩ := hs g
    exact ⟨z, mem_univ _, hz⟩
  · simp [MonoidHom.mem_ker, h]

theorem isClosedCosetFibred_sInter_chain [CompactSpace E] [T1Space G] {π : E →* G} {C : Set G} {s0 : C → E}
    (hπ : Continuous π) (c : Set (Set E)) (hcS : c ⊆ {Z | ∃ N, IsClosedCosetFibred π C s0 Z N})
    (hch : IsChain (· ⊆ ·) c) (hne : c.Nonempty) : ∃ N, IsClosedCosetFibred π C s0 (⋂₀ c) N := by
  have hc : ∀ Z ∈ c, ∃ N, IsClosedCosetFibred π C s0 Z N := fun Z hZ => hcS hZ
  choose! Nf hNf using hc
  obtain ⟨Z0, hZ0⟩ := hne
  have hmem : ∀ m : E, m ∈ (⨅ Z ∈ c, Nf Z : Subgroup E) ↔ ∀ Z ∈ c, m ∈ Nf Z := by
    intro m; simp
  have hcoe : ((⨅ Z ∈ c, Nf Z : Subgroup E) : Set E) = ⋂ Z ∈ c, (Nf Z : Set E) := by
    ext m; simp
  refine ⟨⨅ Z ∈ c, Nf Z, isClosed_sInter fun Z hZ => (hNf Z hZ).1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcoe]; exact isClosed_biInter fun Z hZ => (hNf Z hZ).2.1
  · intro m hm
    exact (hNf Z0 hZ0).2.2.1 ((hmem m).1 hm Z0 hZ0)
  · intro c0
    exact mem_sInter.2 fun Z hZ => (hNf Z hZ).2.2.2.1 c0
  · intro g
    have : Nonempty c := ⟨⟨Z0, hZ0⟩⟩
    have hd : Directed (· ⊇ ·) (fun Z : c => (Z : Set E) ∩ π ⁻¹' {g}) := by
      intro a b
      rcases hch.total a.2 b.2 with h | h
      · exact ⟨a, le_rfl, inter_subset_inter_left _ h⟩
      · exact ⟨b, inter_subset_inter_left _ h, le_rfl⟩
    obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ hd
      (fun Z => by
        obtain ⟨y, hy, hyg⟩ := (hNf Z.1 Z.2).2.2.2.2.1 g
        exact ⟨y, hy, hyg⟩)
      (fun Z => (((hNf Z.1 Z.2).1).inter (isClosed_singleton.preimage hπ)).isCompact)
      (fun Z => ((hNf Z.1 Z.2).1).inter (isClosed_singleton.preimage hπ))
    rw [mem_iInter] at hz
    exact ⟨z, mem_sInter.2 fun Z hZ => (hz ⟨Z, hZ⟩).1, (hz ⟨Z0, hZ0⟩).2⟩
  · intro x hx y hy h
    exact (hmem _).2 fun Z hZ => (hNf Z hZ).2.2.2.2.2.1 x (mem_sInter.1 hx Z hZ) y (mem_sInter.1 hy Z hZ) h
  · intro x hx m hm
    exact mem_sInter.2 fun Z hZ => (hNf Z hZ).2.2.2.2.2.2 x (mem_sInter.1 hx Z hZ) m ((hmem m).1 hm Z hZ)

theorem exists_section_of_isClosedCosetFibred_bot [CompactSpace E] [T2Space G] {π : E →* G} {C : Set G} {s0 : C → E}
    (hπ : Continuous π) (hs0π : ∀ c : C, π (s0 c) = c) {Z : Set E} (h : IsClosedCosetFibred π C s0 Z ⊥) :
    ∃ s : G → E, Continuous s ∧ (∀ g : G, π (s g) = g) ∧ ∀ c : C, s c = s0 c := by
  obtain ⟨hZ, -, -, h0, hf, h1, -⟩ := h
  have hu : ∀ x ∈ Z, ∀ y ∈ Z, π x = π y → x = y := fun x hx y hy hxy => by
    have := h1 x hx y hy hxy
    rw [Subgroup.mem_bot, inv_mul_eq_one] at this
    exact this
  choose s hsZ hsπ using hf
  refine ⟨s, continuous_iff_isClosed.2 fun F hF => ?_, hsπ, fun c => ?_⟩
  · have he : s ⁻¹' F = π '' (Z ∩ F) := by
      ext g
      constructor
      · intro hg
        exact ⟨s g, ⟨hsZ g, hg⟩, hsπ g⟩
      · rintro ⟨y, ⟨hyZ, hyF⟩, rfl⟩
        show s (π y) ∈ F
        rw [hu _ (hsZ (π y)) y hyZ (hsπ _)]
        exact hyF
    rw [he]
    exact ((hZ.inter hF).isCompact.image hπ).isClosed
  · exact hu _ (hsZ c) _ (h0 c) (by rw [hsπ, hs0π])

end AbsoluteGrothendieck.CrossedProductExtension.ProfiniteSections
