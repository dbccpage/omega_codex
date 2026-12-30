import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.DoubleCosetRepresentatives
set_option autoImplicit false
open scoped Classical
noncomputable section

namespace ArtinGaloisProofs.CosetRepresentativeExistence

theorem reps_general {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G] (U : Subgroup G)
    (hUo : IsOpen (U : Set G)) (hUc : IsCompact (U : Set G)) (t : G) :
    ∃ Rs : Finset G, ((∀ x ∈ Rs, ∃ u ∈ U, ∃ u' ∈ U, x = u * t * u') ∧
      ∀ y, (∃ u ∈ U, ∃ u' ∈ U, y = u * t * u') → ∃! x, x ∈ Rs ∧ x⁻¹ * y ∈ U) ∧ ∀ x ∈ Rs, x * t⁻¹ ∈ U := by
  set W : Set G := (U : Set G) ∩ (fun g => t⁻¹ * g * t) ⁻¹' (U : Set G) with hWdef
  have hWo : IsOpen W := hUo.inter (hUo.preimage (by fun_prop))
  have hcov : (U : Set G) ⊆ ⋃ u : U, (fun g => ((u : G))⁻¹ * g) ⁻¹' W := by
    intro u hu
    refine Set.mem_iUnion.2 ⟨⟨u, hu⟩, ?_⟩
    show (u⁻¹ * u) ∈ W
    rw [inv_mul_cancel]
    refine ⟨U.one_mem, ?_⟩
    show t⁻¹ * 1 * t ∈ U
    simp
  obtain ⟨F, hF⟩ := hUc.elim_finite_subcover _ (fun u => hWo.preimage (by fun_prop)) hcov
  let S : Finset G := F.image (fun u : U => (u : G) * t)
  let f : G ⧸ U → G := fun c => if h : ∃ x ∈ S, (x : G ⧸ U) = c then h.choose else 1
  have hf : ∀ s ∈ S, f (s : G ⧸ U) ∈ S ∧ ((f (s : G ⧸ U) : G) : G ⧸ U) = (s : G ⧸ U) := by
    intro s hs
    have h : ∃ x ∈ S, (x : G ⧸ U) = (s : G ⧸ U) := ⟨s, hs, rfl⟩
    simp only [f, dif_pos h]
    exact h.choose_spec
  have hSt : ∀ x ∈ S, x * t⁻¹ ∈ U := by
    intro x hx
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hx
    simp
  let T : Finset (G ⧸ U) := Finset.image (QuotientGroup.mk : G → G ⧸ U) S
  refine ⟨T.image f, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨u, -, hu⟩ := Finset.mem_image.1 (hf s hs).1
    exact ⟨u, u.2, 1, U.one_mem, by rw [← hu, mul_one]⟩
  · rintro y ⟨u, hu, u', hu', rfl⟩
    obtain ⟨v, hvF, hv⟩ := Set.mem_iUnion₂.1 (hF hu)
    obtain ⟨-, hv2⟩ := hv
    have hv2' : t⁻¹ * ((v : G)⁻¹ * u) * t ∈ U := hv2
    have hyv : ((v : G) * t)⁻¹ * (u * t * u') ∈ U := by
      have : ((v : G) * t)⁻¹ * (u * t * u') = (t⁻¹ * ((v : G)⁻¹ * u) * t) * u' := by group
      rw [this]; exact U.mul_mem hv2' hu'
    have hsS : (v : G) * t ∈ S := Finset.mem_image.2 ⟨v, hvF, rfl⟩
    have hmk : (((v : G) * t : G) : G ⧸ U) = ((u * t * u' : G) : G ⧸ U) := QuotientGroup.eq.2 hyv
    refine ⟨f (((v : G) * t : G) : G ⧸ U), ⟨Finset.mem_image.2 ⟨_, Finset.mem_image.2 ⟨_, hsS, rfl⟩, rfl⟩, ?_⟩, ?_⟩
    · apply QuotientGroup.eq.1
      rw [(hf _ hsS).2, hmk]
    · rintro x ⟨hx, hxy⟩
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hc
      have h1 : ((f (s : G ⧸ U) : G) : G ⧸ U) = ((u * t * u' : G) : G ⧸ U) := QuotientGroup.eq.2 hxy
      rw [(hf s hs).2] at h1
      rw [h1, ← hmk]
  · intro x hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hc
    exact hSt _ (hf s hs).1

end ArtinGaloisProofs.CosetRepresentativeExistence

theorem ArtinGalois.Fam.repsEx_holds : ArtinGalois.Fam.RepsEx := by
  unfold ArtinGalois.Fam.RepsEx
  intro B D U hUo hUc t
  exact ArtinGaloisProofs.CosetRepresentativeExistence.reps_general U hUo hUc t
