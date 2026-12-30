import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FreeProL.Statement

namespace PadicSections
namespace G

theorem freeOfSchreierCount_of_parts (h1 : DenseOfSeparatingCharacters) (h2 : KernelDescentThroughCharacters) (h3 : SchreierGeneratorsCharacterKer)
    (h4 : CharacterKerIndexPrime) (h5 : CharacterCardLePowGenerators) (h6 : DenseHomPreservesIndex) (h7 : ComapCharacterKerFromOpen)
    (h8 : OpenSubgroupKerOfFactorization) (l : ℕ) : FreeOfSchreierCount l := by
  intro G _ _ _ _ _ d hl hP hd1 _hD hS x hx
  have hdense := h1 l G d hl hP x hx
  set π : FreeGroup (Fin d) →* G := FreeGroup.lift x with hπ
  have hrange : Set.range π = ((Subgroup.closure (Set.range x) : Subgroup G) : Set G) := by
    rw [← MonoidHom.coe_range, hπ, FreeGroup.range_lift_eq_closure]
  have hπd : Dense (Set.range π) := hrange ▸ hdense
  refine ⟨hdense, ?_⟩
  intro P _ _ hPp f
  set ψ : FreeGroup (Fin d) →* P := FreeGroup.lift f with hψ
  let Q : Subgroup (FreeGroup (Fin d)) → Prop := fun K =>
    (∃ S : Finset (FreeGroup (Fin d)), S.card ≤ K.index * (d - 1) + 1 ∧
      Subgroup.closure (S : Set _) = K) ∧ ∃ H : Subgroup G, IsOpen (H : Set G) ∧ H.comap π = K
  have hQ0 : Q ⊤ := by
    refine ⟨⟨Finset.univ.image FreeGroup.of, ?_, ?_⟩, ⊤, isOpen_univ, by simp⟩
    · rw [Subgroup.index_top]
      calc _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_image_le
        _ = d := by simp
        _ ≤ _ := by omega
    · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, FreeGroup.closure_range_of]
  have hstep : ∀ K, Q K → ∀ χ : K →* Multiplicative (ZMod l), χ ≠ 1 →
      Q ((χ.ker).map K.subtype) := by
    rintro K ⟨⟨S, hSc, hSK⟩, H, hHo, hHK⟩ χ hχ
    obtain ⟨T, hTc, hTK⟩ := h3 l _ hl K S hSK χ hχ
    have hidx := h4 l _ hl K χ hχ
    refine ⟨⟨T, ?_, hTK⟩, ?_⟩
    · rw [hidx]
      calc T.card ≤ l * (S.card - 1) + 1 := hTc
        _ ≤ l * (K.index * (d - 1)) + 1 := by gcongr; omega
        _ = l * K.index * (d - 1) + 1 := by ring
    · subst hHK
      obtain ⟨hfin, hcard⟩ := h5 l _ hl _ S hSK
      have hc : Nat.card (H.comap π →* Multiplicative (ZMod l)) ≤ Nat.card (CgChar l H) := by
        rw [hS H hHo]
        calc _ ≤ l ^ S.card := hcard
          _ ≤ l ^ (H.index * (d - 1) + 1) := by
            apply Nat.pow_le_pow_right hl.pos
            rw [← h6 G _ π hπd H hHo]; exact hSc
      obtain ⟨H', hH'o, hH'⟩ := h7 l G _ π hπd H hHo hfin hc χ
      exact ⟨H', hH'o, hH'⟩
  obtain ⟨-, H, hHo, hHK⟩ := h2 l _ P hl hPp ψ Q hQ0 hstep
  obtain ⟨φ, hφk, hφ⟩ := h8 G _ P π hπd ψ H hHo hHK
  refine ⟨φ, hφk ▸ hHo, fun i => ?_⟩
  have := hφ (FreeGroup.of i)
  simpa [π, ψ] using this

end G
end PadicSections
