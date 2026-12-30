import Gln.Functoriality.Statements.Statements.Cuspidality.PrimeBaseChange
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.IrreducibleIffStableSubspaces

theorem irr_iff {G : Type} [Group G] {N : ℕ} (ρ : G →* GL (Fin N) ℂ)
    (R : Representation ℂ G (Fin N → ℂ)) (hR : ∀ g y, R g y = Matrix.mulVec (ρ g).val y) :
    R.IsIrreducible ↔ (∀ W : Submodule ℂ (Fin N → ℂ), (∀ g, ∀ y ∈ W, Matrix.mulVec (ρ g).val y ∈ W) → W = ⊥ ∨ W = ⊤) ∧ 0 < N := by
  constructor
  · intro h
    refine ⟨fun W hW => ?_, ?_⟩
    · have hs : ∀ (g : G) ⦃v : Fin N → ℂ⦄, v ∈ W → R g v ∈ W := fun g v hv => by
        rw [hR]; exact hW g v hv
      rcases h.eq_bot_or_eq_top ⟨W, hs⟩ with e | e
      · exact Or.inl (congrArg Subrepresentation.toSubmodule e)
      · exact Or.inr (congrArg Subrepresentation.toSubmodule e)
    · by_contra hN
      have hN0 : N = 0 := by omega
      subst hN0
      obtain ⟨x, y, hxy⟩ := h.toNontrivial.exists_pair_ne
      apply hxy
      apply Subrepresentation.toSubmodule_injective
      exact Subsingleton.elim _ _
  · rintro ⟨hW, hN⟩
    have hbt : (⊥ : Subrepresentation R) ≠ ⊤ := by
      intro e
      have e' : (⊥ : Submodule ℂ (Fin N → ℂ)) = ⊤ := congrArg Subrepresentation.toSubmodule e
      have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
      exact bot_ne_top e'
    refine { exists_pair_ne := ⟨⊥, ⊤, hbt⟩, eq_bot_or_eq_top := fun S => ?_ }
    rcases hW S.toSubmodule (fun g y hy => by rw [← hR]; exact S.apply_mem_toSubmodule g hy) with e | e
    · exact Or.inl (Subrepresentation.toSubmodule_injective e)
    · exact Or.inr (Subrepresentation.toSubmodule_injective e)

end TransferCuspidality.IrreducibleIffStableSubspaces
namespace TransferCuspidality

theorem galIrr : TransferCuspidality.CuspidalityInputs → TransferCuspidality.ClassFunctionMatching → TransferCuspidality.ArtinGaloisTypePairing → TransferCuspidality.FiniteGroupCharacterTheory₂ → TransferCuspidality.FiniteLevelGaloisComparison → TransferCuspidality.GalIrr := by
  intro K _ hQ hC hL F _ _ N ρ b hc hA hb
  obtain ⟨L, hNF, hG, ρ', hρ⟩ := (hL F N).1 ρ hc
  have hM : MatchesFrobeniusPowers (trc ρ') b := (((hL F N).2 L ρ ρ' hρ).2.2 b).1 ⟨hc, hb⟩
  have hq := hQ F L hG N N ρ' ρ' b b hM hM hA hA
  have hcr := (K.pr F).crit b hA
  let _ : Fintype Gal(L/F) := Fintype.ofFinite _
  have hch := (hC Gal(L/F) N ρ' ρ').1
  have hq' : (Nat.card Gal(L/F) : ℂ) * homPoleOrder b b = ∑ g, trc ρ' g * trc ρ' g⁻¹ := by
    convert hq
  have hcard : (Nat.card Gal(L/F) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := Gal(L/F))).ne'
  have hone : homPoleOrder b b = 1 ↔ ∑ g, trc ρ' g * trc ρ' g⁻¹ = Nat.card Gal(L/F) := by
    rw [← hq']
    constructor
    · intro e; rw [e]; simp
    · intro e
      have : (homPoleOrder b b : ℂ) = 1 := by
        apply mul_left_cancel₀ hcard
        simpa using e
      exact_mod_cast this
  have hsurj : Function.Surjective fun g : Gal(AlgebraicClosure F/F) => g.restrictNormal L :=
    AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := L) (AlgebraicClosure F)
  have hst : ∀ W : Submodule ℂ (Fin N → ℂ), (∀ g, ∀ y ∈ W, Matrix.mulVec (ρ g).val y ∈ W) ↔
      ∀ g, ∀ y ∈ W, Matrix.mulVec (ρ' g).val y ∈ W := by
    intro W
    constructor
    · intro h g y hy
      obtain ⟨g', rfl⟩ := hsurj g
      have := h g' y hy
      rwa [hρ] at this
    · intro h g y hy
      rw [hρ]
      exact h _ y hy
  rw [hcr, hone, ← hch, IrreducibleIffStableSubspaces.irr_iff ρ (ArtinSatoTate.rep ρ) (fun g y => rfl)]
  simp only [hst]

end TransferCuspidality
