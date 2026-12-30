import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VirtualCharacters.Decomposition.TraceSplitting

namespace AbsoluteGrothendieck.VirtualCharacterLemmas.IrreducibleDecomposition₃
noncomputable section

open Module

theorem dec_step {G : Type} [Group G] [Fintype G] {d : ℕ} (σ : Representation ℂ G (Fin d → ℂ))
    (W : Submodule ℂ (Fin d → ℂ)) (hW : ∀ g, ∀ v ∈ W, σ g v ∈ W) (h0 : W ≠ ⊥) (h1 : W ≠ ⊤) :
    ∃ (p q : Submodule ℂ (Fin d → ℂ)) (σp : Representation ℂ G p) (σq : Representation ℂ G q),
      finrank ℂ p < d ∧ finrank ℂ q < d ∧ σ.character = σp.character + σq.character := by
  have : NeZero (Nat.card G : ℂ) := ⟨by simp [Nat.card_eq_fintype_card]⟩
  let Wσ : Subrepresentation σ := ⟨W, fun g v hv => hW g v hv⟩
  obtain ⟨W', hc⟩ := exists_isCompl Wσ
  have hc' := isCompl_toSubmodule hc
  refine ⟨W, W'.toSubmodule, Wσ.toRepresentation, W'.toRepresentation, ?_, ?_,
    char_split σ Wσ W' hc'⟩
  · have := Submodule.finrank_lt h1
    simpa using this
  · have hne : W'.toSubmodule ≠ ⊤ := by
      intro e
      apply h0
      have := hc'.inf_eq_bot
      rwa [e, inf_top_eq] at this
    have := Submodule.finrank_lt hne
    simpa using this

theorem dec_rep (G : Type) [Group G] [Fintype G] : ∀ (n : ℕ) (V : Type) [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V], finrank ℂ V = n → ∀ ρ : Representation ℂ G V,
    ∃ s : Multiset (G → ℂ), (∀ ξ ∈ s, Irr ξ) ∧ ρ.character = s.sum := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ hn ρ
  by_cases hd : finrank ℂ V = 0
  · refine ⟨0, by simp, ?_⟩
    funext g
    rw [← mat_trace]
    have : IsEmpty (Fin (finrank ℂ V)) := by rw [hd]; infer_instance
    simp [Matrix.trace]
  by_cases hi : Irred (mat ρ)
  · refine ⟨{ρ.character}, ?_, by simp⟩
    intro ξ hξ
    rw [Multiset.mem_singleton] at hξ
    subst hξ
    exact ⟨_, mat ρ, hi, fun g => (mat_trace ρ g).symm⟩
  have hex : ∃ W : Submodule ℂ (Fin (finrank ℂ V) → ℂ),
      (∀ g, ∀ v ∈ W, (mat ρ g).mulVec v ∈ W) ∧ W ≠ ⊥ ∧ W ≠ ⊤ := by
    by_contra hne
    push Not at hne
    apply hi
    refine ⟨Nat.pos_of_ne_zero hd, fun W hW => ?_⟩
    by_cases hb : W = ⊥
    · exact Or.inl hb
    · exact Or.inr (hne W hW hb)
  obtain ⟨W, hW, h0, h1⟩ := hex
  obtain ⟨p, q, σp, σq, hp, hq, he⟩ :=
    dec_step (lin (mat ρ)) W (fun g v hv => by simpa [Matrix.toLin'_apply] using hW g v hv) h0 h1
  obtain ⟨s1, hs1, e1⟩ := ih _ (by omega) p rfl σp
  obtain ⟨s2, hs2, e2⟩ := ih _ (by omega) q rfl σq
  refine ⟨s1 + s2, ?_, ?_⟩
  · intro ξ hξ
    rcases Multiset.mem_add.1 hξ with h | h
    exacts [hs1 _ h, hs2 _ h]
  · have hl : (lin (mat ρ)).character = ρ.character := funext fun g => by
      rw [lin_char, mat_trace]
    rw [Multiset.sum_add, ← e1, ← e2, ← he, hl]

theorem dec_main : CharacterSumOfIrreducibles := by
  intro G _ _ θ hθ
  obtain ⟨d, ρ, hρ⟩ := hθ
  obtain ⟨s, hs, e⟩ := dec_rep G _ (Fin d → ℂ) rfl (lin ρ)
  refine ⟨s, hs, ?_⟩
  funext g
  rw [hρ g, ← lin_char, e]

end
end AbsoluteGrothendieck.VirtualCharacterLemmas.IrreducibleDecomposition₃
