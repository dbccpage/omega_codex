import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Defs

namespace PadicSections
namespace G

theorem cgTopGenAlg_sep {l : ℕ} (hl : l.Prime) {T : Type} :
    ∀ (d : ℕ) (W : Type) [Group W], Nat.card W = l ^ d →
    ∀ ev : T → W →* Multiplicative (ZMod l), (∀ w : W, (∀ t, ev t w = 1) → w = 1) →
    ∃ x : Fin d → T, ∀ w : W, (∀ i, ev (x i) w = 1) → w = 1 := by
  intro d
  induction d with
  | zero =>
    intro W _ hW ev _
    refine ⟨Fin.elim0, fun w _ => ?_⟩
    have : Subsingleton W := (Nat.card_eq_one_iff_unique.mp (by simpa using hW)).1
    exact Subsingleton.elim _ _
  | succ d ih =>
    intro W _ hW ev hsep
    have hl1 : 1 < l := hl.one_lt
    obtain ⟨w0, hw0⟩ : ∃ w0 : W, w0 ≠ 1 := by
      by_contra hc
      push Not at hc
      have : Subsingleton W := ⟨fun a b => by rw [hc a, hc b]⟩
      have h1 : Nat.card W = 1 := Nat.card_unique
      rw [hW] at h1
      exact (ne_of_gt (Nat.one_lt_pow (Nat.succ_ne_zero d) hl1)) h1
    obtain ⟨g, hg⟩ : ∃ g, ev g w0 ≠ 1 := by
      by_contra hc
      push Not at hc
      exact hw0 (hsep w0 hc)
    set f := ev g with hf
    have hfin : Finite W := Nat.finite_of_card_ne_zero (by rw [hW]; positivity)
    have hM : Nat.card (Multiplicative (ZMod l)) = l := by
      have : NeZero l := ⟨hl.ne_zero⟩
      simp [Nat.card_eq_fintype_card, ZMod.card]
    have hrange : f.range = ⊤ := by
      have : Fact (Nat.card (Multiplicative (ZMod l))).Prime := ⟨by rw [hM]; exact hl⟩
      rcases Subgroup.eq_bot_or_eq_top_of_prime_card f.range with h | h
      · exfalso
        apply hg
        have : f w0 ∈ f.range := ⟨w0, rfl⟩
        rw [h] at this
        exact this
      · exact h
    have hidx : f.ker.index = l := by
      rw [Subgroup.index_ker, hrange, Subgroup.card_top, hM]
    have hcard : Nat.card f.ker = l ^ d := by
      have := Subgroup.card_mul_index f.ker
      rw [hidx, hW, pow_succ] at this
      exact Nat.eq_of_mul_eq_mul_right hl.pos this
    obtain ⟨x', hx'⟩ := ih f.ker hcard (fun t => (ev t).comp f.ker.subtype) (by
      intro w hw
      exact Subtype.ext (hsep w.1 hw))
    refine ⟨Fin.cons g x', fun w hw => ?_⟩
    have hk : w ∈ f.ker := by
      have := hw 0
      simpa [hf] using this
    have := hx' ⟨w, hk⟩ (fun i => by simpa using hw i.succ)
    exact congrArg Subtype.val this

end G
end PadicSections
