import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.CharacterCount.InductiveStep

namespace PadicSections
namespace G

theorem card_continuousZModChar_pow_zero {l : ℕ} {G : Type} [Group G] [TopologicalSpace G] (H : Subgroup G) :
    Nat.card (continuousZModChar H (l ^ 0)) = 1 := by
  have : Subsingleton (Multiplicative (ZMod (l ^ 0))) := by
    rw [pow_zero]; infer_instance
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun f g => Subtype.ext (MonoidHom.ext fun x => Subsingleton.elim _ _)⟩,
    ⟨⟨1, by rw [MonoidHom.ker_one, Subgroup.coe_top]; exact isOpen_univ⟩⟩⟩

theorem characterCount_prime_pow_of_lifting (l : ℕ) : CharacterCountPrimePowOfLifting l := by
  intro G _ _ _ _ _ hl _ hL H hH r hr c hc
  clear hc
  unfold HasCharacterRankAtPower
  show Nat.card (continuousZModChar H (l ^ c)) = l ^ (c * r)
  induction c with
  | zero => rw [card_continuousZModChar_pow_zero, zero_mul, pow_zero]
  | succ c ih =>
    rw [card_continuousZModChar_pow_succ hl hL hH c, ih, show Nat.card (CgChar l H) = l ^ r from hr,
      ← pow_add]
    congr 1
    ring

end G
end PadicSections
