import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.GoodMapLemmas.Independence
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Compression.BoundedAbove
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.ComplexQuotientBaseChange
open IsLocalRing ArtinAllFields.CyclicPatchedModules ArtinAllFields.EF.RankInduction₂.Ex Set
open Ideal (span)
variable {B : Type} [CommRing B] [IsLocalRing B]

theorem reg_of_indep {𝔟 : Ideal B} [IsRegularLocalRing (B ⧸ 𝔟)] {x : B} (hx : x ∉ 𝔟 ⊔ maximalIdeal B ^ 2) : Reg 𝔟 x := fun y hy => by
  have := ArtinAllFields.RegularLocalRings.isDomain (B ⧸ 𝔟)
  have h : Ideal.Quotient.mk 𝔟 x * Ideal.Quotient.mk 𝔟 y = 0 := by rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]; exact hy
  rcases mul_eq_zero.1 h with h | h
  · exact absurd (Ideal.mem_sup_left (Ideal.Quotient.eq_zero_iff_mem.1 h)) hx
  · exact Ideal.Quotient.eq_zero_iff_mem.1 h

theorem line_one {P : Cx B} {j : ℤ} (ff : IsTermwiseFiniteFree P) (bd : ∀ i > j, Subsingleton (P.X i)) {𝔟 𝔞 : Ideal B} (h : IsLine P 𝔟 j 𝔞)
    {x : B} (r𝔟 : Reg 𝔟 x) (r𝔞 : Reg 𝔞 x) : IsLine P (𝔟 ⊔ span {x}) j (𝔞 ⊔ span {x}) := by
  have one : ∀ 𝔠 : Ideal B, Ann 𝔠 1 0 := fun 𝔠 => OneModule₂.ann_zero.2 fun y hy => by simpa using hy
  have zero : ∀ 𝔠 : Ideal B, Ann 𝔠 0 1 := fun 𝔠 y => by simp [Ideal.span_singleton_one]
  refine Compression₂.line_step bd h ff (S := {x, 0, 1}) (fun y hy => ?_) (by simp)
  rcases hy with rfl | rfl | rfl
  · exact ⟨0, by simp, OneModule₂.ann_zero.2 r𝔟, OneModule₂.ann_zero.2 r𝔞⟩
  · exact ⟨1, by simp, zero 𝔟, zero 𝔞⟩
  · exact ⟨0, by simp, one 𝔟, one 𝔞⟩

theorem line_seq {P : Cx B} {j : ℤ} (ff : IsTermwiseFiniteFree P) (bd : ∀ i > j, Subsingleton (P.X i)) :
    ∀ {n : ℕ} (x : Fin n → B) (𝔟 𝔞 : Ideal B), IsLine P 𝔟 j 𝔞 → Indep 𝔟 x → Indep 𝔞 x → IsRegularLocalRing (B ⧸ 𝔟) →
      IsRegularLocalRing (B ⧸ 𝔞) → IsLine P (𝔟 ⊔ span (range x)) j (𝔞 ⊔ span (range x)) := by
  intro n
  induction n with
  | zero =>
    intro x 𝔟 𝔞 h _ _ _ _
    simpa [range_eq_empty] using h
  | succ n ih =>
    intro x 𝔟 𝔞 h i𝔟 i𝔞 _ _
    have h1 := line_one ff bd h (reg_of_indep i𝔟.head') (reg_of_indep i𝔞.head')
    have single : ∀ 𝔠 : Ideal B, Indep 𝔠 x → IsRegularLocalRing (B ⧸ 𝔠) → IsRegularLocalRing (B ⧸ 𝔠 ⊔ span {x 0}) := fun 𝔠 i _ => by
      have c : Indep 𝔠 (Fin.cons (x 0) (finZeroElim : Fin 0 → B) : Fin 1 → B) :=
        (Indep.nil _).cons (i.mem 0) (by simpa [range_eq_empty] using i.head')
      have := c.regular
      rwa [show range (Fin.cons (x 0) (finZeroElim : Fin 0 → B) : Fin 1 → B) = {x 0} from by ext y; simp] at this
    have := ih (Fin.tail x) (𝔟 ⊔ span {x 0}) (𝔞 ⊔ span {x 0}) h1 i𝔟.tail i𝔞.tail (single 𝔟 i𝔟 ‹_›) (single 𝔞 i𝔞 ‹_›)
    rwa [GoodMapLemmas.span_succ x, ← sup_assoc, ← sup_assoc]

end ArtinAllFieldsProofs.ComplexQuotientBaseChange
