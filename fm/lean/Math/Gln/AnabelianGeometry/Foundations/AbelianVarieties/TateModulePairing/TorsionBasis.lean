import Mathlib

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace PrimeTorsionBasis

theorem basis_l (G : Type) [AddCommGroup G] (l : ℕ) [hl : Fact l.Prime] (d : ℕ)
    (hc : Nat.card {x : G // l • x = 0} = l ^ d) :
    ∃ e : Fin d → G, (∀ i, l • e i = 0) ∧
      ∀ a : Fin d → ℤ, ∑ i, a i • e i = 0 → ∀ i, (l : ℤ) ∣ a i := by
  obtain ⟨S, hSm⟩ : ∃ S : AddSubgroup G, ∀ x, x ∈ S ↔ l • x = 0 :=
    ⟨{ carrier := {x | l • x = 0}
       add_mem' := by
         intro a b ha hb
         simp only [Set.mem_ofPred_eq] at *
         rw [smul_add, ha, hb, add_zero]
       zero_mem' := by simp
       neg_mem' := by
         intro a ha
         simp only [Set.mem_ofPred_eq] at *
         rw [smul_neg, ha, neg_zero] }, fun x => Iff.rfl⟩
  have hS : ∀ x : S, l • x = 0 := fun x => Subtype.ext ((hSm _).1 x.2)
  obtain ⟨instM⟩ : Nonempty (Module (ZMod l) S) := ⟨AddCommGroup.zmodModule hS⟩
  have hcS : Nat.card S = l ^ d := by
    rw [← hc]
    exact Nat.card_congr (Equiv.subtypeEquivRight hSm)
  have hpos : 0 < Nat.card S := by rw [hcS]; exact pow_pos hl.out.pos _
  haveI : Finite S := (Nat.card_pos_iff.1 hpos).2
  letI : Fintype S := Fintype.ofFinite S
  haveI : Module.Finite (ZMod l) S := Module.Finite.of_finite
  have hfr : Module.finrank (ZMod l) S = d := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod l) (V := S)
    rw [ZMod.card, ← Nat.card_eq_fintype_card, hcS] at h1
    exact (Nat.pow_right_injective hl.out.two_le h1).symm
  have : Module.Free (ZMod l) S := Module.Free.of_divisionRing _ _
  let b : Module.Basis (Fin d) (ZMod l) S := @Module.finBasisOfFinrankEq (ZMod l) S _ _ _ (Module.Free.of_divisionRing _ _) _ Module.Finite.of_finite d hfr
  let e : Fin d → S := fun i => b.repr.symm (Finsupp.single i 1)
  have hind : ∀ c : Fin d → ZMod l, ∑ j, c j • e j = 0 → ∀ i, c i = 0 := by
    intro c hc i
    have h2 := congrArg (fun v => b.repr v i) hc
    simp only [e, map_sum, map_smul, LinearEquiv.apply_symm_apply, map_zero,
      Finsupp.coe_zero, Pi.zero_apply] at h2
    rw [Finsupp.finsetSum_apply] at h2
    simpa [Finsupp.single_apply] using h2
  refine ⟨fun i => (e i : G), fun i => (hSm _).1 (e i).2, ?_⟩
  intro a ha i
  have h0 : ∑ j, (a j : ZMod l) • e j = 0 := by
    apply Subtype.ext
    have : ((∑ j, (a j : ZMod l) • e j : S) : G) = ∑ j, a j • (e j : G) := by
      rw [AddSubgroup.val_finsetSum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Int.cast_smul_eq_zsmul]
      rfl
    rw [this, ha]
    rfl
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (hind _ h0 i)

end PrimeTorsionBasis
end G
end PadicSections
