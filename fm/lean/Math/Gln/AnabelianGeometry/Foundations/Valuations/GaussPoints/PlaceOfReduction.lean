import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.ResidueImagePlace
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.ChoiceOfParameter

noncomputable section

namespace PadicSections
namespace G

open B

section
variable {k₁ F : Type} [Field k₁] [Field F] [Algebra k₁ F] (O : ValuationSubring k₁)
  (W : ValuationSubring F) {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
  (res : W →+* Fb)

theorem isLocalHom_of_ker_iff_valuation_lt_one (hker : ∀ a, res a = 0 ↔ W.valuation (a : F) < 1) : IsLocalHom res := by
  constructor
  intro a ha
  exact (ValuationSubring.valuation_eq_one_iff W a).2
    (le_antisymm (W.valuation_le_one a) (not_lt.1 fun h => ha.ne_zero ((hker a).2 h)))

def residueFieldEquivReduction (hsurj : Function.Surjective res) (hker : ∀ a, res a = 0 ↔ W.valuation (a : F) < 1) : IsLocalRing.ResidueField W ≃+* Fb :=
  haveI := isLocalHom_of_ker_iff_valuation_lt_one W res hker
  RingEquiv.ofBijective (IsLocalRing.ResidueField.lift res)
    ⟨(IsLocalRing.ResidueField.lift res).injective, fun x => by
      obtain ⟨a, rfl⟩ := hsurj x
      exact ⟨IsLocalRing.residue W a, IsLocalRing.ResidueField.lift_residue_apply _ _⟩⟩

theorem residueFieldEquivReduction_symm (hsurj : Function.Surjective res) (hker : ∀ a, res a = 0 ↔ W.valuation (a : F) < 1) (a : W) :
    (residueFieldEquivReduction W res hsurj hker).symm (res a) = IsLocalRing.residue W a := by
  apply (residueFieldEquivReduction W res hsurj hker).injective
  rw [RingEquiv.apply_symm_apply]
  have := isLocalHom_of_ker_iff_valuation_lt_one W res hker
  exact (IsLocalRing.ResidueField.lift_residue_apply res a).symm

def reductionImageValuationRing (hsurj : Function.Surjective res) (hker : ∀ a, res a = 0 ↔ W.valuation (a : F) < 1) (u : ValuationSubring F) (hu : u ≤ W) : ValuationSubring Fb :=
  (residueImageValuationRing W u hu).comap (residueFieldEquivReduction W res hsurj hker).symm.toRingHom

theorem reductionImageValuationRing_mem (hsurj : Function.Surjective res) (hker : ∀ a, res a = 0 ↔ W.valuation (a : F) < 1) (u : ValuationSubring F) (hu : u ≤ W) (a : W) :
    res a ∈ reductionImageValuationRing W res hsurj hker u hu ↔ (a : F) ∈ u := by
  unfold reductionImageValuationRing
  rw [ValuationSubring.mem_comap]
  show (residueFieldEquivReduction W res hsurj hker).symm (res a) ∈ _ ↔ _
  rw [residueFieldEquivReduction_symm]
  exact residueImageValuationRing_mem W u hu a

theorem reductionImageValuationRing_lt (hsurj : Function.Surjective res) (hker : ∀ a, res a = 0 ↔ W.valuation (a : F) < 1) (u : ValuationSubring F) (hu : u ≤ W) (a : W) :
    (reductionImageValuationRing W res hsurj hker u hu).valuation (res a) < 1 ↔ u.valuation (a : F) < 1 := by
  rw [valuation_lt_one_iff_mem_and_not_inv_mem, valuation_lt_one_iff_mem_and_not_inv_mem, reductionImageValuationRing_mem]
  have hm := reductionImageValuationRing_mem W res hsurj hker u hu
  constructor
  · rintro ⟨ha, hn⟩
    refine ⟨ha, fun ⟨h0, hi⟩ => hn ⟨?_, ?_⟩⟩
    · have hiW : (a : F)⁻¹ ∈ W := hu hi
      have e1 : res a * res ⟨_, hiW⟩ = 1 := by
        rw [← map_mul, ← map_one res]; congr 1; exact Subtype.ext (by simp [h0])
      exact left_ne_zero_of_mul_eq_one e1
    · have hiW : (a : F)⁻¹ ∈ W := hu hi
      have e1 : res a * res ⟨_, hiW⟩ = 1 := by
        rw [← map_mul, ← map_one res]; congr 1; exact Subtype.ext (by simp [h0])
      rw [inv_eq_of_mul_eq_one_right e1]; exact (hm _).2 hi
  · rintro ⟨ha, hn⟩
    refine ⟨ha, fun ⟨h0, hi⟩ => hn ⟨?_, ?_⟩⟩
    · intro h; apply h0
      rw [show a = 0 from Subtype.ext h, map_zero]
    · have hW1 : W.valuation (a : F) = 1 :=
        le_antisymm (W.valuation_le_one a) (not_lt.1 fun h => h0 ((hker a).2 h))
      obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 ((ValuationSubring.valuation_eq_one_iff W a).2 hW1)
      have hwF : (w : F) = (a : F)⁻¹ :=
        eq_inv_of_mul_eq_one_right (by simpa using congrArg Subtype.val hw)
      have hinv : (res a)⁻¹ = res w := inv_eq_of_mul_eq_one_right (by rw [← map_mul, hw, map_one])
      rw [← hwF]; exact (hm w).1 (hinv ▸ hi)

end

end G
end PadicSections
