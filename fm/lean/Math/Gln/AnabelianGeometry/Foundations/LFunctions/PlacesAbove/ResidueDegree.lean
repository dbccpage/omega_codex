import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.PlacesAbove.FibreCriterion
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.Degree
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceLevels.FrobeniusConjugation
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.DegreeCharacter

noncomputable section

namespace PadicSections
namespace G
namespace ResidueCardinalityDegree

open GaloisActionOnPlaces₄ PlaceFibreFixedField

theorem card_res_congr {F : Type} [Field F] {s t : ValuationSubring F} (h : s = t) :
    Nat.card (IsLocalRing.ResidueField s) = Nat.card (IsLocalRing.ResidueField t) := by
  subst h; rfl

theorem deg_eq {p : ℕ} {ka K : Type} [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (hp : p.Prime) (hK : B.IsFunField ka K) (N : Subgroup (HE.GK K)) [N.Normal]
    (hNo : IsOpen (N : Set (HE.GK K)))
    (hNi : ∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ∀ i, HE.InertAt i w → i ∈ N)
    (C : Subgroup (HE.GK K ⧸ N)) (ka' : Subfield (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (FunctionFieldLFunctionRoots.preimageSubgroupGalois N C))) [Finite ka']
    (hK' : B.IsFunField ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (FunctionFieldLFunctionRoots.preimageSubgroupGalois N C))) (r : ℕ) (hr : Nat.card ka' = Nat.card ka ^ r)
    (x : B.HPlace ka K) (u : ValuationSubring (HE.Cl K)) (hb : HE.below u = x.1) (d : ℕ)
    (hd : HE.DegIs p u d) (g : HE.GK K) (hg : HE.Fr p g u d) (σ : HE.GK K) (f : ℕ) (hf : 1 ≤ f)
    (hfC : (QuotientGroup.mk σ : HE.GK K ⧸ N) * (QuotientGroup.mk g) ^ f * (QuotientGroup.mk σ)⁻¹ ∈ C)
    (hmin : ∀ f', 1 ≤ f' → f' < f →
      (QuotientGroup.mk σ : HE.GK K ⧸ N) * (QuotientGroup.mk g) ^ f' * (QuotientGroup.mk σ)⁻¹ ∉ C) :
    r * (IntermediatePlaceBelow (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (FunctionFieldLFunctionRoots.preimageSubgroupGalois N C)) ka' x (HE.act σ u) (by rw [below_act, hb])).deg / x.deg = f := by
  have : Fact p.Prime := ⟨hp⟩
  have hb1 : HE.below (HE.act σ u) = x.1 := by rw [below_act, hb]
  have hu1 : (HE.act σ u) ≠ ⊤ := by
    intro h; apply x.2.2; rw [← hb1, h]; ext z; simp [HE.below]
  have hI' : ∀ i, HE.InertAt i (HE.act σ u) → i ∈ FunctionFieldLFunctionRoots.preimageSubgroupGalois N C := fun i hi => le_preimageSubgroupGalois N C (hNi (HE.act σ u) hu1 i hi)
  have hd' : HE.DegIs p (HE.act σ u) d := by unfold HE.DegIs; rw [card_res_congr (below_act σ u)]; exact hd
  have hg' : HE.Fr p (σ * g * σ⁻¹) (HE.act σ u) d := FrobeniusOnConstants.fr_conj p g σ u d hg
  have hmemH : ∀ j : ℕ, (σ * g * σ⁻¹) ^ j ∈ FunctionFieldLFunctionRoots.preimageSubgroupGalois N C ↔
      (QuotientGroup.mk σ : HE.GK K ⧸ N) * (QuotientGroup.mk g) ^ j * (QuotientGroup.mk σ)⁻¹ ∈ C := by
    intro j
    change QuotientGroup.mk' N ((σ * g * σ⁻¹) ^ j) ∈ C ↔ _
    rw [conj_pow, map_mul, map_mul, map_pow, map_inv]; rfl
  have hcard := DegreeCardinality.uqadeg_holds p ka K hK (FunctionFieldLFunctionRoots.preimageSubgroupGalois N C) (preimageSubgroupGalois_open N hNo C) (HE.act σ u) hu1 hI' d f _ hd' hg' hf
    ((hmemH f).2 hfC) (fun f' h1 h2 h3 => hmin f' h1 h2 ((hmemH f').1 h3))
  have hK0 : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have hK1 : CharP (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (FunctionFieldLFunctionRoots.preimageSubgroupGalois N C)) p := charP_of_injective_algebraMap (algebraMap K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (FunctionFieldLFunctionRoots.preimageSubgroupGalois N C))).injective p
  have hK2 : CharP ka' p := (ka'.subtype.charP_iff_charP p).2 hK1
  have hy := FunctionFieldLFunctionRoots.card_residueField_eq_card_pow_deg hp hK' (IntermediatePlaceBelow (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (FunctionFieldLFunctionRoots.preimageSubgroupGalois N C)) ka' x (HE.act σ u) hb1)
  have hx := FunctionFieldLFunctionRoots.card_residueField_eq_card_pow_deg hp hK x
  have hxd : 0 < x.deg := FunctionFieldLFunctionRoots.place_deg_pos_of_isFunField hp hK x
  unfold HE.DegIs at hd
  rw [card_res_congr hb, hx] at hd
  rw [Yp_val_eq_comap] at hy
  rw [hy, hr, ← pow_mul, pow_mul p d f, ← hd, ← pow_mul] at hcard
  have h2 : 2 ≤ Nat.card ka := by
    have := Finite.one_lt_card (α := ka); omega
  have heq := Nat.pow_right_injective h2 hcard
  rw [heq, Nat.mul_div_cancel_left f hxd]

end ResidueCardinalityDegree
end G
end PadicSections
