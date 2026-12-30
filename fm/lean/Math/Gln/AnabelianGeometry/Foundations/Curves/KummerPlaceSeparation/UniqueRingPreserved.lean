import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Defs
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaceSeparation.UnitEigenvalue
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaceSeparation.PlaceDeterminedByRoot
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaceSeparation.PlacePullback
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaceSeparation.PrimitiveRoot

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

variable {E : Type} [Field E] {O : ValuationSubring E} {F' : Type} [Field F'] [Algebra E F']
  {Fb' : Type} [Field Fb'] [Algebra (IsLocalRing.ResidueField O) Fb']

theorem goodRed_red_mul₂ (G : GoodRed E O F' Fb') {a b : F'} (ha : a ∈ G.A) (hb : b ∈ G.A) :
    G.red (a * b) = G.red a * G.red b := by
  rw [Defs_red_mem G (G.A.mul_mem _ _ ha hb), Defs_red_mem G ha, Defs_red_mem G hb, ← map_mul]
  rfl

theorem goodRed_red_algebraMap (G : GoodRed E O F' Fb') {c : E} (hc : c ∈ O) :
    G.red (algebraMap E F' c) =
      algebraMap (IsLocalRing.ResidueField O) Fb' (IsLocalRing.residue O ⟨c, hc⟩) := by
  rw [Defs_red_mem G ((G.int_iff c).2 hc), G.res_const c hc]

theorem algEquiv_mem_iff_of_unique_over {F : Type} [Field F] [Algebra F F'] (A : ValuationSubring F)
    (B : ValuationSubring F') (huniq : ∀ B' : ValuationSubring F', B'.comap (algebraMap F F') = A → B' = B)
    (hB : B.comap (algebraMap F F') = A) (σ : F' ≃ₐ[F] F') : ∀ x, σ x ∈ B ↔ x ∈ B := by
  have h : B.comap (σ.toRingEquiv : F' →+* F') = B := by
    apply huniq
    ext x
    change σ (algebraMap F F' x) ∈ B ↔ x ∈ A
    rw [AlgEquiv.commutes, ← hB]; rfl
  intro x
  conv_rhs => rw [← h]
  rfl

theorem inducedAutOnReduction_algebraMap (G : GoodRed E O F' Fb') (σ : F' ≃+* F')
    (hA : ∀ x, σ x ∈ G.A ↔ x ∈ G.A) (hσc : ∀ c : E, σ (algebraMap E F' c) = algebraMap E F' c)
    (c : IsLocalRing.ResidueField O) : InducedAutOnReduction G σ hA
      (algebraMap (IsLocalRing.ResidueField O) Fb' c) = algebraMap (IsLocalRing.ResidueField O) Fb' c := by
  obtain ⟨c0, rfl⟩ := IsLocalRing.residue_surjective c
  have e := goodRed_red_algebraMap G c0.2
  simp only [Subtype.coe_eta] at e
  rw [← e, inducedAutOnReduction_red G σ hA ((G.int_iff _).2 c0.2), hσc]

end G
end PadicSections
