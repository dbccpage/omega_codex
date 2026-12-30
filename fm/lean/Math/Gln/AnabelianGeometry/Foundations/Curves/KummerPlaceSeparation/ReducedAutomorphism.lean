import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.ReductionOfPlaces
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaceSeparation.UnitEigenvalue

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

variable {E : Type} [Field E] {O : ValuationSubring E} {F' : Type} [Field F'] [Algebra E F']
  {Fb' : Type} [Field Fb'] [Algebra (IsLocalRing.ResidueField O) Fb']

def AutOnGoodReductionRing (G : GoodRed E O F' Fb') (σ : F' ≃+* F') (hA : ∀ x, σ x ∈ G.A ↔ x ∈ G.A) :
    G.A →+* G.A where
  toFun a := ⟨σ a, (hA a).2 a.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

theorem goodRed_valuation_map_lt_one_iff (G : GoodRed E O F' Fb') (σ : F' ≃+* F') (hA : ∀ x, σ x ∈ G.A ↔ x ∈ G.A)
    (x : F') : G.A.valuation (σ x) < 1 ↔ G.A.valuation x < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_notMem₁₂, valuation_lt_one_iff_eq_zero_or_inv_notMem₁₂, ← map_inv₀, hA, map_eq_zero_iff _ σ.injective]

theorem ker_res_le_ker_comp_autOnGoodReductionRing (G : GoodRed E O F' Fb') (σ : F' ≃+* F') (hA : ∀ x, σ x ∈ G.A ↔ x ∈ G.A) :
    RingHom.ker G.res ≤ RingHom.ker (G.res.comp (AutOnGoodReductionRing G σ hA)) := by
  intro a ha
  rw [RingHom.mem_ker] at ha ⊢
  rw [RingHom.comp_apply, G.res_eq_zero]
  rw [G.res_eq_zero] at ha
  exact (goodRed_valuation_map_lt_one_iff G σ hA a).2 ha

def InducedAutOnReduction (G : GoodRed E O F' Fb') (σ : F' ≃+* F') (hA : ∀ x, σ x ∈ G.A ↔ x ∈ G.A) :
    Fb' →+* Fb' :=
  G.res.liftOfRightInverseAux (Function.surjInv G.res_surj)
    (Function.rightInverse_surjInv G.res_surj) (G.res.comp (AutOnGoodReductionRing G σ hA))
    (ker_res_le_ker_comp_autOnGoodReductionRing G σ hA)

theorem inducedAutOnReduction_res (G : GoodRed E O F' Fb') (σ : F' ≃+* F')
    (hA : ∀ x, σ x ∈ G.A ↔ x ∈ G.A) (a : G.A) :
    InducedAutOnReduction G σ hA (G.res a) = G.res ⟨σ a, (hA a).2 a.2⟩ :=
  RingHom.liftOfRightInverseAux_comp_apply _ _ _ _ _ a

theorem inducedAutOnReduction_red (G : GoodRed E O F' Fb') (σ : F' ≃+* F')
    (hA : ∀ x, σ x ∈ G.A ↔ x ∈ G.A) {x : F'} (hx : x ∈ G.A) :
    InducedAutOnReduction G σ hA (G.red x) = G.red (σ x) := by
  rw [Defs_red_mem G hx, Defs_red_mem G ((hA x).2 hx)]
  exact inducedAutOnReduction_res G σ hA ⟨x, hx⟩

theorem inducedAutOnReduction_surj (G : GoodRed E O F' Fb') (σ : F' ≃+* F')
    (hA : ∀ x, σ x ∈ G.A ↔ x ∈ G.A) : Function.Surjective (InducedAutOnReduction G σ hA) := by
  intro b
  obtain ⟨a, rfl⟩ := G.res_surj b
  have hs : σ.symm a ∈ G.A := (hA _).1 (by simp)
  refine ⟨G.res ⟨σ.symm a, hs⟩, ?_⟩
  rw [inducedAutOnReduction_res]
  congr 1
  exact Subtype.ext (by simp)

end G
end PadicSections
