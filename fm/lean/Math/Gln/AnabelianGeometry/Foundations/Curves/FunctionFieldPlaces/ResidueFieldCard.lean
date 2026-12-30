import Mathlib
import Gln.AnabelianGeometry.Foundations.Adeles.FunctionFieldIdeles.DivisorsAndWeilDifferentials
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueFieldFinite.Main
import Gln.AnabelianGeometry.Foundations.FunctionFields.Places.Discrete

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace ResidueFieldCardPowDegree

open B

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem resEq (V : HPlace ka K) (a b : V.1) :
    IsLocalRing.residue V.1 a = IsLocalRing.residue V.1 b ↔
      (Submodule.Quotient.mk ⟨(a : K), a.2⟩ : V.ring ⧸ (V.max).comap V.ring.subtype) =
        Submodule.Quotient.mk ⟨(b : K), b.2⟩ := by
  rw [Submodule.Quotient.eq]
  change Ideal.Quotient.mk _ a = Ideal.Quotient.mk _ b ↔ V.1.valuation ((a : K) - (b : K)) < 1
  rw [Ideal.Quotient.eq]
  refine (V.1.valuation_lt_one_iff (a - b)).trans ?_
  norm_cast

theorem card_res (hF : IsFunField ka K) [Finite ka] (V : HPlace ka K) :
    Nat.card (FunctionFieldLFunctionRoots.PlaceResidueField ka K V) = Nat.card ka ^ V.deg := by
  let Q := V.ring ⧸ (V.max).comap V.ring.subtype
  have : FiniteDimensional ka Q := placeResidueFieldFinite_holds ka K hF V
  have : Finite Q := Module.finite_of_finite ka
  let f : V.1 → Q := fun a => Submodule.Quotient.mk ⟨(a : K), a.2⟩
  let F : FunctionFieldLFunctionRoots.PlaceResidueField ka K V → Q := fun r => f (IsLocalRing.residue_surjective r).choose
  have hF1 : ∀ b : V.1, F (IsLocalRing.residue V.1 b) = f b := by
    intro b
    exact (resEq V _ b).1 (IsLocalRing.residue_surjective (IsLocalRing.residue V.1 b)).choose_spec
  have hbij : Function.Bijective F := by
    constructor
    · intro r1 r2 h
      obtain ⟨a1, rfl⟩ := IsLocalRing.residue_surjective r1
      obtain ⟨a2, rfl⟩ := IsLocalRing.residue_surjective r2
      rw [hF1, hF1] at h
      exact (resEq V a1 a2).2 h
    · intro q
      obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact ⟨IsLocalRing.residue V.1 ⟨a, ha⟩, hF1 _⟩
  rw [Nat.card_congr (Equiv.ofBijective F hbij), Module.natCard_eq_pow_finrank (K := ka)]
  rfl

end ResidueFieldCardPowDegree
end G
end PadicSections
