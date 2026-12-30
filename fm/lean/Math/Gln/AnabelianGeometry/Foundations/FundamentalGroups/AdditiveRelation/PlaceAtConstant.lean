import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AdditiveRelation.CommonResidue
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.MobiusCoordinate

noncomputable section

namespace PadicSections
namespace G
namespace PlaceAtConstant

open Polynomial

theorem pt (p : ℕ) [Fact p.Prime] {e : HE.Cl (RatFunc (ZMod p))}
    (he : e ∈ HE.kSet (K := RatFunc (ZMod p)) p) :
    ∃ W : ValuationSubring (HE.Cl (RatFunc (ZMod p))),
      W.valuation ((HE.ratFuncVariableInClosure (F := ZMod p)) - e) < 1 := by
  have hch : CharP (HE.Cl (RatFunc (ZMod p))) p :=
    charP_of_injective_ringHom ((algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))).comp
      (algebraMap (ZMod p) (RatFunc (ZMod p)))).injective p
  obtain ⟨N, hN, heN⟩ := he
  let F : Subfield (HE.Cl (RatFunc (ZMod p))) :=
    (iterateFrobenius (HE.Cl (RatFunc (ZMod p))) p N).eqLocusField (RingHom.id _)
  have hmemF : ∀ x, x ∈ F ↔ x ^ (p ^ N) = x := fun x => by
    show (iterateFrobenius (HE.Cl (RatFunc (ZMod p))) p N) x = x ↔ _
    rw [iterateFrobenius_def]
  have hFk : ∀ x ∈ F, x ∈ HE.kSet (K := RatFunc (ZMod p)) p := fun x hx => ⟨N, hN, (hmemF x).1 hx⟩
  have heF : e ∈ F := (hmemF e).2 heN
  have ht := transcendental_X_of_subset_kSet p F hFk
  have hinj := transcendental_iff_injective.mp ht
  let A : Subalgebra F (HE.Cl (RatFunc (ZMod p))) := Algebra.adjoin F {HE.ratFuncVariableInClosure (F := ZMod p)}
  have hyA : (HE.ratFuncVariableInClosure (F := ZMod p)) - e ∈ A.toSubring :=
    sub_mem (Algebra.subset_adjoin rfl) (A.algebraMap_mem (⟨e, heF⟩ : F))
  let I : Ideal A.toSubring := Ideal.span {⟨_, hyA⟩}
  have hI : I ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro hu
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp hu
    have hbA : (b : HE.Cl (RatFunc (ZMod p))) ∈ (Polynomial.aeval (R := F) (HE.ratFuncVariableInClosure (F := ZMod p))).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact b.2
    obtain ⟨q, hq⟩ := hbA
    have h1 : ((HE.ratFuncVariableInClosure (F := ZMod p)) - e) * (b : HE.Cl (RatFunc (ZMod p))) = 1 :=
      congrArg Subtype.val hb
    have h2 : aeval (HE.ratFuncVariableInClosure (F := ZMod p)) ((X - C (⟨e, heF⟩ : F)) * q) =
        aeval (HE.ratFuncVariableInClosure (F := ZMod p)) (1 : F[X]) := by
      rw [map_mul, map_one, map_sub, aeval_X, aeval_C]
      have : (aeval (HE.ratFuncVariableInClosure (F := ZMod p))) q = (b : HE.Cl (RatFunc (ZMod p))) := hq
      rw [this]
      exact h1
    have h3 := hinj h2
    exact Polynomial.not_isUnit_X_sub_C _ (IsUnit.of_mul_eq_one _ h3)
  obtain ⟨B, -, hB⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  exact ⟨B, (ValuationSubring.mem_nonunits_iff B).1 (hB ⟨_, Ideal.subset_span rfl, rfl⟩)⟩

end PlaceAtConstant
end G
end PadicSections
