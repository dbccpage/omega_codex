import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PlacesAndDivisors.NormStatement
import Gln.AnabelianGeometry.Foundations.Curves.PlacesAndDivisors.UniformizerExistence
import Gln.AnabelianGeometry.Foundations.Curves.DivisorOfNorm.NormDivisor
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueFieldFinite.Main
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.PlaceBelow

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open PadicSections.B PadicSections.H

theorem finite_residueField_of_isFunField {k F : Type} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunField k F) (P : HPlace k F) : Finite (IsLocalRing.ResidueField P.1) := by
  have := placeResidueFieldFinite_holds k F hF P
  have : Finite (P.ring ⧸ (P.max).comap P.ring.subtype) := Module.finite_of_finite k
  exact Finite.of_equiv _ (PlaceResidueFieldEquiv P).toEquiv

theorem normDivisorDegreeFormula_holds : NormDivisorDegreeFormula := by
  intro k' K' K'' _ _ _ _ _ _ _ _ hF hfd hsep R _ ν a D' D'' ha hD' hD'' bel hbel f hf
  classical
  have := hfd
  have := hsep
  have : Fact (IsFunField k' K') := ⟨hF⟩
  have hU'' : ∀ Q : HPlace k' K'', ∃ t : K'', IsUnif Q t := fun Q => ExtensionUniformizerExists.ext hF Q
  have hb : algebraMap K' K'' a ≠ 0 := (map_ne_zero _).2 ha
  have hN := isDivOf_algebraNorm (F' := K') hU'' _ hb D'' hD''
  rw [Algebra.norm_algebraMap] at hN
  have hres : ∀ x : HPlace k' K'', LNormA_res (F' := K') x = bel x := fun x =>
    Subtype.ext (hbel x).symm
  have hrf : ∀ x : HPlace k' K'', RelativeResidueDegree (F' := K') (k := k') x = f x := by
    intro x
    have h1 := card_residueField_restrict (F' := K') (k := k') x
    rw [hres x, hf x] at h1
    have := finite_residueField_of_isFunField hF (bel x)
    have h2 : 1 < Nat.card (IsLocalRing.ResidueField (bel x).1) := Finite.one_lt_card
    exact (Nat.pow_right_injective (by omega) h1).symm
  have hpow : IsDivOf k' K' (a ^ Module.finrank K' K'') (Module.finrank K' K'' • D') := by
    intro V t ht
    rw [map_pow, hD' V t ht, Finsupp.smul_apply, nsmul_eq_mul, mul_comm, zpow_mul, zpow_natCast]
  have hE : (D''.sum fun Q m => Finsupp.single (LNormA_res (F' := K') Q)
      (m * (RelativeResidueDegree (F' := K') (k := k') Q : ℤ))) = Module.finrank K' K'' • D' := by
    ext V
    obtain ⟨t, ht⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hF V
    exact PlaceRestriction₂.exp_inj ht ((hN V t ht).symm.trans (hpow V t ht))
  let g : HPlace k' K' → ℤ → R := fun w m => ν w ^ m
  have hLHS : ∏ x ∈ D''.support, ν (bel x) ^ ((f x : ℤ) * D'' x) =
      (D''.sum fun Q m => Finsupp.single (LNormA_res (F' := K') Q)
        (m * (RelativeResidueDegree (F' := K') (k := k') Q : ℤ))).prod g := by
    rw [Finsupp.prod_sum_index (fun _ => zpow_zero _) (fun a b₁ b₂ => zpow_add (ν a) b₁ b₂)]
    refine Finset.prod_congr rfl fun x _ => ?_
    show _ = (Finsupp.single (LNormA_res (F' := K') x)
      (D'' x * (RelativeResidueDegree (F' := K') (k := k') x : ℤ))).prod g
    rw [Finsupp.prod_single_index (show g _ 0 = 1 from zpow_zero _), hres x, hrf x, mul_comm]
  have hsm : ∀ m : ℕ, (m • D').prod g = (D'.prod g) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [succ_nsmul, Finsupp.prod_add_index' (fun _ => zpow_zero _)
        (fun a b₁ b₂ => zpow_add (ν a) b₁ b₂), ih, pow_succ]
  rw [hLHS, hE, hsm]
  rfl

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
