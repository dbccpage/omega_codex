import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.KummerCover.PointStatements
import Gln.AnabelianGeometry.Foundations.Ordinarity.Divisors.ZerosFinite
import Gln.AnabelianGeometry.Foundations.WildCovers.LaurentExpansion.DiscretePlaces
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.Uniformizer
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.DivisorFromOrders

noncomputable section

namespace PadicSections
namespace H

open PadicSections.B

theorem unitValueNeZero_holds : UnitValueNeZero := by
  intro K F _ _ _ W a hW ha
  have haW : a ∈ W.1 := (W.1.valuation_le_one_iff a).1 ha.le
  have h1 : (Submodule.Quotient.mk (⟨1, W.1.one_mem⟩ : W.ring) :
      W.ring ⧸ (W.max).comap W.ring.subtype) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    show ¬ W.1.valuation 1 < 1
    simp
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ h1).mp hW
    (Submodule.Quotient.mk (⟨a, haW⟩ : W.ring))
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Submodule.mem_comap] at hc
  have hc' : W.1.valuation (c • (1 : F) - a) < 1 := hc
  rw [Algebra.smul_def, mul_one, ← Valuation.map_neg, neg_sub] at hc'
  refine ⟨c, ?_, hc'⟩
  rintro rfl
  rw [map_zero, sub_zero, ha] at hc'
  exact lt_irrefl _ hc'

private theorem finite_zeros_of_isFunField {K F : Type} [Field K] [Field F] [Algebra K F]
    (hF : IsFunField K F) {f : F} (hf0 : f ≠ 0) :
    {V : HPlace K F | V.1.valuation f < 1}.Finite := by
  by_cases hc : f ∈ Set.range (algebraMap K F)
  · obtain ⟨c, rfl⟩ := hc
    have hc0 : c ≠ 0 := fun h => hf0 (by rw [h, map_zero])
    refine Set.finite_empty.subset fun V hV => ?_
    change V.1.valuation (algebraMap K F c) < 1 at hV
    rw [PadicSections.V.CPDeg1_vconst V hc0] at hV
    exact (lt_irrefl _ hV).elim
  have htr : Transcendental K f := fun halg => hc (hF.2.2 f halg)
  have := PadicSections.V.CPDeg1_alg hF htr
  have := PadicSections.Y.Fin_fd hF htr
  by_contra hinf
  let e := Set.Infinite.natEmbedding _ hinf
  let N := Module.finrank (IntermediateField.adjoin K ({f} : Set F)) F + 1
  let V : Fin N → HPlace K F := fun i => (e i).1
  have hV : ∀ i, (V i).1.valuation f < 1 := fun i => (e i).2
  have hinj : Function.Injective V := by
    intro i j h
    exact Fin.ext (e.injective (Subtype.ext h))
  have := PadicSections.O.card_zeros_le_finrank_adjoin₂ hf0 (hV ⟨0, Nat.succ_pos _⟩) V hV hinj
  omega

theorem finiteNonunitPlaces_holds : FiniteNonunitPlaces := by
  intro K F _ _ _ hF f hf0
  refine ((finite_zeros_of_isFunField hF hf0).union (finite_zeros_of_isFunField hF (inv_ne_zero hf0))).subset ?_
  intro W hW
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hW ⊢
  rcases lt_or_gt_of_ne hW with h | h
  · exact Or.inl h
  · right
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ h

theorem divisorIsMultiple_holds : DivisorIsMultiple := by
  intro K F _ _ _ hF n f hf0 hdiv
  obtain ⟨D0, hD0⟩ := PadicSections.K.HyperellipticPrincipalDivisors.div_of_local (K := K) (h := f)
    (fun V => by
      obtain ⟨t, ht⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hF V
      exact ⟨t, ht, PadicSections.Y.B_disc hF V ht hf0⟩)
    (finiteNonunitPlaces_holds K F hF f hf0)
  have hdvd : ∀ V : HPlace K F, (n : ℤ) ∣ D0 V := by
    intro V
    obtain ⟨t, ht⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hF V
    obtain ⟨h, hh⟩ := hdiv V
    have hpn : h ^ n ≠ 0 := fun h0 => by
      rw [h0, div_zero, map_zero] at hh
      exact zero_ne_one hh
    have hf_eq : V.1.valuation f = V.1.valuation h ^ n := by
      calc V.1.valuation f = V.1.valuation (f / h ^ n * h ^ n) := by
            rw [div_mul_cancel₀ f hpn]
        _ = V.1.valuation h ^ n := by rw [map_mul, hh, one_mul, map_pow]
    have hm : ∃ m : ℤ, V.1.valuation f = V.1.valuation t ^ ((n : ℤ) * m) := by
      by_cases h0 : h = 0
      · have hn : n = 0 := by
          by_contra hn
          exact hpn (by rw [h0, zero_pow hn])
        refine ⟨0, ?_⟩
        rw [hf_eq, hn, pow_zero, mul_zero, zpow_zero]
      · obtain ⟨m, hm⟩ := PadicSections.Y.B_disc hF V ht h0
        refine ⟨m, ?_⟩
        rw [hf_eq, hm, ← zpow_natCast, ← zpow_mul, mul_comm m]
    obtain ⟨m, hm⟩ := hm
    have := PadicSections.K.HyperellipticPrincipalDivisors.unif_zpow_inj V ht ((hD0 V t ht).symm.trans hm)
    exact ⟨m, this⟩
  refine ⟨Finsupp.mapRange (fun z : ℤ => z / (n : ℤ)) (by simp) D0, fun V t ht => ?_⟩
  rw [hD0 V t ht]
  congr 1
  rw [Finsupp.smul_apply, Finsupp.mapRange_apply, nsmul_eq_mul, Int.mul_ediv_cancel' (hdvd V)]

end H
end PadicSections
