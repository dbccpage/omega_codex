import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DegreeOneDivisor.DegreeLemmas
import Gln.AnabelianGeometry.Foundations.Curves.DegreeOneDivisor.PowerFixedElements
import Gln.AnabelianGeometry.Foundations.Curves.DegreeOneDivisor.IrreduciblePolynomials
import Gln.AnabelianGeometry.Foundations.Curves.DegreeOneDivisor.SplittingFieldFrobenius
import Gln.AnabelianGeometry.Foundations.Curves.DegreeOneDivisor.RootsFixedByFrobenius
import Gln.AnabelianGeometry.Foundations.Curves.Chebotarev.Main

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem existsDivisorDegreeOne_of (hBase : Base) : ExistsDivisorDegreeOne := by
  intro ka K _ _ _ _ hF
  classical
  have hB := hBase ka K hF
  obtain ⟨P⟩ := nonempty_place_of_isFunField₂ hB hF
  have hd : 1 ≤ P.deg := (hB.2.2.2.2.2.2.1 P).1
  obtain ⟨f, hm, hf, hfd⟩ := exists_monic_irreducible_natDegree_eq ka P.deg hd
  obtain ⟨r, σ, hr, hσ⟩ := exists_splittingField_root_aut_eq_pow_card hF.2.2 hf hm
  haveI : Fintype ka := Fintype.ofFinite ka
  obtain ⟨p, hp⟩ := CharP.exists ka
  obtain ⟨n, hpp, hcard⟩ := FiniteField.card ka p
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  haveI : ExpChar (SplittingField (f.map (algebraMap ka K))) p := ExpChar.prime hpp
  have hq : Nat.card ka = p ^ (n : ℕ) := by rw [Nat.card_eq_fintype_card, hcard]
  have hq2 : 2 ≤ Nat.card ka := by
    rw [hq]; exact le_trans hpp.two_le (Nat.le_self_pow n.ne_zero _)
  have hsep : (f.map (algebraMap ka K)).Separable := (PerfectField.separable_of_irreducible hf).map
  have hgal : IsGalois K (SplittingField (f.map (algebraMap ka K))) :=
    IsGalois.of_separable_splitting_field hsep
  have hC := FunctionFieldChebotarev.weak_chebotarev_holds ka K (SplittingField (f.map (algebraMap ka K))) hF inferInstance hgal σ
  obtain ⟨v, ⟨hvt, w, hw, -, hfr⟩⟩ := hC.nonempty
  have hvka : ∀ c : ka, algebraMap ka K c ∈ v := fun c =>
    mem_valuationSubring_of_pow_fixed v hq2 (by rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card])
  let V : B.HPlace ka K := ⟨v, hvka, hvt⟩
  have hcardV : Nat.card (IsLocalRing.ResidueField v) = Nat.card ka ^ V.deg :=
    (hB.2.2.2.2.2.2.1 V).2
  have hm1 : 1 ≤ V.deg := (hB.2.2.2.2.2.2.1 V).1
  have hrQ : r ^ (Nat.card ka ^ P.deg) = r := by
    have := root_pow_card_pow_natDegree hf hr; rwa [hfd] at this
  have hQ2 : 2 ≤ Nat.card ka ^ P.deg := le_trans hq2 (Nat.le_self_pow (by omega) _)
  have hrw : r ∈ w := mem_valuationSubring_of_pow_fixed w hQ2 hrQ
  have hlt := hfr r hrw
  rw [hσ, hcardV] at hlt
  have hQp : Nat.card ka ^ P.deg = p ^ ((n : ℕ) * P.deg) := by rw [hq, pow_mul]
  have hfixpow : ∀ j : ℕ, (r ^ j) ^ (Nat.card ka ^ P.deg) = r ^ j := by
    intro j; rw [← pow_mul, mul_comm, pow_mul, hrQ]
  have hu : (r ^ Nat.card ka - r ^ (Nat.card ka ^ V.deg)) ^ (Nat.card ka ^ P.deg) =
      r ^ Nat.card ka - r ^ (Nat.card ka ^ V.deg) := by
    rw [hQp, sub_pow_expChar_pow, ← hQp, hfixpow, hfixpow]
  have hu0 := eq_zero_of_pow_fixed_of_valuation_lt_one w hQ2 hu hlt
  have heq : r ^ Nat.card ka = r ^ (Nat.card ka ^ V.deg) := sub_eq_zero.1 hu0
  have hs : r ^ (Nat.card ka ^ (V.deg - 1)) = r := by
    have h2 : (r ^ (Nat.card ka ^ (V.deg - 1)) - r) ^ Nat.card ka = 0 := by
      rw [hq, sub_pow_expChar_pow, ← hq, ← pow_mul, ← pow_succ, Nat.sub_add_cancel hm1, ← heq,
        sub_self]
    exact sub_eq_zero.1 (pow_eq_zero_iff (by omega) |>.1 h2)
  have hdvd := natDegree_dvd_of_root_pow_card_pow_eq hf hr hs
  rw [hfd] at hdvd
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨Finsupp.single V 1 - Finsupp.single P (k : ℤ), ?_⟩
  rw [divisor_deg_sub₆, divisor_deg_single₅, divisor_deg_single₅]
  have : (V.deg : ℤ) = 1 + (P.deg : ℤ) * k := by
    have := congrArg (fun x : ℕ => (x : ℤ)) hk
    push_cast at this
    omega
  rw [this]; ring

end FunctionFieldLFunctionRoots
end G
end PadicSections
