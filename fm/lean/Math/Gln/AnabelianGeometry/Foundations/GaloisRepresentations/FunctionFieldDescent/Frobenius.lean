import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MobiusCoordinate.Frobenius
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FiniteFibres.PowerIntegrality
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.FixedFieldReduction

noncomputable section

namespace PadicSections
namespace G

theorem exists_card_residueField_eq_prime_pow {Ω : Type} [Field Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (u : ValuationSubring Ω) (hQ : Nat.card (IsLocalRing.ResidueField u) ≠ 0) :
    ∃ m : ℕ, 1 ≤ m ∧ Nat.card (IsLocalRing.ResidueField u) = p ^ m := by
  have hfin : Finite (IsLocalRing.ResidueField u) := (Nat.card_ne_zero.mp hQ).2
  letI := Fintype.ofFinite (IsLocalRing.ResidueField u)
  have hp : ((p : ℕ) : IsLocalRing.ResidueField u) = 0 := by
    have h0 : ((p : ℕ) : u) = 0 := by
      apply Subtype.ext
      simp
    rw [← map_natCast (IsLocalRing.residue u), h0, map_zero]
  have : CharP (IsLocalRing.ResidueField u) p := (CharP.charP_iff_prime_eq_zero (Fact.out)).mpr hp
  obtain ⟨n, -, hn⟩ := FiniteField.card (IsLocalRing.ResidueField u) p
  exact ⟨n, n.pos, by rw [Nat.card_eq_fintype_card, hn]⟩

theorem exists_frobAt_rep_pow_eq_pow (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Finite F] [CharP F p]
    (M : IntermediateField (RatFunc F) (HE.Cl (RatFunc F))) (g : HE.GK (RatFunc F))
    (s : ValuationSubring (HE.Cl (RatFunc F))) (hs : s ≠ ⊤) (hg : IsFrobeniusOverIntermediate M g s)
    {E : Type} [Field E] (V : HE.GK (RatFunc F) →* Matrix.GeneralLinearGroup (Fin 2) E)
    (hV1 : ∀ i, HE.InertAt i s → V i = 1) :
    ∃ Fr : HE.GK (RatFunc F), HE.FrobAt Fr s ∧ ∃ j k : ℕ, 1 ≤ j ∧ 1 ≤ k ∧ V g ^ k = V Fr ^ j := by
  have : CharP (RatFunc F) p := charP_of_injective_algebraMap (algebraMap F (RatFunc F)).injective p
  have : CharP (HE.Cl (RatFunc F)) p :=
    charP_of_injective_algebraMap (algebraMap (RatFunc F) (HE.Cl (RatFunc F))).injective p
  have : CharP M p := charP_of_injective_algebraMap (algebraMap (RatFunc F) M).injective p
  have hQ : Nat.card (IsLocalRing.ResidueField (s.comap M.val.toRingHom)) ≠ 0 := by
    intro h0
    have h1 := hg.2 0 s.zero_mem
    rw [h0, pow_zero, map_zero, zero_sub, Valuation.map_neg, map_one] at h1
    exact lt_irrefl _ h1
  obtain ⟨m, hm, hcard⟩ := exists_card_residueField_eq_prime_pow p (s.comap M.val.toRingHom) hQ
  have hpos : HasPositiveFrobeniusDegreeOver p g s := ⟨hg.1, 1, m, le_rfl, hm, fun x hx => by
    rw [pow_one, ← hcard]; exact hg.2 x hx⟩
  obtain ⟨Fr, hFr, j, k, hj, hk, i, hi, hpw⟩ :=
    positiveDegreePowerIsFrobeniusPower_holds p F (RatFunc F) (Module.Finite.self (RatFunc F)) s hs g hpos
  refine ⟨Fr, hFr, j, k, hj, hk, ?_⟩
  rw [← map_pow, hpw, map_mul, map_pow, hV1 i hi, mul_one]

theorem isAlgebraicIntegralAt_tau_iff_frobenius (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Finite F] [CharP F p]
    (M : IntermediateField (RatFunc F) (HE.Cl (RatFunc F))) (g : HE.GK (RatFunc F))
    (s : ValuationSubring (HE.Cl (RatFunc F))) (hs : s ≠ ⊤) (hg : IsFrobeniusOverIntermediate M g s)
    {E : Type} [Field E] (ι : AlgebraicClosure ℚ →+* AlgebraicClosure E)
    (PP : ValuationSubring (AlgebraicClosure ℚ))
    (V : HE.GK (RatFunc F) →* Matrix.GeneralLinearGroup (Fin 2) E)
    (hV1 : ∀ i, HE.InertAt i s → V i = 1) :
    ∃ Fr : HE.GK (RatFunc F), HE.FrobAt Fr s ∧
      (HE.IsAlgebraicIntegralAt ι PP (HE.tau V g) ↔ HE.IsAlgebraicIntegralAt ι PP (HE.tau V Fr)) := by
  obtain ⟨Fr, hFr, j, k, hj, hk, heq⟩ := exists_frobAt_rep_pow_eq_pow p F M g s hs hg V hV1
  exact ⟨Fr, hFr, traceSqDivDetIntegralIffOfPowEq_holds E ι PP (V g) (V Fr) k j hk hj heq⟩

end G
end PadicSections
