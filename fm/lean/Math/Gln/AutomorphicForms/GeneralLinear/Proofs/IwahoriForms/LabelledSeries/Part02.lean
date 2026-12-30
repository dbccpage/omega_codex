import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.ScalarTranslation
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriLabelledSeriesSecond
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.GammaMultiplicativity

theorem main : FiniteRepresentativesModUnits → LocalCharactersFiniteUnitary := by
  intro hx0r k _ _ v ϖ t hL
  obtain ⟨R, hR⟩ := hx0r k v ϖ t hL
  choose rep hrep jj yy hy hxe using hR
  have hval : ∀ (ξ : CharactersOfLevelTrivialAt v ϖ t) x, ξ.1 x = ξ.1 (rep x) := by
    intro ξ x
    conv_lhs => rw [hxe x]
    rw [map_mul, map_mul, map_zpow, ξ.2.1, one_zpow, one_mul, ξ.2.2 _ (hy x), mul_one]
  set N : ℕ := (R.card).factorial with hN
  have hN0 : 0 < N := Nat.factorial_pos _
  have hpow : ∀ (ξ : CharactersOfLevelTrivialAt v ϖ t) x, (ξ.1 x) ^ N = 1 := by
    intro ξ x
    have hcard : Fintype.card {r // r ∈ R} < Fintype.card (Fin (R.card + 1)) := by simp
    obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (R.card + 1) => (⟨rep (x ^ i.val), hrep _⟩ : {r // r ∈ R})) hcard
    have he' : rep (x ^ a.val) = rep (x ^ b.val) := congrArg Subtype.val he
    have h1 : (ξ.1 x) ^ a.val = (ξ.1 x) ^ b.val := by
      rw [← map_pow, ← map_pow, hval ξ (x ^ a.val), hval ξ (x ^ b.val), he']
    have key : ∀ a b : ℕ, a < b → b ≤ R.card → (ξ.1 x) ^ a = (ξ.1 x) ^ b → (ξ.1 x) ^ N = 1 := by
      intro a b hlt hb h
      have h2 : (ξ.1 x) ^ (b - a) = 1 := by
        have : (ξ.1 x) ^ a * (ξ.1 x) ^ (b - a) = (ξ.1 x) ^ a * 1 := by rw [← pow_add, mul_one, Nat.add_sub_cancel' hlt.le, h]
        exact mul_left_cancel this
      obtain ⟨d, hd⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt hlt) ((Nat.sub_le b a).trans hb)
      rw [hN, hd, pow_mul, h2, one_pow]
    rcases lt_or_gt_of_ne (fun h => hab (Fin.ext h) : a.val ≠ b.val) with hlt | hgt
    · exact key a.val b.val hlt (Nat.lt_succ_iff.mp b.isLt) h1
    · exact key b.val a.val hgt (Nat.lt_succ_iff.mp a.isLt) h1.symm
  haveI : NeZero N := ⟨hN0.ne'⟩
  refine ⟨?_, fun ξ x => ?_⟩
  · refine Finite.of_injective (fun (ξ : CharactersOfLevelTrivialAt v ϖ t) (r : {r // r ∈ R}) => (⟨ξ.1 r.1, (_root_.mem_rootsOfUnity _ _).mpr (hpow ξ r.1)⟩ : rootsOfUnity N ℂ)) fun ξ ξ' h => ?_
    apply Subtype.ext
    ext x
    have h1 := congrArg Subtype.val (congrFun h ⟨rep x, hrep x⟩)
    simp only at h1
    rw [hval ξ x, hval ξ' x, h1]
  · have h1 := congrArg (fun w : ℂˣ => ‖(w : ℂ)‖) (hpow ξ x)
    simp only [Units.val_pow_eq_pow_val, norm_pow, Units.val_one, norm_one] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN0.ne').mp h1

end GeneralLinearForms.Proofs₂.IwahoriLabelledSeriesSecond
