import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AbelTheorem.Constants
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem finite_part_positive_divisor_of (hM2 : M2) (hM3 : M3) (hX1 : X1) (hB1 : PoleCombinationSpan) (hSa : DiscSeriesAlgebra) : FinitePartPositiveDivisor := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U
  obtain ⟨m, hm⟩ := exists_eq_sum_smul_red hM3 hX1 hB1 U
  refine ⟨m, fun ι ι' _ _ jj yy e jj' yy' m' h f0 x0 hy hy' hh hx0 hSr0 hdf0 hdHF => ?_⟩
  set n := l ^ m with hn
  have hcast : (fun s => (((n * m' s : ℕ)) : ℤ)) = fun s => (n : ℤ) * (m' s : ℤ) := by funext s; push_cast; ring
  have hF0 : ∀ i, IsPrincipalDivisorOf (f0 i ^ n) (DiscPointDivisor₃ U jj' yy' (fun s => (((n * m' s : ℕ)) : ℤ)) i) := fun i => by
    rw [hcast, ← discPointDivisor_smul, Pi.smul_apply, natCast_zsmul]
    exact divisor_pow₂ (hdf0 i) n
  set D : ∀ i, U.L i := fun i => h i ^ n * f0 i ^ n - f0 i ^ n with hD
  have hpole : ∀ i (W' : HPlace B (U.L i)), 1 < W'.1.valuation (D i) →
      ∃ W : HPlace κ (M.Fb i), W'.1.comap (algebraMap (M.Fb i) (U.L i)) = W.1 ∧ M.red i M.t ∉ W.1 := by
    intro i W' h1
    rcases lt_max_iff.1 (lt_of_lt_of_le h1 (Valuation.map_sub _ _ _)) with h2 | h2
    · exact exists_place_red_not_mem_of_pole U jj yy e hdHF i W' h2
    · exact exists_place_red_not_mem_of_pole U jj' yy' (fun s => n * m' s) hF0 i W' h2
  have hbad : ∀ i (W' : HPlace B (U.L i)) (W : HPlace κ (M.Fb i)), ¬ M.Gd ⟨i, W⟩ →
      W'.1.comap (algebraMap (M.Fb i) (U.L i)) = W.1 → ∀ s, IsUnif W' s → W'.1.valuation (D i) ≤ W'.1.valuation s ^ m := by
    intro i W' W hGd hc s hs
    have hv0 : W'.1.valuation (f0 i ^ n) = 1 := by
      rw [(hF0 i).2 W' s hs, discPointDivisor_eq_zero_of_over_bad U jj' yy' _ hy' i W' W hGd hc, zpow_zero]
    have : CharP κ l := (U.xt.1 i).2.1
    have : CharP B l := charP_of_injective_algebraMap (algebraMap κ B).injective l
    have : CharP (U.L i) l := charP_of_injective_algebraMap (algebraMap B (U.L i)).injective l
    have hfr : h i ^ n - 1 = (h i - 1) ^ n := by rw [hn, sub_pow_char_pow, one_pow]
    have hD' : D i = (h i - 1) ^ n * f0 i ^ n := by rw [← hfr]; simp only [hD]; ring
    have hv1 : W'.1.valuation (h i - 1) < 1 := by
      have := hh i W' W hGd hc
      simpa [ArtinSchreierPicard.Val, PadicSections.V.IsValueAtPlace] using this
    have hv2 : W'.1.valuation (h i - 1) ≤ W'.1.valuation s := hs.2 _ hv1
    have hmn : m ≤ n := (Nat.lt_pow_self (Fact.out : l.Prime).one_lt).le
    rw [hD', Valuation.map_mul, hv0, mul_one, Valuation.map_pow]
    calc W'.1.valuation (h i - 1) ^ n ≤ W'.1.valuation s ^ n := pow_le_pow_left' hv2 n
      _ ≤ W'.1.valuation s ^ m := pow_le_pow_right_of_le_one' hs.1.le hmn
  obtain ⟨ι2, _, cs, as, hasI, hDe⟩ := hm D hpole hbad
  choose xs hxsA hxsSr using fun e => exists_isDiscSeriesOf_red hM2 U (hasI e)
  obtain ⟨hS1, hSm, -⟩ := hSa l f r k ρ R Ω κ F B P b a ε E Y M τ S X U
  have hSp : ∀ (x : U.K) (g : ∀ i, U.L i) (p : ℕ), IsDiscSeriesOf U x g → IsDiscSeriesOf U (x ^ p) (g ^ p) := by
    intro x g p hs
    induction p with
    | zero => simpa only [pow_zero] using hS1
    | succ p ih => rw [pow_succ, pow_succ]; exact hSm _ _ _ _ ih hs
  refine ⟨x0 ^ n + ∑ e, U.C.c (cs e) * xs e, U.C.A.add_mem (U.C.A.pow_mem hx0 n)
    (U.C.A.sum_mem fun e _ => U.C.A.mul_mem (constant_mem_A U (cs e)) (hxsA e)), ?_⟩
  have h3 := isDiscSeriesOf_add U (hSp _ _ n hSr0)
    (isDiscSeriesOf_sum U Finset.univ cs xs (fun e i => algebraMap (M.Fb i) (U.L i) (M.red i (as e))) (fun e _ => hxsSr e))
  convert h3 using 1
  funext i
  simp only [Pi.add_apply, Pi.pow_apply, Finset.sum_apply, Pi.smul_apply]
  rw [← hDe i]
  simp only [hD]
  ring
end PadicSections.G.LocalCurveModels
