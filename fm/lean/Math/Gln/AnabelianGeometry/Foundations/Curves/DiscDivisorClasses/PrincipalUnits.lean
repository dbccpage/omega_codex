import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisorClasses.DivisionOnDisc
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisorClasses.ClassOfProduct
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisorClasses.ParameterPowers
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels.Q.DeL
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
theorem coeff_of_single_neg_one {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K) (j : Fin (r + 1)) (s : S) :
    L.co (L.of (Pi.single j (Pi.single (-1) s))) = Pi.single j (Pi.single (-1) s) := by
  apply boundedLaurent_coeff_of
  · refine ⟨‖s‖ + ‖(0 : S)‖, fun j' i => ?_⟩
    by_cases hj : j' = j
    · subst hj; by_cases hi : i = -1
      · subst hi; simp
      · simp [hi]
    · simp [hj]
  · intro j'
    by_cases hj : j' = j
    · subst hj
      simp only [Pi.single_eq_same]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_lt_atBot (-1 : ℤ)] with n hn
      rw [Pi.single_eq_of_ne hn.ne]
    · simp only [Pi.single_eq_of_ne hj]
      exact tendsto_const_nhds
theorem boundedLaurent_coeff_pointFactor {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K) (j j' : Fin (r + 1)) (s : S) (n : ℤ) :
    L.co (L.pt j s) j' n = (if n = 0 then 1 else 0) - (if j' = j ∧ n = -1 then s else 0) := by
  unfold Lr.pt
  rw [map_sub, Pi.sub_apply, Pi.sub_apply, boundedLaurent_coeff_one, coeff_of_single_neg_one]
  congr 1
  by_cases hj : j' = j
  · subst hj; by_cases hn : n = -1
    · subst hn; simp
    · simp [hn]
  · simp [hj]
theorem principalUnit_pointFactor {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D S K) (j : Fin (r + 1)) (s : S) (hs : ‖s‖ < 1) :
    U1 (C.pt j s) := by
  unfold U1
  have : ‖C.pt j s - 1‖ ≤ ‖s‖ := by
    rw [C.nr _ _ (norm_nonneg s)]
    intro j' i
    rw [map_sub, Pi.sub_apply, Pi.sub_apply, boundedLaurent_coeff_pointFactor, boundedLaurent_coeff_one]
    by_cases h : j' = j ∧ i = -1
    · rw [if_pos h]; simp
    · rw [if_neg h]; simp
  exact this.trans_lt hs
section Dt
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {r : ℕ} {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {C : PolarGapLaurentChart D ℂ_[l] K} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}
theorem coeff_expansion_linear_factor (X : ModelInDiscsAtInfinity M τ C) (j : Fin (r + 1)) (z : Ω) :
    C.co (X.ex (X.ta j - algebraMap Ω F z)) j = C.co (DiscParameterPower C.toLr j 1 * C.pt j (b.j z)) j := by
  funext n
  have h1 := (X.pl.2.2.2.2 j).2.2.2
  rw [coeff_discParameterPower_mul, boundedLaurent_coeff_pointFactor, map_sub, map_sub]
  simp only [Pi.sub_apply]
  rw [h1, X.xp.1 z, C.cs]
  by_cases hn1 : n = 1
  · subst hn1; simp
  · by_cases hn0 : n = 0
    · subst hn0; simp
    · rw [Pi.single_apply, if_neg hn1, if_neg hn0, if_neg (show n - 1 ≠ 0 by omega), if_neg (by omega)]
end Dt
theorem coeff_parameter_mul_pointFactor_of_ne {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K) {j j' : Fin (r + 1)} (hj : j' ≠ j) (s : S) :
    L.co (DiscParameterPower L j 1 * L.pt j s) j' = L.co 1 j' := by
  rw [coeff_discParameterPower_mul_of_ne L hj]
  funext n
  rw [boundedLaurent_coeff_pointFactor, boundedLaurent_coeff_one]
  simp [hj]
def DiscParameterPowerUnit {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K) (j : Fin (r + 1)) (M : ℤ) : Kˣ :=
  ⟨DiscParameterPower L j M, DiscParameterPower L j (-M), by rw [discParameterPower_add, add_neg_cancel, discParameterPower_zero], by rw [discParameterPower_add, neg_add_cancel, discParameterPower_zero]⟩
theorem discParameterPowerUnit_one_zpow {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K) (j : Fin (r + 1)) (n : ℤ) :
    DiscParameterPowerUnit L j 1 ^ n = DiscParameterPowerUnit L j n := by
  induction n using Int.induction_on with
  | zero => ext; simp [DiscParameterPowerUnit, discParameterPower_zero]
  | succ n ih => rw [zpow_add_one, ih]; ext; simp [DiscParameterPowerUnit, discParameterPower_add]
  | pred n ih => rw [zpow_sub_one, ih]; ext; simp [DiscParameterPowerUnit, discParameterPower_add, sub_eq_add_neg]
theorem exists_unit_principalUnit_inv {K : Type} [NormedCommRing K] (hN1 : N1) (C : Ce K) (u : K) (h : U1 u) :
    ∃ v : Kˣ, (v : K) = u ∧ U1 ((v⁻¹ : Kˣ) : K) := by
  obtain ⟨w, hw, hw1, -, -⟩ := (hN1 K C).1 u h
  refine ⟨⟨u, w, hw1, by rw [mul_comm]; exact hw1⟩, rfl, ?_⟩
  unfold U1 at *
  exact hw.trans_lt h
end PadicSections.G.LocalCurveModels.Q
