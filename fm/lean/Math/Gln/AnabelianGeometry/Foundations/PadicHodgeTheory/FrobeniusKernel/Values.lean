import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusKernel.Statement
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem val_aut_div_pow_one_of_push_fixed {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] (hL : IsFunField K L) (q : ℕ)
    (s : ConstantPreservingAut₃ K L) (hs : ∀ c, s.σ (algebraMap K L c) = algebraMap K L (c ^ q)) (W' : HPlace K L)
    (hfix : HPlace.push s W' = W') {g : L} (hg : W'.1.valuation g = 1) : Val W' (s.σ g / g ^ q) 1 := by
  have hgW : g ∈ W'.1 := (W'.1.valuation_le_one_iff _).1 hg.le
  obtain ⟨c, hc⟩ := PadicSections.V.CPDeg1_value hL W' hgW
  have hcW : algebraMap K L c ∈ W'.1 := W'.2.1 c
  have hsc : W'.1.valuation (s.σ g - algebraMap K L (c ^ q)) < 1 := by
    have h1 : (HPlace.push s W').1.valuation (s.σ (g - algebraMap K L c)) < (HPlace.push s W').1.valuation 1 := by
      rw [HPlace.push_lt_iff]; simpa using hc
    rw [hfix, map_one, map_sub, hs] at h1
    exact h1
  have hgq : W'.1.valuation (g ^ q - algebraMap K L (c ^ q)) < 1 := by
    rw [map_pow, ← (Commute.all g (algebraMap K L c)).geom_sum₂_mul, map_mul]
    have hm : (∑ i ∈ Finset.range q, g ^ i * algebraMap K L c ^ (q - 1 - i)) ∈ W'.1 :=
      W'.1.sum_mem fun i _ => W'.1.mul_mem _ _ (W'.1.pow_mem hgW _) (W'.1.pow_mem hcW _)
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((W'.1.valuation_le_one_iff _).2 hm)) hc
  have hg0 : g ≠ 0 := by intro h; rw [h, map_zero] at hg; exact zero_ne_one hg
  have hgq0 : W'.1.valuation (g ^ q) = 1 := by rw [map_pow, hg, one_pow]
  show W'.1.valuation (s.σ g / g ^ q - algebraMap K L 1) < 1
  have e : s.σ g / g ^ q - algebraMap K L 1 =
      ((s.σ g - algebraMap K L (c ^ q)) - (g ^ q - algebraMap K L (c ^ q))) / g ^ q := by
    rw [map_one]; field_simp; ring
  rw [e, map_div₀, hgq0, div_one]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hsc hgq)

theorem frobenius_quotient_value_one_of (hX1 : X1) : FrobeniusQuotientValueOne := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U σ hσ hσq s hs i W' W hW hW' g D hg hD
  obtain ⟨-, -, -, -, hBac, -, hLf, -, -⟩ := U.xt.1 i
  have : IsAlgClosed B := hBac
  obtain ⟨t, ht⟩ := (PadicSections.V.CBaseT_base B (U.L i) hLf).2.1 W'
  have hgv : W'.1.valuation g = 1 := by rw [hg.2 W' t ht, hD, zpow_zero]
  have hfix : HPlace.push (s i) W' = W' := by
    obtain ⟨φ1, -, hW1⟩ := (hX1 l κ (M.Fb i) B (U.L i) (U.xt.1 i)).1
    obtain ⟨W'', -, huniq⟩ := (hW1 W).1
    refine (huniq _ ?_).trans (huniq _ hW').symm
    ext y
    obtain ⟨⟨x, hx⟩, rfl⟩ := (M.rd i).2.2.1 y
    have hred : M.red i x = M.R i ⟨x, hx⟩ := by simp [GaussModel.red, hx]
    rw [← hred]
    have hcx : (s i).σ (algebraMap _ (U.L i) (M.red i ((τ σ).σ.symm x))) = algebraMap _ _ (M.red i x) := by
      rw [(hs i).2]; simp
    have hRa := (X.pl.1.2 σ hσ).2.2.1 ⟨i, W⟩ hW ((τ σ).σ.symm x)
    simp only [RingEquiv.apply_symm_apply] at hRa
    rw [ValuationSubring.mem_comap]
    show (s i).σ.symm (algebraMap _ _ (M.red i x)) ∈ W'.1 ↔ M.red i x ∈ W.1
    rw [← hcx, RingEquiv.symm_apply_apply, hRa, ← hW', ValuationSubring.mem_comap]
  exact val_aut_div_pow_one_of_push_fixed hLf _ (s i) (hs i).1.1 W' hfix hgv
end PadicSections.G.LocalCurveModels
