import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.BadPlaces
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
theorem kernelReducedFunction_of (hM : M2) : KernelReducedFunction := by
  intro l _ Ω κ F _ _ _ _ b M k τ σ f c D hD hphi hR hσ hFr
  have hG := (kernelGoodDiscDegree_of hM l Ω κ F b M).1 hD
  refine ⟨push_mem_divisorsOverGoodDiscs M hR hσ D hG, fun i => ?_⟩
  have : CharP κ l := residueDatum_charP b
  have : IsAlgClosed κ := b.ok.1.2.1
  have : CharP (M.Fb i) l := charP_of_injective_algebraMap (algebraMap κ (M.Fb i)).injective l
  obtain ⟨g, hg0, hgD⟩ := hphi i
  set s := GaloisPartAutomorphism M hR hσ i with hs
  have hsg0 : s.σ g ≠ 0 := (map_ne_zero s.σ).2 hg0
  have hq0 : l ^ f ≠ 0 := pow_ne_zero _ (Fact.out : l.Prime).ne_zero
  refine ⟨(s.σ g / g ^ (l ^ f)) ^ (l ^ c), pow_ne_zero _ (div_ne_zero hsg0 (pow_ne_zero _ hg0)), ?_, ?_⟩
  · have e : DivisorReductionHom M (l ^ c • (HDiv.push (τ σ) D - l ^ f • D)) i =
        l ^ c • (HDiv.push s (DivisorReductionHom M D i) + -(l ^ f • DivisorReductionHom M D i)) := by
      simp only [map_nsmul, map_sub, Pi.smul_apply, Pi.sub_apply]
      rw [divisorReductionHom_push M hM hR hσ D hG i, sub_eq_add_neg]
    rw [e, div_eq_mul_inv]
    exact isDivOf_pow_nsmul₂ (isDivOf_mul_add₂ (isDivOf_apply_push s hgD) (isDivOf_inv_neg (isDivOf_pow_nsmul₂ hgD _))) _
  · intro W hW π hπ
    have hbad := divisorReductionHom_eq_zero_at_bad_place M D i W hW
    have hv1 : W.1.valuation g = 1 := by rw [hgD W π hπ, hbad, zpow_zero]
    have hgW : g ∈ W.1 := (W.1.valuation_le_one_iff g).1 hv1.le
    have hdeg : W.deg = 1 := (PadicSections.V.CBaseT_base κ (M.Fb i) (M.rd i).1).2.2.2.2.2.1 W
    obtain ⟨c0, hc0⟩ := PadicSections.G.LocalCurveModels.Q.DeL.exists_value_of_deg_one W hdeg hgW
    have hsW : ∀ x : M.Fb i, s.σ x ∈ W.1 ↔ x ∈ W.1 := by
      intro x
      obtain ⟨⟨a, ha⟩, rfl⟩ := (M.rd i).2.2.1 x
      have e1 : M.red i a = M.R i ⟨a, ha⟩ := dif_pos ha
      have h3 : M.red i ((τ σ).σ a) ∈ W.1 ↔ M.red i a ∈ W.1 := (hR.2 σ hσ).2.2.1 ⟨i, W⟩ hW a
      rw [red_galois_eq_galoisPartFieldEquiv M hR hσ i a, e1] at h3
      exact h3
    have hslt : ∀ x : M.Fb i, W.1.valuation (s.σ x) < 1 ↔ W.1.valuation x < 1 := by
      intro x
      by_cases hx : x = 0
      · simp [hx]
      · rw [valuation_lt_one_iff_mem_and_inv_notMem _ _ hx, valuation_lt_one_iff_mem_and_inv_notMem _ _ ((map_ne_zero s.σ).2 hx), ← map_inv₀, hsW, hsW]
    obtain ⟨e0, he0⟩ := b.ok.2.1 c0
    obtain ⟨e', h1, h2, h3⟩ := exists_galois_algebraMap_eq_const M hR hσ e0.1
    have hkr := galoisPartFieldEquiv_algebraMap M hR hσ i e0 ⟨e', h3.1 e0.2⟩ h1
    have hfr := residue_eq_pow_of_frobenius b hFr e0 ⟨e', h3.1 e0.2⟩ h2
    have hsc : s.σ (algebraMap κ _ c0) = algebraMap κ _ (c0 ^ (l ^ f)) := by
      rw [← he0]; exact hkr.trans (by rw [hfr])
    have hA : W.1.valuation (s.σ g - algebraMap κ _ (c0 ^ (l ^ f))) < 1 := by
      rw [← hsc, ← map_sub, hslt]; exact hc0
    have hB : W.1.valuation (g ^ (l ^ f) - algebraMap κ _ (c0 ^ (l ^ f))) < 1 := by
      rw [map_pow (algebraMap κ (M.Fb i)), ← sub_pow_char_pow, map_pow]
      exact pow_lt_one' hc0 hq0
    have hgq : W.1.valuation (g ^ (l ^ f)) = 1 := by rw [map_pow, hv1, one_pow]
    have hx1 : W.1.valuation (s.σ g / g ^ (l ^ f) - 1) < 1 := by
      have e : s.σ g / g ^ (l ^ f) - 1 = (s.σ g - g ^ (l ^ f)) / g ^ (l ^ f) := by
        rw [sub_div, div_self (pow_ne_zero _ hg0)]
      rw [e, map_div₀, hgq, div_one]
      have e2 : s.σ g - g ^ (l ^ f) = (s.σ g - algebraMap κ _ (c0 ^ (l ^ f))) -
          (g ^ (l ^ f) - algebraMap κ _ (c0 ^ (l ^ f))) := by ring
      rw [e2]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hA hB)
    exact valuation_pow_char_pow_sub_one_le W.1 _ π (hπ.2 _ hx1) c
end PadicSections.G.LocalCurveModels
