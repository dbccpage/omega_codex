import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.CoefficientDerivations.LargeDiscRepresentations

namespace AbsoluteGrothendieck.TransportRankOne.Der
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.KummerTowerAverages AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem transportDerivationReduction_holds : TransportDerivationReduction p := by
  intro hFun hInd _ hFld hHy _ g h G β L x0 F hL D hD hlin hβFF
  refine ⟨fun f c _ hβ => coefficientwiseDerivation_restriction G β hL hD hβFF f c hβ, fun x f hE hf hfL k => ?_⟩
  have hlin' : ∀ a, β a = ∑ i, G.io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1) := hlin
  have hloc := exists_representation_constantCoeff_derivation hFun hInd hFld hHy G hL hD hlin' hβFF x hf hfL k
  obtain ⟨hA, hB, -⟩ := hFun G.CC G.io h β G.io_norm hlin'
  have hH : Hol β (es x * CoefficientwiseDerivation₂ (D k) (es (-x) * f)) := by
    intro r hr
    obtain ⟨r', h1, h2, L1, D1, Ξ, u, u', -, -, -, -, hR, -⟩ := hloc r
    have hr' : IsHolomorphicOverRadius β r' (es x * CoefficientwiseDerivation₂ (D k) (es (-x) * f)) := ⟨Ξ, u', hR⟩
    exact (hA r' h2 _ _ hr' hr').2.2.2 r hr h1
  refine ⟨hH, fun ψ n hψ hn => ?_⟩
  have hpn : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have hC : ∀ a, ψ a ∈ G.C' := fun a => root_C' G hpn (hn a)
  have hact := isometricAut_val_eq_mul_val hFun G (FF_le_of_genOver₂ G hL) hlin' hβFF hf hfL hψ hC
  have hmem : val β ψ f ^ p ^ n ∈ L := by
    obtain ⟨-, -, -, hcl⟩ := logDerivationsBoundedCommuting_thm p G.CC (G.ext hL) D hD
    refine AbsoluteGrothendieck.GaussFieldAbelConverse.DegreeAndDifferent.mem_of_fixed_by_isometric_aut (p := p) L hcl G.norm_p (dense_K (G.ext hL) L (FF_le_of_genOver₂ G hL)) _
      fun σ h1 h2 => ?_
    obtain ⟨a, ha⟩ := hE ⟨σ, h1, h2⟩
    have e : σ (val β ψ f) = ψ a * val β ψ f := hact ⟨σ, h1, h2⟩ a ha
    rw [map_pow, e, mul_pow, hn a, one_mul]
  obtain ⟨-, hV, -⟩ := hB ψ hψ
  obtain ⟨r1, h1⟩ := hV f hf
  obtain ⟨r2, h2⟩ := hV _ hH
  obtain ⟨r, hr0, -, L1, D1, Ξ, u, u', hLL1, hD1, hag, hR, hR', hc⟩ := hloc (max r1 r2)
  have v1 := h1 r ((le_max_left _ _).trans hr0) Ξ u hR
  have v2 := h2 r ((le_max_right _ _).trans hr0) Ξ u' hR'
  have hv1 : val β ψ f ∈ L1 := by
    rw [v1]
    exact sum_mem fun a ha => mul_mem (hD1.1 (hC a)) (hc a ha).1
  have hv : val β ψ (es x * CoefficientwiseDerivation₂ (D k) (es (-x) * f)) = D1 (val β ψ f) := by
    rw [v2, v1, subfieldDerivation_sum hD1 _ _ fun a ha => mul_mem (hD1.1 (hC a)) (hc a ha).1]
    exact Finset.sum_congr rfl fun a ha => by rw [(hc a ha).2, isSubfieldDerivation_const_mul hD1 (hC a) (hc a ha).1]
  refine ⟨hact, hmem, fun h0 => by rw [hv, h0, isSubfieldDerivation_map_zero hD1], ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, p ^ n = m + 1 := ⟨p ^ n - 1, by omega⟩
  have hc' : (p : G.CC) ^ n = (m : G.CC) + 1 := by exact_mod_cast congrArg (Nat.cast : ℕ → G.CC) hm
  rw [hv, ← hag _ hmem, hc', hm, isSubfieldDerivation_pow_succ hD1 hv1]
  ring

end
end AbsoluteGrothendieck.TransportRankOne.Der
