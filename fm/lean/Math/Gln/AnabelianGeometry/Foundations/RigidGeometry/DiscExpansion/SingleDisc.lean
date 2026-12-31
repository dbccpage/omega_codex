import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.NoNegativeCoefficients
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.ReductionValue
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.CoefficientField
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
theorem discExpansionExists_isAwayFromConstantTerms (h0 : L0) (hloc : RegularDiscExpansion) : DiscExpansionExists := by
  intro l _ Ω κ F _ _ _ _ b M k τ wj tj hRa hGd hpo hit hun hfx
  have hH : IsDiscParameter M k τ wj tj := ⟨hRa, hGd, hpo, hit, hun, hfx⟩
  obtain ⟨c, hc⟩ := hloc l Ω κ F b M k τ wj tj hH
  have hU : IsCompleteUltrametricRing ℂ_[l] := ⟨inferInstance, inferInstance, norm_one.le⟩
  obtain ⟨K, _, ⟨L⟩⟩ := h0 0 ℂ_[l] hU
  obtain ⟨ex, hex1, hex2⟩ := PowerSeriesOnDisc.ex_ex L hc
  have hex : PowerSeriesOnDisc.IsExpansionMap L b M wj tj c ex := ⟨hex1, hex2⟩
  refine ⟨fun a n => L.co (ex a) 0 n,
    { ad := fun x y => ?_, one := ?_, mu := fun x y n => ?_, bd := fun x => ?_, ta := ?_, cs := fun z => ?_,
      fd := fun a => PowerSeriesOnDisc.fd L hc hex a, ga := fun a σ hσ n => PowerSeriesOnDisc.ga L hH hc hex a σ hσ n,
      se := fun a ha => ⟨c a, fun n => PowerSeriesOnDisc.se L hc hex a ha n, hc.it a ha⟩,
      nm := fun a => ⟨PowerSeriesOnDisc.nm1 L hH hc hex a, PowerSeriesOnDisc.nm2 L hc hex a, fun ha c0 => PowerSeriesOnDisc.nm3 L hH hc hex a ha c0⟩ }⟩
  · funext n
    simp only [map_add, Pi.add_apply]
  · funext n
    rw [map_one, PowerSeriesOnDisc.co_one L]
    simp [Pi.single_apply]
  · rw [map_mul]
    exact L.mu _ _ 0 n
  · obtain ⟨⟨B, hB⟩, ht⟩ := (L.rg (L.co (ex x))).1 ⟨ex x, rfl⟩
    exact ⟨⟨B, fun i => hB 0 i⟩, ht 0⟩
  · funext n
    rw [hex1 _ hc.lw.1, PowerSeriesOnDisc.co_ph_eq_ps_cf L hc hc.lw.1]
    simp only [LaurentSeriesCauchyProduct.ps, PowerSeriesOnDisc.cf, hc.ct, Pi.single_apply]
    rcases lt_trichotomy n 1 with h | rfl | h
    · by_cases h0 : 0 ≤ n
      · have h2 : n.toNat ≠ 1 := by omega
        simp [h0, h2, h.ne]
      · simp [h0, h.ne]
    · simp
    · have h0 : 0 ≤ n := by omega
      have h2 : n.toNat ≠ 1 := by omega
      simp [h0, h2, h.ne']
  · funext n
    rw [hex1 _ (hc.lw.2.1 z), PowerSeriesOnDisc.disc_expansion_algebraMap L hc, L.cs]
end PadicSections.G.LocalCurveModels
