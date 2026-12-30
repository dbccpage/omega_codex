import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.WeakTransfers

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main GeneralLinearForms.Main.Top GeneralLinearForms.FieldsBelow GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.WeakTransferTowers
open scoped ComplexConjugate

theorem s_gal : St_gal := by
  intro mn dg wa uq mt K _ _ _ R rg flQ pQ i b f g hf hg
  have fl : AllRanksTemperedAE K := (unit_moduli_pass_along_extensions ℚ K).1 i flQ
  have st : StF ℚ K := (weak_lift_induction_consequences_hold ℚ K i b).2
  have tri : Tri ℚ K := ⟨pQ, st, K, inferInstance, inferInstance, inferInstance, inferInstance, st, ⟨AlgHom.id ℚ K⟩,
    fun σ => @tow_iso K K _ _ _ _ σ.toRingHom.toAlgebra σ.bijective⟩
  obtain ⟨S, c, hc, cc⟩ := (wa K).eig fl f hf
  obtain ⟨T, d, hd, cd⟩ := (wa K).eig fl g hg
  classical
  obtain ⟨N, U, _, hU, -, -, hN, -⟩ := Proofs₂.TemperedEverywhere_ends.sets s_WhittakerExponentBound_St_cS K K (S ∪ T) ∅
  have hc' : Par f U c := fun v hv => hc v fun e => hv (hU (Finset.mem_union_left _ e))
  have hd' : Par g U d := fun v hv => hd v fun e => hv (hU (Finset.mem_union_right _ e))
  have hr := s_ProductsFromTransfers_St_a0r K U
  obtain ⟨B, hB, hBe⟩ := s_ProductsFromTransfers_St_7b ℚ K N U c d tri hN (hr.2.2.1 c ⟨f, hc'⟩) (hr.2.2.1 d ⟨g, hd'⟩)
  obtain ⟨Y, hY⟩ := (s_ProductsFromTransfers_St_a0 K U _).1 (hr.2.2.2.2 B hB)
  have hR : R (tn c d) := rg.tn _ _ (mt K R rg flQ fl i S c cc) (mt K R rg flQ fl i T d cd)
  have off := U.eventually_cofinite_notMem
  obtain ⟨n, hn⟩ := rg.tm _ hR
  have w : IsWeaklyAutomorphic (IsobaricUniqueness.ev B) := (wa K).ofI fl Y _ (off.mono hY)
    (((dg K).inf.and_eventually (off.and hn)).mono fun v ⟨p, o, h⟩ => hBe v o p ▸ h.2)
  obtain ⟨C, hC⟩ := (mn K).tm _ ((wa K).tm _ w)
  obtain ⟨D, hD⟩ := (mn K).tm _ ⟨n, hn⟩
  have cl : Close (tr (IsobaricUniqueness.ev B)) (tr (tn c d)) := by
    refine (dg K).small _ ⟨(C + D) * (C + D), fun v => ?_⟩ (off.mono fun v o p => ?_)
    · have h : ‖(tr (IsobaricUniqueness.ev B) - tr (tn c d)) v‖ ≤ C + D := (norm_sub_le _ _).trans (add_le_add (hC v) (hD v))
      rw [norm_mul, RCLike.norm_conj]
      exact mul_self_le_mul_self (norm_nonneg _) h
    · simp only [Pi.sub_apply, tr, hBe v o p, sub_self, zero_mul]
  have e := (uq K).2.2 _ _ ((uq K).1 flQ i _ w) ((uq K).2.1 R rg _ hR).1 cl
  refine ⟨Y, (off.and e).mono fun v ⟨o, h⟩ => ⟨c v, d v, hc' v o, hd' v o, ?_⟩⟩
  have := hY v o
  rwa [h] at this

end GeneralLinearForms.LanglandsGroupStatements
