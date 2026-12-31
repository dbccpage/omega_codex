import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.InfinitesimalCharacter.RestrictionToBlock

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InfinitesimalCharacterLowerRank
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

variable {𝕜 : Type} [RCLike 𝕜] {l n : ℕ}

theorem character_mul_modulusPow (x : CharacterEntry) (t : 𝕜ˣ) : (RingHom.id ℂ) (ArchimedeanWhittaker.ch x t * mp t.val ((l : ℂ) / 2)) = ArchimedeanWhittaker.ch (x.1, x.2 + (l : ℂ) / 2) t := by
  simp only [RingHom.id_apply, ArchimedeanWhittaker.ch, mp, add_mul, Complex.exp_add]; ring

theorem cc_norm (t : 𝕜) : ‖cc t‖ = ‖t‖ := by
  have h1 : ‖t‖ = √(RCLike.re t * RCLike.re t + RCLike.im t * RCLike.im t) := by rw [← RCLike.normSq_apply, RCLike.sqrt_normSq_eq_norm]
  rw [h1, Complex.norm_eq_sqrt_sq_add_sq]
  simp [cc, sq]

theorem conj_character_mul_modulusPow (x : CharacterEntry) (t : 𝕜ˣ) : (starRingEnd ℂ) (ArchimedeanWhittaker.ch x t * mp t.val ((l : ℂ) / 2)) = ArchimedeanWhittaker.ch (-x.1, conj x.2 + (l : ℂ) / 2) t := by
  have hw : ‖cc t.val / (‖t.val‖ : ℂ)‖ = 1 := by
    rw [norm_div, cc_norm, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 t.ne_zero)]
  have h1 : conj (cc t.val / (‖t.val‖ : ℂ)) = (cc t.val / (‖t.val‖ : ℂ))⁻¹ := (Complex.inv_eq_conj hw).symm
  simp only [ArchimedeanWhittaker.ch, mp, map_mul, map_zpow₀, h1, ← Complex.exp_conj, Complex.conj_ofReal, add_mul, Complex.exp_add, _root_.zpow_neg, _root_.inv_zpow, map_div₀, Complex.conj_natCast]
  have : conj (2 : ℂ) = 2 := Complex.conj_ofNat 2
  rw [this]; ring

theorem rA_add_half_sub_half (x : CharacterEntry) : rA 𝕜 (x.1, x.2 + (l : ℂ) / 2) - (l : ℂ) / 2 = rA 𝕜 x := by
  unfold rA; ring

theorem holExponent_conj_shift (x : CharacterEntry) : rA 𝕜 (-x.1, conj x.2 + (l : ℂ) / 2) - (l : ℂ) / 2 = conj (rB 𝕜 x) := by
  have : conj (2 : ℂ) = 2 := Complex.conj_ofNat 2
  simp only [rA, rB, map_sub, map_mul, map_div₀, Complex.conj_natCast, map_intCast, map_one, this]
  push_cast; ring

theorem mm (q : Multiset ℂ) : (q.map conj).map conj = q := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id q]
  exact Multiset.map_congr rfl fun a _ => Complex.conj_conj a

theorem main : FunctionalCoefficientsSmooth → LowerBlockRestrictionSmooth → CapelliFirstRowExpansion → CapelliOperatorRowDeterminant → DetCharacterShiftsDiagonalOperators → St_low := by
  intro hrp2 hrsL hrow hcapR hchd 𝕜 _ l X _ _ R 𝒱 𝔑 z p p' x ℓ' hR hP hI
  obtain ⟨p₁, e1, h1⟩ := fin hrp2 hrsL hrow hcapR hchd Ep_ringHom_id hR hP (x.1, x.2 + (l : ℂ) / 2) (character_mul_modulusPow x) p (fun v hv => (hI v hv).1)
  obtain ⟨q₁, e2, h2⟩ := fin hrp2 hrsL hrow hcapR hchd isSmoothInvolution_conj hR hP (-x.1, conj x.2 + (l : ℂ) / 2) (conj_character_mul_modulusPow x) (p'.map conj) (fun v hv => (hI v hv).2)
  refine ⟨p₁, q₁.map conj, by rw [e1, rA_add_half_sub_half], ?_, fun v hv => ⟨h1 v hv, ?_⟩⟩
  · rw [← mm p', e2, holExponent_conj_shift, Multiset.map_cons, Complex.conj_conj]
  · show InfAt _ _ ((q₁.map conj).map conj)
    rw [mm]; exact h2 v hv

end GeneralLinearForms.Proofs₂.InfinitesimalCharacterLowerRank
