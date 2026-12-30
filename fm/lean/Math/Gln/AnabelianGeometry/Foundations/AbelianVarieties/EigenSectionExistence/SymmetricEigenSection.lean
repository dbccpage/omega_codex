import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EigenSectionExistence.TranslationPreservesSections
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SymmetricEigenSections.Uniqueness

noncomputable section

open Classical

namespace PadicSections.G.SymmetricSectionExistence

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.CharacterUnitNsmul PadicSections.G.CharacterMembership PadicSections.G.EigenSymmetricSections PadicSections.G.BicharacterTranslation PadicSections.G.TranslationPreservesSections

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem χx_neg_right (T : ThetaVarietyData K Ω) {y : T.M} (hy : y ∈ T.Λ) (X : T.M) :
    T.χx y (-X) = (T.χx y X)⁻¹ := by
  rw [χx_mem T hy, χx_mem T hy, characterUnit_neg_right, Units.val_inv_eq_inv_val]

theorem eigenSectionSymmetricAfterTranslation_of (hC0 : C0) (hS0c : S0c) (hDv : Dv) (hCore : PadicSections.G.Uniqueness₄.Core) : EigenSectionSymmetricAfterTranslation := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT l m W hl hlp hm hW f₀ hS h0 hE
  have hL : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (hC0 p K k Ω hp hU).1
  have hF0 : T.IsFixedOverSubfield (k0 K k Ω) 0 := fun σ _ => smul_zero σ
  have hν2 : 2 ≤ l ^ (2 * m) := le_trans hl.two_le (Nat.le_self_pow (by omega) l)
  have hpl : ¬ p ∣ l := fun hd => hlp ((Nat.prime_dvd_prime_iff_eq hp hl).mp hd).symm
  have hpν : ¬ p ∣ l ^ (2 * m) := fun hd => hpl (hp.dvd_of_dvd_pow hd)
  have hplν : ¬ p ∣ l * l ^ (2 * m) := fun hd => (hp.dvd_mul.mp hd).elim hpl hpν
  set ν := l ^ (2 * m) with hνdef
  have hc0 := (hS0c p K k Ω hp hU h T hT _ hL).1 ν 0 0 f₀ hν2 hF0 hF0 hS
  have hFS : (fun X => f₀ (-X)) ∈ T.Sec (k0 K k Ω) ν 0 := by simpa using hc0.2.2.1
  have hF0' : (fun X => f₀ (-X)) ≠ 0 := by
    intro hz; apply h0; funext X; have := congrFun hz (-X); simpa using this
  have hFE : ∀ w ∈ W, ∃ a : Ω, T.Tr ν w (fun X => f₀ (-X)) = a • fun X => f₀ (-X) := by
    intro w hw
    obtain ⟨a, ha⟩ := hE (-w) (W.neg_mem hw)
    have hwΛ : ν • w ∈ T.Λ := ((hW.1 w).1 hw).1
    refine ⟨a, funext fun X => ?_⟩
    have := congrFun ha (-X)
    simp only [ThetaVarietyData.Tr, Pi.smul_apply, smul_eq_mul, smul_neg] at this ⊢
    rw [χx_neg_left T hwΛ, χx_neg_right T hwΛ, inv_inv, ← neg_add] at this
    exact this
  obtain ⟨b, hb, c, hc⟩ := hCore p K k Ω hp hU h T hT l m W hl hlp hm hW 0 f₀ (fun X => f₀ (-X))
    hF0 (by simpa using hS) (by simpa using hFS) h0 hF0' hE hFE
  have hbΛ : ν • b ∈ T.Λ := hb
  obtain ⟨β0, hβ0z, hβ0T⟩ : ∃ β0 : T.M, 2 • β0 - b ∈ T.Λ ∧ (l * ν) • β0 ∈ T.Λ := by
    by_cases hl2 : l = 2
    · have hp2 : ¬ p ∣ 2 := by
        intro hd
        exact hlp (hl2.trans ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd).symm)
      obtain ⟨Y, hY⟩ := (hDv p K k Ω hp hU h T hT 2 hp2).1 b
      refine ⟨Y, hY, ?_⟩
      have e : (l * ν) • Y = ν • (2 • Y - b) + ν • b := by
        rw [hl2, smul_sub, sub_add_cancel, smul_smul, mul_comm]
      rw [e]; exact T.Λ.add_mem (T.Λ.nsmul_mem hY ν) hbΛ
    · have hlo : Odd l := hl.eq_two_or_odd'.resolve_left hl2
      obtain ⟨j, hj⟩ : Odd ν := hlo.pow
      refine ⟨(j + 1) • b, ?_, ?_⟩
      · have e : 2 • ((j + 1) • b) - b = ν • b := by
          rw [smul_smul, hj, show 2 * (j + 1) = (2 * j + 1) + 1 by ring, add_smul, one_smul,
            add_sub_cancel_right]
        rw [e]; exact hbΛ
      · have e : (l * ν) • ((j + 1) • b) = (l * (j + 1)) • (ν • b) := by
          rw [smul_smul, smul_smul]; congr 1; ring
        rw [e]; exact T.Λ.nsmul_mem hbΛ _
  obtain ⟨y, hy, hβF⟩ := hT.o6b _ hL β0 ((hDv p K k Ω hp hU h T hT (l * ν) hplν).2.2 β0 hβ0T)
  set β := β0 + y with hβ
  have hz : 2 • β - b ∈ T.Λ := by
    have e : 2 • β - b = (2 • β0 - b) + 2 • y := by rw [hβ, smul_add]; abel
    rw [e]; exact T.Λ.add_mem hβ0z (T.Λ.nsmul_mem hy 2)
  have hβT : β ∈ T.TorsionPreimageSubgroup (l * ν) := by
    show (l * ν) • β ∈ T.Λ
    rw [hβ, smul_add]; exact T.Λ.add_mem hβ0T (T.Λ.nsmul_mem hy _)
  refine ⟨β, hβF, hβT, ?_⟩
  set z := 2 • β - b with hzdef
  have hnz : -z ∈ T.Λ := T.Λ.neg_mem hz
  have hTP := TP_of_mem_Sec hT hp hU hS0c hL hν2 hS
  have hc' : c ≠ 0 := by
    rintro rfl; apply hF0'; rw [hc, zero_smul]
  let η : T.M →+ Additive Ωˣ := ν • T.χ ⟨-z, hnz⟩ - T.χ ⟨ν • b, hbΛ⟩
  have hη : ∀ X, ((Additive.toMul (η X) : Ωˣ) : Ω) = T.χx (-z) X ^ ν / T.χx (ν • b) X := by
    intro X
    rw [χx_mem T hnz, χx_mem T hbΛ]
    simp [η, chU, toMul_sub, toMul_nsmul, div_eq_mul_inv]
  have ha0 : c * T.cx (-z) ^ ν * T.χx (-z) (ν • β) / T.χx (ν • b) (-β) ≠ 0 := by
    have := thetaMultiplier_ne_zero₂ T (-z); have := χx_ne T (-z) (ν • β); have := χx_ne T (ν • b) (-β)
    positivity
  refine ⟨Units.mk0 _ ha0, η, fun X => ?_⟩
  rw [hη, Units.val_mk0]
  have h1 := congrFun hc (X - β)
  simp only [Pi.smul_apply, smul_eq_mul, ThetaVarietyData.Tr] at h1
  have e1 : -(X - β) = -X + β := by abel
  have e2 : X - β + b = (X + β) + -z := by rw [hzdef]; abel
  rw [e1, e2, hTP (X + β) (-z) hnz, smul_add, χx_add_right T hnz, χx_nsmul_right T hnz,
    sub_eq_add_neg, χx_add_right T hbΛ] at h1
  show f₀ (-X + β) = _ * _ * f₀ (X + β)
  rw [h1]
  have := χx_ne T (ν • b) X; have := χx_ne T (ν • b) (-β)
  field_simp

end PadicSections.G.SymmetricSectionExistence
