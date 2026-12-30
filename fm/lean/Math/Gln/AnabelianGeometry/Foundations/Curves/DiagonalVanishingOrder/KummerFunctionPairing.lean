import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalVanishingOrder.PlacesAgree
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalCentre.KummerPairing

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem exists_kummerFunction_pairing (hS0b : S0b) (hS0c : S0c) (hS2 : S2) {p : ℕ} {K k Ω : Type} [Field K] [Field k]
    [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (m : ℕ) (hm : ¬ p ∣ m) (X a : T.M)
    (ha : a ∈ T.TorsionPreimageSubgroup m) :
    ∃ κ : T.M → Ω, κ X ∈ k0 K k Ω ⊔ T.fl X ∧
      (∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ k0 K k Ω, σ c = c) → κ (σ • X) = σ (κ X)) ∧
      (∀ Z, ∀ c ∈ T.TorsionPreimageSubgroup m, κ (Z + c) = T.ee m c a * κ Z) ∧
      (∀ Z ∈ T.TorsionPreimageSubgroup m, κ Z ≠ 0) ∧
      (∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) → T.red s X ∈ T.TorsionPreimageSubgroup m → s.SpecializesTo₂ (κ X) (κ (T.red s X))) ∧
      (∀ Z ∈ T.TorsionPreimageSubgroup m, κ Z ∈ k0 K k Ω) := by
  have hk0 : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  obtain ⟨-, hlamS, -⟩ := hS2 p K k Ω hp hU h T hT m hm
  by_cases hm1 : m < 2
  · have hm0 : m ≠ 0 := fun h0 => hm (h0 ▸ dvd_zero p)
    have e1 : m = 1 := by omega
    refine ⟨fun _ => 1, one_mem _, fun σ _ => (map_one σ).symm, fun Z c hc => ?_, fun _ _ => one_ne_zero,
      fun s _ _ => ImplicitDifferentiationAtPlace.to_one s, fun _ _ => one_mem _⟩
    have hcΛ : c ∈ T.Λ := by have := hc; change m • c ∈ T.Λ at this; rwa [e1, one_smul] at this
    rw [(hlamS a c ha hcΛ).2, one_mul]
  push Not at hm1
  have hfla := PadicSections.G.PointFieldGenericSum.tors_le hT hm ha (k0 K k Ω) hk0.1
  obtain ⟨y, hy, ha'F⟩ := hT.o6b _ hk0 a hfla
  set a' : T.M := a + y with ha'd
  have hyT : y ∈ T.TorsionPreimageSubgroup m := T.Λ.nsmul_mem hy m
  have ha' : a' ∈ T.TorsionPreimageSubgroup m := (T.TorsionPreimageSubgroup m).add_mem ha hyT
  have hee : ∀ c ∈ T.TorsionPreimageSubgroup m, T.ee m c a' = T.ee m c a := fun c hc =>
    TorsionLifts.weilPairing_add_mem_Lambda_right hS2 hp hU hT hm hc ha hy
  have hma' : m • a' ∈ T.Λ := ha'
  obtain ⟨b, hbF, hbne⟩ := hT.o11 {m • X, 0, a'} {1} (fun n hn => by
    rw [Finset.mem_singleton] at hn; subst hn
    exact prime_not_dvd_one_neg_one hp 1 (by simp))
  have hb1 : ∀ Y ∈ ({m • X, 0, a'} : Finset T.M), T.ϑ (Y + b) ≠ 0 := fun Y hY => by
    simpa using hbne Y hY 1 (by simp)
  have hgt : ∀ Z ∈ T.TorsionPreimageSubgroup m, KummerFunctionDenominator T m b Z ≠ 0 := by
    intro Z hZ
    unfold KummerFunctionDenominator
    rw [add_comm, ThetaShiftCharacter.theta_shift T hT _ _ hZ]
    exact mul_ne_zero (mul_ne_zero (ThetaShiftCharacter.cx_ne_zero T _) (ThetaShiftCharacter.chi_ne T _ _))
      (by simpa using hb1 0 (by simp))
  have hft : ∀ Z ∈ T.TorsionPreimageSubgroup m, KummerFunctionNumerator T m a' b Z ≠ 0 := by
    intro Z hZ
    unfold KummerFunctionNumerator
    refine div_ne_zero ?_ (ThetaShiftCharacter.chi_ne T _ _)
    rw [show m • Z + b + a' = (b + a') + m • Z by abel, ThetaShiftCharacter.theta_shift T hT _ _ hZ]
    exact mul_ne_zero (mul_ne_zero (ThetaShiftCharacter.cx_ne_zero T _) (ThetaShiftCharacter.chi_ne T _ _))
      (by rw [add_comm]; exact hb1 a' (by simp))
  have hgX : KummerFunctionDenominator T m b X ≠ 0 := hb1 (m • X) (by simp)
  obtain ⟨hf, hg⟩ := kummerFunction_numerator_denominator_mem_sections hp hU hT hS0c m hm1 hm a' b ha'F hbF hma'
  have hRg := (hS0b p K k Ω hp hU h T hT _ hk0 (m ^ 2) (m • b) _ (by nlinarith)
    (fx_nsmul_of_fx _ hbF) hf).2.2.2 _ hg
  refine ⟨KummerFunctionNumerator T m a' b / KummerFunctionDenominator T m b, (hRg.1 X hgX).1, fun σ hσ => (hRg.1 X hgX).2.2 σ hσ,
    fun Z c hc => ?_, fun Z hZ => div_ne_zero (hft Z hZ) (hgt Z hZ), fun s hs hr => hRg.2 s X hs (hgt _ hr),
    fun Z hZ => sup_le le_rfl (PadicSections.G.PointFieldGenericSum.tors_le hT hm hZ (k0 K k Ω) hk0.1) (hRg.1 Z (hgt Z hZ)).1⟩
  have := kummerFunction_quotient_add hT m a' b c Z hma' hc
  rw [hee c hc] at this
  exact this

end PadicSections.G
