import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.Decompletion.CyclotomicKernel

noncomputable section
open Classical
namespace PadicSections.G.SectionDatumSenTheory
variable {l : ℕ} [Fact l.Prime]

def IsIsometricChiTrivial (σ : Au l) : Prop := Iso σ ∧ chi σ = 1

theorem T7_C_chi_inv (σ : Au l) : chi σ⁻¹ * chi σ = 1 := by
  rw [← T2a_chi_mul, inv_mul_cancel, T2a_chi_one]

theorem T7_C_iso_mul {σ τ : Au l} (hσ : Iso σ) (hτ : Iso τ) : Iso (σ * τ) := fun z => by
  rw [T2a_mul_apply, hσ, hτ]

theorem T7_C_iso_inv {σ : Au l} (hσ : Iso σ) : Iso σ⁻¹ := fun z => by
  have := hσ (σ⁻¹ z)
  rw [← this, ← T2a_mul_apply, mul_inv_cancel]; rfl

theorem isIsometricChiTrivial_mul {σ τ : Au l} (hσ : IsIsometricChiTrivial σ) (hτ : IsIsometricChiTrivial τ) :
    IsIsometricChiTrivial (σ * τ) :=
  ⟨T7_C_iso_mul hσ.1 hτ.1, by rw [T2a_chi_mul, hσ.2, hτ.2, one_mul]⟩

theorem isIsometricChiTrivial_inv {σ : Au l} (hσ : IsIsometricChiTrivial σ) : IsIsometricChiTrivial σ⁻¹ :=
  ⟨T7_C_iso_inv hσ.1, by have := T7_C_chi_inv σ; rwa [hσ.2, mul_one] at this⟩

theorem T7_C_reps (k : FinitePadicSubfield l) (T : Finset (Au l)) (hT : IsCosetTransversal₃ Iso (IsIsometryFixingField k) T) :
    ∃ TH : Finset (Au l), IsCosetTransversal₃ IsIsometricChiTrivial (IsIsometryFixingField k) TH := by
  let E : Au l → Prop := fun τ => ∃ h, IsIsometricChiTrivial h ∧ IsIsometryFixingField k (τ⁻¹ * h)
  let pk : Au l → Au l := fun τ => if hh : E τ then Classical.choose hh else τ
  have hpk : ∀ τ, E τ → IsIsometricChiTrivial (pk τ) ∧ IsIsometryFixingField k (τ⁻¹ * pk τ) := by
    intro τ hh
    simp only [pk, dif_pos hh]
    exact Classical.choose_spec hh
  refine ⟨(T.filter E).image pk, ?_, ?_⟩
  · intro τ hτ
    obtain ⟨τ1, h1, rfl⟩ := Finset.mem_image.mp hτ
    exact (hpk τ1 (Finset.mem_filter.mp h1).2).1
  · intro h hh
    obtain ⟨τ, ⟨hτT, hτh⟩, huniq⟩ := hT.2 h hh.1
    have hE : E τ := ⟨h, hh, hτh⟩
    obtain ⟨hp1, hp2⟩ := hpk τ hE
    refine ⟨pk τ, ⟨Finset.mem_image.mpr ⟨τ, Finset.mem_filter.mpr ⟨hτT, hE⟩, rfl⟩, ?_⟩, ?_⟩
    · have := Gk_mul_of_Gk₂ (Gk_inv_of_Gk hp2) hτh
      simpa [mul_assoc] using this
    · rintro τ2 ⟨hτ2, hg⟩
      obtain ⟨τ3, h3, rfl⟩ := Finset.mem_image.mp hτ2
      have h3' := Finset.mem_filter.mp h3
      obtain ⟨_, hq2⟩ := hpk τ3 h3'.2
      have hg3 : IsIsometryFixingField k (τ3⁻¹ * h) := by
        have := Gk_mul_of_Gk₂ hq2 hg
        simpa [mul_assoc] using this
      rw [huniq τ3 ⟨h3'.1, hg3⟩]

theorem T7_C_tr (k : FinitePadicSubfield l) (TH : Finset (Au l)) (hT : IsCosetTransversal₃ IsIsometricChiTrivial (IsIsometryFixingField k) TH)
    (x : ℂ_[l]) (hx : ∀ g, IsCyclotomicKernelElement k g → g x = x) : IsFixedByCyclotomicKernel₂ (∑ τ ∈ TH, τ x) := by
  intro h0 hiso hchi
  have hh0 : IsIsometricChiTrivial h0 := ⟨hiso, hchi⟩
  let rep : Au l → Au l := fun σ => if hh : IsIsometricChiTrivial σ then Classical.choose (hT.2 σ hh).exists else σ
  have hrep : ∀ σ, IsIsometricChiTrivial σ → rep σ ∈ TH ∧ IsIsometryFixingField k ((rep σ)⁻¹ * σ) := by
    intro σ hh
    simp only [rep, dif_pos hh]
    exact Classical.choose_spec (hT.2 σ hh).exists
  have huniq : ∀ σ, IsIsometricChiTrivial σ → ∀ τ ∈ TH, IsIsometryFixingField k (τ⁻¹ * σ) → rep σ = τ := by
    intro σ hh τ hτ hg
    exact ((hT.2 σ hh).unique (hrep σ hh) ⟨hτ, hg⟩)
  have hHT : ∀ τ ∈ TH, IsIsometricChiTrivial τ := hT.1
  have hHk : ∀ σ, IsIsometricChiTrivial σ → IsCyclotomicKernelElement k ((rep σ)⁻¹ * σ) := by
    intro σ hh
    refine ⟨(hrep σ hh).2, ?_⟩
    have := isIsometricChiTrivial_mul (isIsometricChiTrivial_inv (hHT _ (hrep σ hh).1)) hh
    exact this.2
  rw [map_sum]
  refine Finset.sum_nbij' (fun τ => rep (h0 * τ)) (fun τ => rep (h0⁻¹ * τ)) ?_ ?_ ?_ ?_ ?_
  · intro τ hτ; exact (hrep _ (isIsometricChiTrivial_mul hh0 (hHT τ hτ))).1
  · intro τ hτ; exact (hrep _ (isIsometricChiTrivial_mul (isIsometricChiTrivial_inv hh0) (hHT τ hτ))).1
  · intro τ hτ
    have hs := isIsometricChiTrivial_mul hh0 (hHT τ hτ)
    obtain ⟨h1, h2⟩ := hrep _ hs
    refine huniq _ (isIsometricChiTrivial_mul (isIsometricChiTrivial_inv hh0) (hHT _ h1)) τ hτ ?_
    have := Gk_inv_of_Gk h2
    simpa [mul_assoc] using this
  · intro τ hτ
    have hs := isIsometricChiTrivial_mul (isIsometricChiTrivial_inv hh0) (hHT τ hτ)
    obtain ⟨h1, h2⟩ := hrep _ hs
    refine huniq _ (isIsometricChiTrivial_mul hh0 (hHT _ h1)) τ hτ ?_
    have := Gk_inv_of_Gk h2
    simpa [mul_assoc] using this
  · intro τ hτ
    have hs := isIsometricChiTrivial_mul hh0 (hHT τ hτ)
    show h0 (τ x) = rep (h0 * τ) x
    calc h0 (τ x) = (rep (h0 * τ) * ((rep (h0 * τ))⁻¹ * (h0 * τ))) x := by
          rw [mul_inv_cancel_left]; rfl
      _ = rep (h0 * τ) x := by rw [T2a_mul_apply, hx _ (hHk _ hs)]

end PadicSections.G.SectionDatumSenTheory
