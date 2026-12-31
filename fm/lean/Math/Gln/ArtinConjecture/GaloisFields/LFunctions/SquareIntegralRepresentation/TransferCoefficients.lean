import Gln.ArtinConjecture.GaloisFields.LFunctions.SquareIntegralRepresentation.SourceMoments
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Flat
open ArtinGalois.AW ArtinGalois.AW.Places

set_option linter.unusedSectionVars false
variable {P : Places}

section two
variable {U U' ι : Type} [MeasurableSpace U] [MeasurableSpace U']
variable (hMexp : ArtinGalois.MeanValueSeriesProperties.FormalExponentialProperties) (hnm : ∀ p : P.P, 1 ≤ nm p) (m : Measure U) (m' : Measure U') [SigmaFinite m]
  [SigmaFinite m'] (X : Side P U) (X' : Side P U') (bigp : P.P → Prop) (TT : Finset (P.P →₀ ℕ)) (L : ℝ)
  (hX : X.HasFactorAnalyticInputs m bigp TT L) (hX' : X'.HasFactorAnalyticInputs m' bigp TT L) (Fs : Finset ι) (d : ι → ℂ) (s₁ s₂ : ι → Shape P) (l₁ l₂ : ℂ)

def cf {Y : Type} (b : P.P → Y → ℂ) (y : Y) (l₁ l₂ : ℂ) (ν₁ ν₂ : P.P →₀ ℕ) : ℂ :=
  l₁ ^ dg ν₁ * l₂ ^ dg ν₂ * (ee b y ν₁ * conj (ee b y ν₂))

include hMexp hX hX' in
theorem expand_e {Y : Type} (b : P.P → Y → ℂ) (y : Y) (hbb : ∀ p, b (bar p) y = conj (b p y))
    (ν κ : P.P →₀ ℕ) :
    ee b y ν * monomialMoment (m.prod m') (H0 X X' Fs d s₁ s₂) (b0 X X' l₁ l₂) (ν + κ) =
      ∑ k ∈ Finset.HasAntidiagonal.antidiagonal ν,
        cf b y l₁ l₂ k.1 (monomialCompBar k.2) * SourceBilinearIntegral m m' X X' Fs d s₁ s₂ l₁ l₂ k.1 (monomialCompBar k.2) κ := by
  have hb : ∀ t, ee b y ν * mono (b0 X X' l₁ l₂ t) ν =
      ∑ k ∈ Finset.HasAntidiagonal.antidiagonal ν, cf b y l₁ l₂ k.1 (monomialCompBar k.2) *
        (mono (X.T0 t.1) k.1 * conj (mono (X'.T0 t.2) (monomialCompBar k.2))) := by
    intro t
    unfold ee
    rw [mul_assoc, ← mono_mul]
    rw [show (fun p => -b p y * b0 X X' l₁ l₂ t p) =
      fun p => l₁ * (-b p y * X.T0 t.1 p) + l₂ * (-b p y * st (X'.T0 t.2) p) by funext p; unfold b0; ring]
    rw [bin hMexp]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e2 : conj (ee b y (monomialCompBar k.2)) = (fact k.2 : ℂ)⁻¹ * mono (fun p => -b p y) k.2 := by
      rw [ee_mbar_eq_conj b y hbb, Complex.conj_conj]; rfl
    unfold cf
    rw [dg_mbar_eq, e2, mono_smul, mono_smul, mono_mul, mono_mul, mono_st]
    unfold ee; ring
  have pt : ∀ t : U × U', ee b y ν * (H0 X X' Fs d s₁ s₂ t * mono (b0 X X' l₁ l₂ t) (ν + κ)) =
      ∑ k ∈ Finset.HasAntidiagonal.antidiagonal ν, cf b y l₁ l₂ k.1 (monomialCompBar k.2) *
        (X.G0 t.1 * mono (X.T0 t.1) k.1 * conj (X'.G0 t.2 * mono (X'.T0 t.2) (monomialCompBar k.2)) *
          separatedWeightInitialLines X X' Fs d s₁ s₂ t * mono (b0 X X' l₁ l₂ t) κ) := by
    intro t
    rw [mono_add, show ee b y ν * (H0 X X' Fs d s₁ s₂ t * (mono (b0 X X' l₁ l₂ t) ν * mono (b0 X X' l₁ l₂ t) κ)) =
      (ee b y ν * mono (b0 X X' l₁ l₂ t) ν) * (H0 X X' Fs d s₁ s₂ t * mono (b0 X X' l₁ l₂ t) κ) by ring, hb,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold H0; simp only [map_mul]; ring
  unfold monomialMoment
  rw [← integral_const_mul, integral_congr_ae (Filter.Eventually.of_forall pt), integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul]; rfl
  · intro k _
    exact ((sourceBilinearIntegral_exp hMexp m m' X X' bigp TT L hX hX' Fs d s₁ s₂ l₁ l₂ k.1 (monomialCompBar k.2) κ).1).const_mul _

end two

theorem sum_restrict1 {α : Type} (A B : Finset α) (g : α → α → ℂ)
    (hg : ∀ a b, g a b ≠ 0 → (a ∈ A ∧ a ∈ B) ∧ (b ∈ A ∧ b ∈ B)) :
    ∑ a ∈ A, ∑ b ∈ A, g a b = ∑ a ∈ A ∩ B, ∑ b ∈ A ∩ B, g a b := by
  calc ∑ a ∈ A, ∑ b ∈ A, g a b = ∑ a ∈ A, ∑ b ∈ A ∩ B, g a b :=
        Finset.sum_congr rfl fun a _ => (Finset.sum_subset Finset.inter_subset_left fun b _ hb => by
          by_contra h; exact hb (Finset.mem_inter.mpr (hg a b h).2)).symm
    _ = ∑ a ∈ A ∩ B, ∑ b ∈ A ∩ B, g a b :=
        (Finset.sum_subset Finset.inter_subset_left fun a _ ha => Finset.sum_eq_zero fun b _ => by
          by_contra h; exact ha (Finset.mem_inter.mpr (hg a b h).1)).symm

theorem sum_restrict {α : Type} (A B : Finset α) (g : α → α → ℂ)
    (hg : ∀ a b, g a b ≠ 0 → (a ∈ A ∧ a ∈ B) ∧ (b ∈ A ∧ b ∈ B)) :
    ∑ a ∈ A, ∑ b ∈ A, g a b = ∑ a ∈ B, ∑ b ∈ B, g a b := by
  rw [sum_restrict1 A B g hg, sum_restrict1 B A g (fun a b h => by
    have := hg a b h; exact ⟨⟨this.1.2, this.1.1⟩, ⟨this.2.2, this.2.1⟩⟩), Finset.inter_comm]

end ArtinGaloisProofs.A6Flat
