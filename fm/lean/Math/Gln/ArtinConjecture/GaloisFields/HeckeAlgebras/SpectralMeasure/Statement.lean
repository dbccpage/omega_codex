import Gln.ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
set_option autoImplicit false
open NumberField Filter MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

def SpectralMeasurePairExists : Prop := SpecThm → SatakeG → ForallCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (w w' : RamanujanSelberg.G k r → ℂ),
  Z.L2 Sg w → Z.L2 Sg w' →
  ∃ ν d, Z.IsMixedSpectralMeasure Sg w w' ν d ∧ ν Set.univ ≤ eLpNorm w 2 (Z.μ.restrict Z.D) * eLpNorm w' 2 (Z.μ.restrict Z.D)
def SpectralMeasureOnAnnulus : Prop := SatakeG → ForallCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) ν,
  Z.L2 Sg w → Z.IsSphericalSpectralMeasure Sg w ν → ∀ᵐ x ∂ν, ∀ v ∉ Sg, ∃ t : Fin r → ℂ,
    (∀ i, RamanujanSelberg.q v ^ (-(r : ℝ)) ≤ ‖t i‖ ∧ ‖t i‖ ≤ RamanujanSelberg.q v ^ (r : ℝ)) ∧ ∀ m, x v m = ∑ i, t i ^ m
def AnnulusMomentsDetermineMeasure : Prop := SatakeG → ∀ (k : Type) [Field k] [NumberField k] (r : ℕ), 0 < r → ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (n : ℕ)
  (c : Fin n → ℂ) (ν : Fin n → Measure (Dat k)) (d : Fin n → Dat k → ℂ),
  (∀ j, IsFiniteMeasure (ν j) ∧ Measurable (d j) ∧ (∀ x, ‖d j x‖ ≤ 1) ∧
    ∀ᵐ x ∂ν j, (∀ v ∈ Sg, x v = 0) ∧ ∀ v ∉ Sg, ∃ t : Fin r → ℂ,
      (∀ i, RamanujanSelberg.q v ^ (-(r : ℝ)) ≤ ‖t i‖ ∧ ‖t i‖ ≤ RamanujanSelberg.q v ^ (r : ℝ)) ∧ ∀ m, x v m = ∑ i, t i ^ m) →
  (∀ l l' : LocalElementWord k r, (∀ p ∈ l ++ l', p.1 ∉ Sg) → ∑ j, c j * ∫ x, evW l x * star (evW l' x) * d j x ∂ν j = 0) →
  ∀ F : Dat k → ℂ, IsBoundedMeasurable₃ F → ∑ j, c j * ∫ x, F x * d j x ∂ν j = 0
def HeckeWordsPreserveSphericalL2 : Prop := ForallCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (l : LocalElementWord k r) (w w₁ : RamanujanSelberg.G k r → ℂ) (a : ℂ),
  (∀ p ∈ l, p.1 ∉ Sg) → Z.L2 Sg w → Z.L2 Sg w₁ → Z.L2 Sg (hkW l w) ∧ hkW l (a • w + w₁) = a • hkW l w + hkW l w₁

def AdelicHaarRightInvariant : Prop := ForallCMFieldData fun k _ _ _ r Z => Z.μ.IsMulRightInvariant

end ArtinGalois.AutomorphicHeckeAnalysis

namespace ArtinGaloisProofs.HeckeSpectralMeasurePair
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis

theorem int_star {α : Type} [MeasurableSpace α] (μ : Measure α) (f : α → ℂ) :
    ∫ x, star (f x) ∂μ = star (∫ x, f x ∂μ) := integral_conj

theorem heckeSpectrumOfSatake_of_annulusMeasure (hE : SpectralMeasurePairExists) (hA : SpectralMeasureOnAnnulus) (hD : AnnulusMomentsDetermineMeasure) (hH : HeckeWordsPreserveSphericalL2) : ArtinGalois.BaseChangeLemmaOfInputs.HeckeSpectrumOfSatake := by
  unfold ArtinGalois.BaseChangeLemmaOfInputs.HeckeSpectrumOfSatake
  intro hS hG k _ _ _ r Z hr Sg w w' hw hw'
  refine ⟨hE hS hG k r Z hr Sg w w' hw hw', ?_, ?_, ?_, ?_⟩
  · intro ν d ν' d' h h' F hF
    have key := hD hG k r hr Sg 2 ![1, -1] ![ν, ν'] ![d, d'] (by
        intro j; fin_cases j
        · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
        · exact ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1⟩) (by
        intro l l' hl
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [h.2.2.2.2 l l' hl, h'.2.2.2.2 l l' hl]; ring) F hF
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at key
    linear_combination key
  · intro ν hν
    have hA' := hA hG k r Z hr Sg w ν hw hν
    refine ⟨hν.1, measurable_const, fun _ => by simp, (hν.2.1.and hA').mono fun x hx => ⟨hx.1.1, hx.2⟩, ?_⟩
    intro l l' hl
    simpa using (hν.2.2 l l' hl).2
  · intro ν d ν' d' h h' F hF
    have hl2 : ∀ l l' : LocalElementWord k r, (∀ p ∈ l ++ l', p.1 ∉ Sg) → (∀ p ∈ l' ++ l, p.1 ∉ Sg) := fun l l' hl p hp =>
      hl p (by rw [List.mem_append] at hp ⊢; exact hp.symm)
    have key := hD hG k r hr Sg 2 ![1, -1] ![ν, ν'] ![d, fun x => star (d' x)] (by
        intro j; fin_cases j
        · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
        · exact ⟨h'.1, continuous_star.measurable.comp h'.2.1, fun x => by simpa using h'.2.2.1 x, h'.2.2.2.1⟩) (by
        intro l l' hl
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        have e1 := h.2.2.2.2 l l' hl
        have e2 := h'.2.2.2.2 l' l (hl2 l l' hl)
        have e3 : ∫ x, evW l x * star (evW l' x) * star (d' x) ∂ν' =
            star (∫ x, evW l' x * star (evW l x) * d' x ∂ν') := by
          rw [← int_star]; congr 1; ext x; simp [mul_comm, mul_left_comm]
        have e4 : ∫ g in Z.D, hkW l w g * star (hkW l' w' g) ∂Z.μ =
            star (∫ g in Z.D, hkW l' w' g * star (hkW l w g) ∂Z.μ) := by
          rw [← int_star]; congr 1; ext x; simp [mul_comm]
        rw [e3, e1, e2, e4]; ring) F hF
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at key
    have e5 : star (∫ x, star (F x) * d' x ∂ν') = ∫ x, F x * star (d' x) ∂ν' := by
      rw [← int_star]; congr 1; ext x; simp
    rw [e5]; linear_combination key
  · intro w₁ a ν d ν₁ d₁ ν₂ d₂ hw₁ h h₁ h₂ F hF
    have key := hD hG k r hr Sg 3 ![1, -a, -1] ![ν₂, ν, ν₁] ![d₂, d, d₁] (by
        intro j; fin_cases j
        · exact ⟨h₂.1, h₂.2.1, h₂.2.2.1, h₂.2.2.2.1⟩
        · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
        · exact ⟨h₁.1, h₁.2.1, h₁.2.2.1, h₁.2.2.2.1⟩) (by
        intro l l' hl
        have hl1 : ∀ p ∈ l, p.1 ∉ Sg := fun p hp => hl p (List.mem_append_left _ hp)
        have hl1' : ∀ p ∈ l', p.1 ∉ Sg := fun p hp => hl p (List.mem_append_right _ hp)
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons]
        rw [h₂.2.2.2.2 l l' hl, h.2.2.2.2 l l' hl, h₁.2.2.2.2 l l' hl, (hH k r Z hr Sg l w w₁ a hl1 hw hw₁).2]
        have m1 := (hH k r Z hr Sg l w w₁ a hl1 hw hw₁).1.2.2.2
        have m2 := (hH k r Z hr Sg l w₁ w₁ a hl1 hw₁ hw₁).1.2.2.2
        have m3 := ((hH k r Z hr Sg l' w' w' a hl1' hw' hw').1.2.2.2).star
        have i1 : Integrable (fun g => hkW l w g * star (hkW l' w' g)) (Z.μ.restrict Z.D) := m1.integrable_mul m3
        have i2 : Integrable (fun g => hkW l w₁ g * star (hkW l' w' g)) (Z.μ.restrict Z.D) := m2.integrable_mul m3
        have : ∫ g in Z.D, (a • hkW l w + hkW l w₁) g * star (hkW l' w' g) ∂Z.μ =
            a * ∫ g in Z.D, hkW l w g * star (hkW l' w' g) ∂Z.μ + ∫ g in Z.D, hkW l w₁ g * star (hkW l' w' g) ∂Z.μ := by
          rw [← integral_const_mul, ← integral_add (i1.const_mul a) i2]
          congr 1; ext g; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [this]; ring) F hF
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons] at key
    linear_combination key

end ArtinGaloisProofs.HeckeSpectralMeasurePair
