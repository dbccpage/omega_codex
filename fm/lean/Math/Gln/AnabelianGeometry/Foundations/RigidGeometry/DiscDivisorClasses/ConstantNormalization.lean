import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.LocalNormalization
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
def DiscFunctionResidueOne : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  Ac b.j k τ → (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∃ k₀ : FinitePadicSubfield l, ∀ k' : FinitePadicSubfield l, k₀.1 ≤ k'.1 →
    ∀ r (X : DiscExpansionDatum M k' τ r) Q, IsDiscPlaceParametrization X Q → ∀ (D : PolarGapData r (IntegerSubring₃ k')) fn, IsGapPolarFunctionDatum X D fn →
      ∀ (m : DiscPoint b r →₀ ℤ) (f : F), IsPrincipalDivisorOf f (DiscPointDivisor Q m) → ∃ c : Ω, c ≠ 0 ∧ ∀ i, (M.V i).valuation (algebraMap Ω F c * f - 1) < 1
namespace OneUnitOfValuation
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {r : ℕ}
theorem expansion_const_mul (X : DiscExpansionDatum M k τ r) {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] (C : PolarGapLaurentChart D ℂ_[l] K) (ex : F →+* K)
    (hex : ∀ a, C.co (ex a) = X.e a) (c : Ω) (x : F) (j : Fin (r + 1)) (n : ℤ) :
    X.e (algebraMap Ω F c * x) j n = b.j c * X.e x j n := by
  rw [← hex, ← hex, map_mul]
  have h1 := C.mu (ex (algebraMap Ω F c)) (ex x) j n
  have hz : C.co (ex (algebraMap Ω F c)) j = fun i => if i = 0 then b.j c else 0 := by
    rw [hex]; exact congrFun (X.xp.1 c) j
  rw [hz] at h1
  have h2 := hasSum_single (f := fun i : ℤ => (if i = 0 then b.j c else 0) * C.co (ex x) j (n - i)) (0 : ℤ)
    (fun i hi => by rw [if_neg hi, zero_mul])
  rw [h1.unique h2]
  simp
theorem oneUnit_of_valuation_sub_one_lt_one (hM1 : M1) (X : DiscExpansionDatum M k τ r) {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] (C : PolarGapLaurentChart D ℂ_[l] K) (ex : F →+* K)
    (hex : ∀ a, C.co (ex a) = X.e a) (a : F) (h : ∀ j, (M.V (X.w j).1).valuation (a - 1) < 1) : U1 (ex a) := by
  by_cases ha : a - 1 = 0
  · rw [sub_eq_zero.1 ha, map_one]; simp [U1]
  have hc : ∀ j, ∃ c : Ω, (M.V (X.w j).1).valuation (algebraMap Ω F c * (a - 1)) = 1 :=
    fun j => (hM1 l Ω κ F b M M.t (Or.inl rfl)).2.1 _ _ ha
  choose c hc using hc
  have hgs : ∀ i (d : Ω), algebraMap Ω F d ∈ M.V i ↔ d ∈ b.O := fun i d => ((M.ff.2.2.2 (M.V i)).2 ⟨i, rfl⟩).1 d
  have norms_le_uniformBound : ∀ j, 1 < ‖b.j (c j)‖ := by
    intro j
    by_contra hle
    have hO : c j ∈ b.O := (b.ok.2.2.1 _).2 (not_lt.1 hle)
    have hv : (M.V (X.w j).1).valuation (algebraMap Ω F (c j)) ≤ 1 :=
      ((M.V _).valuation_le_one_iff _).2 ((hgs _ _).2 hO)
    have h1 := hc j
    rw [map_mul] at h1
    have h2 : (M.V (X.w j).1).valuation (algebraMap Ω F (c j)) * (M.V (X.w j).1).valuation (a - 1) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left' hv) (h j)
    rw [h1] at h2
    exact lt_irrefl _ h2
  have hco : ∀ j n, ‖X.e (a - 1) j n‖ ≤ ‖b.j (c j)‖⁻¹ := by
    intro j n
    have hin : algebraMap Ω F (c j) * (a - 1) ∈ M.V (X.w j).1 := ((M.V _).valuation_le_one_iff _).1 (hc j).le
    have hb := (((X.xp.2 _).2.2 j).1.1 hin) n
    rw [expansion_const_mul X C ex hex, norm_mul] at hb
    have hp : 0 < ‖b.j (c j)‖ := by linarith [norms_le_uniformBound j]
    rw [← mul_one (‖b.j (c j)‖⁻¹)]
    exact (le_inv_mul_iff₀ hp).2 hb
  let ρ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j => ‖b.j (c j)‖⁻¹
  have hρ : ρ < 1 := (Finset.sup'_lt_iff _).2 fun j _ => inv_lt_one_of_one_lt₀ (norms_le_uniformBound j)
  have hle : ∀ j n, ‖X.e (a - 1) j n‖ ≤ ρ := fun j n =>
    (hco j n).trans (Finset.le_sup' (fun j => ‖b.j (c j)‖⁻¹) (Finset.mem_univ j))
  have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg _) (hle 0 0)
  have hn : ‖ex a - 1‖ ≤ ρ := (C.nr (ex a - 1) ρ hρ0).2 fun j n => by
    rw [show ex a - 1 = ex (a - 1) by simp, hex]
    exact hle j n
  exact lt_of_le_of_lt hn hρ
end OneUnitOfValuation
theorem discFunctionConstNormalization_isAwayFromConstantTerms : M1 → DiscFunctionResidueOne → DiscFunctionConstNormalization := by
  intro hM1 hR l _ Ω κ F _ _ _ _ b M k τ hA hG
  obtain ⟨k0, h0⟩ := hR l Ω κ F b M k τ hA hG
  refine ⟨k0, fun k' hk r X Q hQ D fn hD K _ C hC ex hex m f hDv => ?_⟩
  obtain ⟨c, hc0, hcv⟩ := h0 k' hk r X Q hQ D fn hD m f hDv
  exact ⟨c, hc0, OneUnitOfValuation.oneUnit_of_valuation_sub_one_lt_one hM1 X C ex hex _ fun j => hcv _⟩
end PadicSections.G.LocalCurveModels
