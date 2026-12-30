import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.HeightTwoPeriods.Statements
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.HeightTwoPeriods.FrobeniusScalar
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory

theorem C3_of (hN1 : N1) (hW2 : W2) (hEq : PeriodFrobeniusEigenvalue) (hInj : OriginPeriodInjective) : C3 := by
  intro l f _ k ρ R K M I _ _ P D C _ V lam ε _ _ _ j hΓ hlam hlam2 hD hLf hj
  refine ⟨cover_frobenius_eq_scalar hN1 hW2 C V ε hLf, ?_⟩
  have hE := hEq l f k ρ R K P D C V lam ε hΓ hlam hlam2 hD hLf
  have hI := hInj l f k ρ R K P D C V lam ε hΓ hlam hlam2 hD hLf
  let y : I → M → P.R₀ := fun i a => ⟨V.lg (0, 0) (j i a), (hE (j i a)).1⟩
  have hy : ∀ i a, P.φ (y i a) = (ε : ℤ) • l • y i a := fun i a => (hE (j i a)).2
  have hpe := (V.pe (0, 0)).1
  have hind : ∀ c : I → ℚ_[l], (∀ a, ∑ i, P.al (algebraMap _ _ (c i)) * (y i a : R) = 0) → c = 0 := by
    intro c hc
    have h0 : ∀ a, (∑ i, c i • j i) a = 0 := by
      intro a
      apply hI
      rw [LinearMap.sum_apply, map_sum]
      simp only [LinearMap.smul_apply]
      rw [← hc a]
      exact Finset.sum_congr rfl fun i _ => (hpe (j i a)).2.1 (c i)
    have h1 : ∑ i, c i • j i = 0 := LinearMap.ext h0
    funext i
    exact (Fintype.linearIndependent_iff.mp hj) c h1 i
  obtain ⟨J, hcard, hJ⟩ := P.dz I M y ε hy hind
  refine ⟨J, hcard, fun c hc => ?_⟩
  funext ⟨i, hi⟩
  let c' : I → k.1 := fun i => if h : i ∈ J then c ⟨i, h⟩ else 0
  have := hJ c' (fun a => ?_) i hi
  · simpa [c', hi] using this
  · rw [← Finset.sum_coe_sort J]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (hc a)
    simp [c', y, i.2]

end PadicSections.G.LocalCurveModels
