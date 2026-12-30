import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.TaylorExpansion
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels.Q.DeL
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {r : ℕ} {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {C : PolarGapLaurentChart D ℂ_[l] K} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}

theorem one_sub_one_sub_pow_eq_mul_geom_sum (x : F) (N : ℕ) : 1 - (1 - x) ^ N = x * ∑ i ∈ Finset.range N, (1 - x) ^ i := by
  have := geom_sum_mul (1 - x) N
  linear_combination this

theorem chinese_remainder_regular_off_discs (X : ModelInDiscsAtInfinity M τ C) (T : Finset (HPlace Ω F)) (hT : ∀ Q ∈ T, ¬ IsPlaceInDisc X Q) {P : HPlace Ω F} (hPT : P ∈ T) (N : ℕ)
    (π : HPlace Ω F → F) (hπ : ∀ Q, IsUnif Q (π Q)) :
    ∃ e, X.ex e ∈ C.A ∧ MemPlaceIdealPow P (π P) N (e - 1) ∧ ∀ Q ∈ T, Q ≠ P → MemPlaceIdealPow Q (π Q) N e := by
  have : IsAlgClosed Ω := b.ok.1.1
  obtain ⟨-, -, -, -, -, hdeg1, -⟩ := PadicSections.V.CBaseT_base Ω F M.ff.1
  obtain ⟨g, E, hgE, hgA, hEP, hET⟩ := exists_regular_off_discs_with_orders X (T.erase P) (fun Q hQ => hT Q (Finset.mem_of_mem_erase hQ)) (fun _ => N) P
    (hT P hPT) 0 (Or.inl rfl) (Finset.notMem_erase P T)
  have hgP : g ∈ P.1 := (mem_place_iff_divisor_nonneg P (hπ P) hgE.2).2 (by rw [hEP])
  have hv1 : P.1.valuation g = 1 := by rw [hgE.2 P (π P) (hπ P), hEP, zpow_zero]
  obtain ⟨c, hc⟩ := exists_value_of_deg_one P (hdeg1 P) hgP
  have hc0 : c ≠ 0 := by
    rintro rfl
    have h : P.1.valuation (g - algebraMap Ω F 0) < 1 := hc
    rw [map_zero, sub_zero, hv1] at h
    exact lt_irrefl _ h
  set g' := algebraMap Ω F c⁻¹ * g
  have hg'A : X.ex g' ∈ C.A := by rw [map_mul]; exact C.A.mul_mem (expansion_algebraMap_mem_A X _) hgA
  have hg'1 : MemPlaceIdealPow P (π P) 1 (1 - g') := by
    have hval : Val P g' 1 := by
      show P.1.valuation (g' - algebraMap Ω F 1) < 1
      have e : g' - algebraMap Ω F 1 = algebraMap Ω F c⁻¹ * (g - algebraMap Ω F c) := by
        simp only [g', map_one, mul_sub, ← map_mul, inv_mul_cancel₀ hc0]
      rw [e, map_mul, place_valuation_algebraMap P (inv_ne_zero hc0), one_mul]; exact hc
    have := memPlaceIdealPow_neg (memPlaceIdealPow_one_sub_value (hπ P) hval)
    rwa [map_one, neg_sub] at this
  refine ⟨1 - (1 - g') ^ N, ?_, ?_, fun Q hQ hQP => ?_⟩
  · rw [map_sub, map_pow, map_sub, map_one]
    exact C.A.sub_mem C.A.one_mem (C.A.pow_mem (C.A.sub_mem C.A.one_mem hg'A) _)
  · have := memPlaceIdealPow_neg (memPlaceIdealPow_pow (hπ P) hg'1 N)
    rwa [show 1 - (1 - g') ^ N - 1 = -((1 - g') ^ N) by ring]
  · have hgQ : MemPlaceIdealPow Q (π Q) N g := (memPlaceIdealPow_iff_le_divisor (hπ Q) hgE.2 N).2 (hET Q (Finset.mem_erase.2 ⟨hQP, hQ⟩))
    have hg'Q : MemPlaceIdealPow Q (π Q) N g' := by
      have := memPlaceIdealPow_mul (hπ Q) ((memPlaceIdealPow_zero_iff Q (π Q) _).2 (Q.2.1 c⁻¹)) hgQ
      rwa [zero_add] at this
    have hg'm : g' ∈ Q.1 := (memPlaceIdealPow_zero_iff Q (π Q) _).1 (memPlaceIdealPow_mono (hπ Q) (by positivity) hg'Q)
    have hsum : (∑ i ∈ Finset.range N, (1 - g') ^ i) ∈ Q.1 :=
      Q.1.sum_mem fun i _ => Q.1.pow_mem (Q.1.sub_mem Q.1.one_mem hg'm) i
    rw [one_sub_one_sub_pow_eq_mul_geom_sum]
    have := memPlaceIdealPow_mul (hπ Q) hg'Q ((memPlaceIdealPow_zero_iff Q (π Q) _).2 hsum)
    rwa [add_zero] at this

end PadicSections.G.LocalCurveModels.Q.DeL
