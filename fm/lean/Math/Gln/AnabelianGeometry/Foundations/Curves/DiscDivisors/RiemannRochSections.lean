import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRoch.Part01
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.RegularOffDiscs
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.IdealPowers
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels.Q.DeL
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem memPlaceIdealPow_of_uniformizer_mul {k F : Type} [Field k] [Field F] [Algebra k F] {V : HPlace k F} {π f y : F} (hπ : IsUnif V π)
    (hf : V.1.valuation f = V.1.valuation π) {N : ℤ} (h : MemPlaceIdealPow V π (N + 1) (f * y)) : MemPlaceIdealPow V π N y := by
  unfold MemPlaceIdealPow at *
  have hne : V.1.valuation π ≠ 0 := ne_of_gt (isUnif_valuation_pos V hπ)
  rw [map_mul, hf, zpow_add_one₀ hne] at h
  have := mul_le_mul' (le_refl (V.1.valuation π)⁻¹) h
  rwa [inv_mul_cancel_left₀ hne, mul_comm _ (V.1.valuation π), inv_mul_cancel_left₀ hne] at this

theorem deg_sum_divisors {k F : Type} [Field k] [Field F] [Algebra k F] {ι : Type} (s : Finset ι) (D : ι → HDiv k F) :
    (∑ i ∈ s, D i).deg = ∑ i ∈ s, (D i).deg := by
  induction s using Finset.induction_on with
  | empty => simp [HDiv.deg]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, divisor_deg_add₄, ih]

variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {r : ℕ} {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {C : PolarGapLaurentChart D ℂ_[l] K} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}

theorem exists_regular_off_discs_with_orders (X : ModelInDiscsAtInfinity M τ C) (T : Finset (HPlace Ω F)) (hT : ∀ Q ∈ T, ¬ IsPlaceInDisc X Q) (n : HPlace Ω F → ℕ) (P : HPlace Ω F)
    (hP : ¬ IsPlaceInDisc X P) (e : ℤ) (he : e = 0 ∨ e = 1) (hPT : P ∉ T) :
    ∃ f E, IsPrincipalDivisorOf f E ∧ X.ex f ∈ C.A ∧ E P = e ∧ ∀ Q ∈ T, (n Q : ℤ) ≤ E Q := by
  have : IsAlgClosed Ω := b.ok.1.1
  have hF := M.ff.1
  obtain ⟨g, -, hsec⟩ := riemannRoch_exists_section_basePointFree hF
  obtain ⟨-, hu, -, -, -, hdeg1, -⟩ := PadicSections.V.CBaseT_base Ω F hF
  set Q₀ := X.Q 0 0
  set m : ℤ := 2 * g + e + ∑ Q ∈ T, (n Q : ℤ)
  set Dd : HDiv Ω F := Finsupp.single Q₀ m - Finsupp.single P e - ∑ Q ∈ T, Finsupp.single Q (n Q : ℤ)
  have hdeg : 2 * (g : ℤ) ≤ Dd.deg := by
    simp only [Dd, divisor_deg_sub₄, deg_sum_divisors, divisor_deg_single₃, hdeg1, m]
    push_cast; simp only [mul_one]; linarith
  obtain ⟨f, E, hfE, hle, h0⟩ := hsec Dd hdeg P
  have hQ₀ : ∀ Q, ¬ IsPlaceInDisc X Q → Q ≠ Q₀ := fun Q hQ h => hQ (h ▸ isPlaceInDisc_centre_zero X)
  have hDd : ∀ Q, ¬ IsPlaceInDisc X Q → Dd Q = -(if P = Q then e else 0) - (if Q ∈ T then (n Q : ℤ) else 0) := by
    intro Q hQ
    simp only [Dd, Finsupp.sub_apply, Finsupp.finsetSum_apply, Finsupp.single_apply, if_neg (hQ₀ Q hQ).symm]
    rw [Finset.sum_ite_eq']; ring
  have hle' := fun Q => (Finsupp.le_def.mp hle) Q
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply] at hle' h0
  refine ⟨f, E, hfE, ?_, ?_, fun Q hQ => ?_⟩
  · rw [expansion_mem_A_iff_regular_off_discs]
    intro Q hQ
    obtain ⟨π, hπ⟩ := hu Q
    rw [mem_place_iff_divisor_nonneg Q hπ hfE.2]
    have := hle' Q
    rw [hDd Q hQ] at this
    rcases he with rfl | rfl <;> split_ifs at this <;> omega
  · have := hDd P hP
    rw [this, if_pos rfl, if_neg hPT] at h0
    omega
  · have := hle' Q
    rw [hDd Q (hT Q hQ), if_pos hQ, if_neg (fun h : P = Q => hPT (h ▸ hQ))] at this
    omega

end PadicSections.G.LocalCurveModels.Q.DeL
