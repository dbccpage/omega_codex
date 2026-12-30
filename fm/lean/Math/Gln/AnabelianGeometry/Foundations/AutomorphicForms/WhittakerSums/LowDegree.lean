import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.FiniteValues
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.AffineInvariance
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.IdeleRepresentative
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.SmallDefect
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Orders
import Gln.AnabelianGeometry.Foundations.Curves.RepartitionDuality.Membership

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem deg_nonneg_of_effective₃ {E : B.HDiv ka K} (h : 0 ≤ E) : 0 ≤ E.deg := by
  unfold B.HDiv.deg Finsupp.sum
  exact Finset.sum_nonneg fun V _ => mul_nonneg (h V) (Nat.cast_nonneg _)

theorem hDiv_deg_le_deg_of_le {M E : B.HDiv ka K} (h : M ≤ E) : M.deg ≤ E.deg := by
  have h1 := deg_nonneg_of_effective₃ (sub_nonneg.2 h)
  have h2 := (B.degHom ka K).map_sub E M
  change (E - M).deg = E.deg - M.deg at h2
  omega

theorem deg_single_of_deg_eq_one {x : B.HPlace ka K} (hx : x.deg = 1) (j : ℤ) :
    B.HDiv.deg (Finsupp.single x j : B.HDiv ka K) = j := by
  unfold B.HDiv.deg
  rw [Finsupp.sum_single_index (by simp), hx]
  simp

theorem hDiv_deg_add₂ (D E : B.HDiv ka K) : (D + E).deg = D.deg + E.deg :=
  (B.degHom ka K).map_add D E

theorem deg_sub_eq_deg_sub_deg (D E : B.HDiv ka K) : (D - E).deg = D.deg - E.deg :=
  (B.degHom ka K).map_sub D E

theorem det_wM_ne_zero : (swapMatrix₅ : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
  simp [swapMatrix₅, Matrix.det_fin_two_of]

theorem sub_principalRepartition_div_mem_RrA {a b : K} (ha : a ≠ 0) {Da F D : B.HDiv ka K} (hDa : B.IsDivOf ka K a Da)
    {ξ : B.HPlace ka K → K} (h : a • ξ - PadicSections.K.PrincipalRepartition ka b ∈ PadicSections.K.RrA (D + F)) :
    ξ - PadicSections.K.PrincipalRepartition ka (b / a) ∈ PadicSections.K.RrA (D + (Da + F)) := by
  intro V t ht
  have hV := h V t ht
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, PadicSections.K.PrincipalRepartition] at hV ⊢
  have hk : ξ V - b / a = a⁻¹ * (a * ξ V - b) := by field_simp
  rw [hk, mul_comm]
  have hinv := valuation_inv_eq_uniformizer_zpow V ht (hDa V t ht)
  have := valuation_mul_le_uniformizer_zpow V ht hV hinv
  refine this.trans (le_of_eq ?_)
  congr 1
  simp only [Finsupp.add_apply]; ring

theorem add_nonneg_of_isDivOf_of_mem_LSp (hb : FunctionFieldBasicProperties ka K) {a : K} {Da F : B.HDiv ka K} (hDa : B.IsDivOf ka K a Da)
    (haL : a ∈ B.LSp F) : 0 ≤ Da + F := by
  intro V
  obtain ⟨t, ht⟩ := hb.1 V
  have h1 := mem_LSp_iff_inL₂.1 haL V t ht
  rw [valuation_le_uniformizer_zpow_iff₂ V ht (hDa V t ht)] at h1
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply]
  omega

theorem whittakerLowDegreeReduction_of_invariant (d : AD l ka K) (hok : d.IsAdmissibleWhittakerData) (hI : WhittakerSumInvariant d) (hk : BallRationalApproximation d) :
    WhittakerLowDegreeReduction d := by
  have hA1 := ideleRepresentative_a1aL_holds l ka K d hok
  obtain ⟨-, -, -, -, -, -, hW, -, hpi, hx0, -, -, -, hB⟩ := hok
  have hMem := mem_holds ka K hB
  intro D ξ hξ hlow
  set j : ℤ := d.g + (-D.deg) / 2 with hj
  obtain ⟨a, ha0, haL, b, hab⟩ := hk D ξ hξ j (by omega) (by omega)
  obtain ⟨Da, hDa⟩ := hW.2.2.2.1 a ha0
  have hdegDa : Da.deg = 0 := hB.2.2.2.2.2.1 a Da ha0 hDa
  set E : B.HDiv ka K := Da + Finsupp.single d.x0 j with hE
  have hE0 : 0 ≤ E := add_nonneg_of_isDivOf_of_mem_LSp hB hDa haL
  have hdegE : E.deg = j := by
    rw [hE, hDiv_deg_add₂, hdegDa, deg_single_of_deg_eq_one hx0]; ring
  set η := ξ - PadicSections.K.PrincipalRepartition ka (b / a) with hη
  have hηE : η ∈ PadicSections.K.RrA (D + E) := by
    have := sub_principalRepartition_div_mem_RrA ha0 hDa (F := Finsupp.single d.x0 j) (D := D) hab
    simpa [hE, add_assoc] using this
  have hηA : η ∈ PadicSections.K.RepartitionSpace ka K := Submodule.sub_mem _ hξ (hMem.2.1 _)
  obtain ⟨x, Dx, hx, hM, hxη⟩ := exists_idele_congr_mod_adeleSpace d hpi hB D η hηA
  have hm0 := neg_ideleDiv_sub_le_of_mem_RrA d hpi hx hxη hηE hE0
  have hRel := hA1.1 D Dx x hx hM
  have hPI := hI swapMatrix₅ D (Dx - (-Dx - D)) (ideleComponentFamily x) (ideleComponentFamily x⁻¹) det_wM_ne_zero (hMem.1 x)
    (hMem.1 x⁻¹) hRel
  refine ⟨Dx - (-Dx - D), ideleComponentFamily x⁻¹, ?_, ?_⟩
  · have h1 := hDiv_deg_le_deg_of_le hm0
    have e1 := deg_sub_eq_deg_sub_deg Dx (-Dx - D)
    have e2 := deg_sub_eq_deg_sub_deg (-Dx) D
    have e3 : (-Dx).deg = -Dx.deg := (B.degHom ka K).map_neg Dx
    rw [hdegE] at h1
    omega
  · have h1 : WhittakerSum d D ξ = WhittakerSum d D η := by
      have h10 : B.IsDivOf ka K (1 : K) 0 := fun V t _ => by simp
      rw [Ph_affine_invariant d hW hB one_ne_zero h10 (-(b / a)) D ξ, sub_zero]
      congr 1
      funext V
      simp [hη, PadicSections.K.PrincipalRepartition, sub_eq_add_neg]
    rw [h1, Ph_congr_of_sub_mem_RrA d hW hxη, hPI]

theorem phFin_of_invariant_of_rationalApproximation (d : AD l ka K) (hok : d.IsAdmissibleWhittakerData) (hI : WhittakerSumInvariant d) (hk : BallRationalApproximation d)
    (hb : WhittakerFiniteValuesAboveDegree d) : PhFin d :=
  phFin_of_lowDegreeReduction d hb (whittakerLowDegreeReduction_of_invariant d hok hI hk)

end FunctionFieldLFunctionRoots
end G
end PadicSections
