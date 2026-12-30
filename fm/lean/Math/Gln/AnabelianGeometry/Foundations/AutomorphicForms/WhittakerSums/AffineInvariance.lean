import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.ClassInvariance

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem inL_sub_mul_of_isDivOf₂ {E Dc : B.HDiv ka K} {y c : K} (hc : B.IsDivOf ka K c Dc) (hy : B.InL E y) :
    B.InL (E - Dc) (y * c) := by
  intro V t ht
  have hv := B.Voc_unif_ne_zero V ht
  rw [map_mul, hc V t ht]
  calc V.1.valuation y * V.1.valuation t ^ Dc V
      ≤ V.1.valuation t ^ (-(E V)) * V.1.valuation t ^ Dc V := by gcongr; exact hy V t ht
    _ = V.1.valuation t ^ (-((E - Dc) V)) := by
      rw [← zpow_add₀ hv]; congr 1; simp only [Finsupp.coe_sub, Pi.sub_apply]; ring

theorem isDivOf_mul_add₁₃ {x c : K} {Dx Dc : B.HDiv ka K} (hx : B.IsDivOf ka K x Dx)
    (hc : B.IsDivOf ka K c Dc) : B.IsDivOf ka K (x * c) (Dx + Dc) := by
  intro V t ht
  have hv := B.Voc_unif_ne_zero V ht
  rw [map_mul, hx V t ht, hc V t ht, ← zpow_add₀ hv]
  rfl

theorem isDivOf_inv_neg₉ {c : K} {Dc : B.HDiv ka K} (hc : B.IsDivOf ka K c Dc) :
    B.IsDivOf ka K c⁻¹ (-Dc) := by
  intro V t ht
  rw [map_inv₀, hc V t ht, Finsupp.neg_apply, zpow_neg]

theorem Ph_affine_invariant (d : AD l ka K) (hW : WeilDifferentialData ka K d.g d.K0 d.om) (hb : FunctionFieldBasicProperties ka K)
    {a : K} (ha : a ≠ 0) {Da : B.HDiv ka K} (hDa : B.IsDivOf ka K a Da) (b : K)
    (D : B.HDiv ka K) (ξ : B.HPlace ka K → K) :
    WhittakerSum d D ξ = WhittakerSum d (D - Da) (a • ξ + PadicSections.K.PrincipalRepartition ka b) := by
  classical
  have hdeg : (D - Da).deg = D.deg := by
    have h1 := (B.degHom ka K).map_sub D Da
    have h2 : Da.deg = 0 := hb.2.2.2.2.2.1 a Da ha hDa
    change (B.degHom ka K) (D - Da) = (B.degHom ka K) D
    rw [h1]
    change D.deg - Da.deg = D.deg
    rw [h2, sub_zero]
  unfold WhittakerSum
  rw [hdeg]
  congr 1
  let e : K ≃ K := Equiv.mulRight₀ a⁻¹ (inv_ne_zero ha)
  conv_rhs => rw [← finsum_comp_equiv e]
  apply finsum_congr
  intro x
  have hex : ∀ y : K, e y = y * a⁻¹ := fun _ => rfl
  rw [hex]
  have hinv := isDivOf_inv_neg₉ hDa
  have hiff : (x ∈ B.LSp (d.K0 - D) ∧ x ≠ 0) ↔
      (x * a⁻¹ ∈ B.LSp (d.K0 - (D - Da)) ∧ x * a⁻¹ ≠ 0) := by
    rw [mem_LSp_iff_inL₂, mem_LSp_iff_inL₂]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, mul_ne_zero h2 (inv_ne_zero ha)⟩
      have := inL_sub_mul_of_isDivOf₂ hinv h1
      rwa [show d.K0 - D - -Da = d.K0 - (D - Da) by abel] at this
    · rintro ⟨h1, h2⟩
      refine ⟨?_, fun h0 => h2 (by rw [h0, zero_mul])⟩
      have := inL_sub_mul_of_isDivOf₂ hDa h1
      rwa [show d.K0 - (D - Da) - Da = d.K0 - D by abel, mul_assoc, inv_mul_cancel₀ ha,
        mul_one] at this
  rw [finsum_eq_if, finsum_eq_if]
  by_cases hx : x ∈ B.LSp (d.K0 - D) ∧ x ≠ 0
  · rw [if_pos hx, if_pos (hiff.1 hx)]
    obtain ⟨Dx, hDx⟩ := hb.2.2.2.2.1 x hx.2
    rw [dvF_eq_of_isDivOf_of_baseP hb hDx, dvF_eq_of_isDivOf_of_baseP hb (isDivOf_mul_add₁₃ hDx hinv)]
    have e1 : Dx + -Da + d.K0 - (D - Da) = Dx + d.K0 - D := by abel
    rw [e1]
    congr 2
    have e2 : (x * a⁻¹) • (a • ξ + PadicSections.K.PrincipalRepartition ka b) = x • ξ + PadicSections.K.PrincipalRepartition ka (x * a⁻¹ * b) := by
      funext V
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, PadicSections.K.PrincipalRepartition]
      field_simp
    rw [e2, map_add, hW.2.2.2.2.1, add_zero]
  · rw [if_neg hx, if_neg (fun h => hx (hiff.2 h))]

end FunctionFieldLFunctionRoots
end G
end PadicSections
