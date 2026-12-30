import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueNorm.InertiaConjugation
import Gln.AnabelianGeometry.Foundations.LFunctions.PlacesAbove.FibreCriterion
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesAboveCount.Conjugacy

noncomputable section

namespace PadicSections
namespace G
namespace ValuationRingGaloisAction

variable {K : Type} [Field K]

theorem valuationSubring_act_mul (g h : HE.GK K) (w : ValuationSubring (HE.Cl K)) :
    HE.act (g * h) w = HE.act g (HE.act h w) := by
  ext a; rfl

theorem act_inv_act (g : HE.GK K) (w : ValuationSubring (HE.Cl K)) :
    HE.act g (HE.act g⁻¹ w) = w := by
  rw [← valuationSubring_act_mul, mul_inv_cancel]; ext a; rfl

theorem act_act_inv (g : HE.GK K) (w : ValuationSubring (HE.Cl K)) :
    HE.act g⁻¹ (HE.act g w) = w := by
  rw [← valuationSubring_act_mul, inv_mul_cancel]; ext a; rfl

theorem emb_pow {p : ℕ} {ka : Type} [Field ka] [Finite ka] [CharP ka p] [Algebra ka K]
    (hp : p.Prime) (hK : B.IsFunField ka K) (H : Subgroup (HE.GK K)) (hO : IsOpen (H : Set (HE.GK K)))
    (hI : ∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ∀ i, HE.InertAt i w → i ∈ H)
    (w0 : ValuationSubring (HE.Cl K)) (hw0 : w0 ≠ ⊤) (d : ℕ) (F : HE.GK K)
    (hd : HE.DegIs p w0 d) (hF : HE.Fr p F w0 d) (σ : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H →ₐ[K] HE.Cl K)
    (hσ : w0.comap (σ : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H →+* HE.Cl K) = w0.comap (algebraMap (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) (HE.Cl K))) :
    ∃ n : ℕ, ∀ z : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H, σ z = (F ^ n) (z : HE.Cl K) := by
  let φ : HE.Cl K →ₐ[K] HE.Cl K := σ.liftNormal (HE.Cl K)
  let g : HE.GK K := AlgEquiv.ofBijective φ (Algebra.IsAlgebraic.algHom_bijective φ)
  have hg : ∀ z : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H, g (z : HE.Cl K) = σ z := fun z => by
    change φ (z : HE.Cl K) = σ z
    have := AlgHom.liftNormal_commutes σ (HE.Cl K) z
    simpa using this
  have hs : (HE.act g⁻¹ w0).comap (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H).val.toRingHom = w0.comap (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H).val.toRingHom := by
    change _ = w0.comap (algebraMap (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) (HE.Cl K))
    rw [← hσ]
    ext z
    simp only [ValuationSubring.mem_comap]
    change g⁻¹.symm (z : HE.Cl K) ∈ w0 ↔ σ z ∈ w0
    rw [AlgEquiv.aut_inv, AlgEquiv.symm_symm, hg]
  obtain ⟨h, hfix, hact⟩ := valuationSubringsConjugate_holds K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) _ _ hs
  have hH : h ∈ H := mem_of_fixes_separableFixedField H hO h (fun a ha => hfix a ha)
  have hρ : HE.act (g * h⁻¹) w0 = w0 := by
    rw [valuationSubring_act_mul]
    conv_lhs => rw [← hact]
    rw [act_act_inv, act_inv_act]
  set N := H.normalCore
  have : H.FiniteIndex := finiteIndex_of_isOpen_algEquiv H hO
  have : Finite (HE.GK K ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  have hNo := InertiaConjugationOpen.core_open H hO
  have hNI := InertiaConjugationOpen.core_inert H hI
  obtain ⟨n, hn⟩ := DecompositionGroupQuotient.dec_mk hp hK N hNo w0 hw0 (hNI w0 hw0) d F hd hF _ hρ
  have hmem : (F ^ n)⁻¹ * (g * h⁻¹) ∈ N := by
    rw [← QuotientGroup.eq, hn, QuotientGroup.mk_pow]
  have hνH : (F ^ n)⁻¹ * (g * h⁻¹) ∈ H := H.normalCore_le hmem
  refine ⟨n, fun z => ?_⟩
  have e : g = F ^ n * ((F ^ n)⁻¹ * (g * h⁻¹)) * h := by group
  rw [← hg, e, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
    PlaceFibreFixedField.apply_eq_self_of_mem_Kp H h hH _ z.2, PlaceFibreFixedField.apply_eq_self_of_mem_Kp H _ hνH _ z.2]

end ValuationRingGaloisAction
end G
end PadicSections
