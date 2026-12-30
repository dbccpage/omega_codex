import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.EquivariantFrame.TwistedMorphismLift

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem kAut_of_inv_inv {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {C : Cv k Ω} (γ : C.F ≃ₐ[Ω] C.F) :
    (ka γ⁻¹).inv = ka γ := by
  simp only [B.ConstantPreservingAut₃.inv, ka]
  congr 1

theorem pullbackClassEquivariant_of (hInducedJacobianMapProperty : InducedJacobianMapProperty) (hAu0 : CurveAutomorphismProperties) (hDe : DerivationStatement) (hKtb : Ktb) (hKta : Kta) (hKth : Kth)
    (hKtd : Ktd) (hKtf : Ktf) : PullbackClassEquivariant := by
  intro p l _ _ K _ _ k _ _ _ hlp hfg 𝒯 hOK Ω _ _ _ _ hU1 hU2 N hLv hDp 𝓕 h𝓕 ρY ρZ hPa g a E hK
  obtain ⟨hMo, hJ, hT₀, hT, -, -, hPw, hPwK, -, -, -, -, -, -, hZm, hMor, -⟩ := h𝓕
  have hp : p.Prime := Fact.out
  have hC : 𝓕.Zm.C.IsCurveModel := hZm.2.1.1
  have hYAu : ρY g ∈ RationalAutomorphisms k 𝓕.M.C := hPa.2.2.1 g
  have hδAu : (ρZ g)⁻¹ ∈ RationalAutomorphisms k 𝓕.Zm.C := by rw [← map_inv]; exact hPa.2.2.2.1 g⁻¹
  have hcl := hPa.2.2.2.2.2.2 g
  have hK₁ := kc_comp_push hKth hp hU2 hC (ρZ g)⁻¹ hT hMor a E hK
  rw [kAut_of_inv_inv] at hK₁
  have hM₁ := mor_comp_place_push hAu0 hDe hp hU2 hC (ρZ g)⁻¹ hδAu hMor
  obtain ⟨hMU, A, hKU⟩ := exists_hasThetaPullbackDatum_sum_jacobianPushHom hInducedJacobianMapProperty hAu0 hDe hKtb hKta hp hU2 hMo.2.1 hC hJ hT₀ hT hPw hPwK
    (ρY g) hYAu hM₁ a _ hK₁
  refine ⟨A, hasThetaPullbackDatum_of_sub_const hKtd hKtf hp hU2 hC hT hMU hMor ?_ A _ hKU⟩
  intro V V'
  rw [sub_eq_sub_iff_sub_eq_sub, ← Finset.sum_sub_distrib]
  conv_rhs => rw [← hPw.2.2 (𝓕.π' V - 𝓕.π' V')]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [← map_sub, ← map_sub]
  congr 1
  obtain ⟨X, hX⟩ := QuotientAddGroup.mk_surjective
    (𝓕.pr t (𝓕.π' (B.HPlace.push (ka (ρZ g)⁻¹) V) - 𝓕.π' (B.HPlace.push (ka (ρZ g)⁻¹) V')))
  have h2 := hcl t (B.HPlace.push (ka (ρZ g)⁻¹) V) (B.HPlace.push (ka (ρZ g)⁻¹) V') X
    (DegreeZeroDivisorPushHom 𝓕.i (ka (ρY g)) X) hX.symm (degreeZeroDivisorPushHom_spec _ _ _)
  rw [place_push_push_inv₂, place_push_push_inv₂] at h2
  rw [h2, ← map_sub (𝓕.pr t), ← hX]
  rfl

end PadicSections.G.Mv
