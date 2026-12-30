import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.Pullback
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.Pushforward
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.PushforwardPullback
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.GaloisPullbackPushforward
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.PurelyInseparablePrincipal
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.DivisorOfProduct
import Gln.AnabelianGeometry.Foundations.Curves.PolarDivisors.PullbackExistence
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.LaurentOrder
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GaussRing.FiniteExtensionFunctionField

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem pushforward_principal_of_galois {k F E L : Type} [Field k] [IsAlgClosed k] [Field F] [Field E] [Field L]
    [Algebra k F] [Algebra k E] [Algebra k L] [Algebra F E] [Algebra F L] [Algebra E L]
    [IsScalarTower k F E] [IsScalarTower k F L] [IsScalarTower k E L] [IsScalarTower F E L]
    [FiniteDimensional F E] [FiniteDimensional F L] [FiniteDimensional E L] [IsGalois F L]
    (hF : B.IsFunField k F) (hE : B.IsFunField k E)
    (D' : B.HDiv k E) (D : B.HDiv k F) (hD' : D' ∈ B.Prin k E)
    (hPh : ZarhinThetaJacobians.IsDivisorPushforward (IsScalarTower.toAlgHom k F E) D' D) : D ∈ B.Prin k F := by
  have hk : IsAlgClosed k := inferInstance
  have hL : B.IsFunField k L := PadicSections.V.isFunField_of_finiteDimensional₇ hF
  set a := IsScalarTower.toAlgHom k F E with ha
  set b := IsScalarTower.toAlgHom k E L with hb
  set c := IsScalarTower.toAlgHom k F L with hc
  have hcomp : b.comp a = c := AlgHom.ext fun x => (IsScalarTower.algebraMap_apply F E L x).symm
  obtain ⟨f, hf0, hfD⟩ := hD'
  obtain ⟨-, -, hdivF, -, -, -, -⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨-, hunifL, -, -, -, -, -⟩ := PadicSections.V.CBaseT_base k L hL
  set g : F := Algebra.norm F f with hg
  have hg0 : g ≠ 0 := Algebra.norm_ne_zero_iff.2 hf0
  set M := Module.finrank E L with hM
  have hMpos : M ≠ 0 := Module.finrank_pos.ne'
  obtain ⟨X, hXpu⟩ := ZarhinThetaJacobians.exists_divisor_pullback k E L hE hL b D'
  have hX : B.IsDivOf k L (b f) X := divisorPullbackOfPrincipal_holds k E L hk hE hL b f D' X hf0 hfD hXpu
  let R := (AlgEquiv.restrictScalarsHom k : (L ≃ₐ[F] L) →* (L ≃ₐ[k] L))
  let H := R.range
  haveI : Finite H := Finite.of_surjective _ R.rangeRestrict_surjective
  letI : Fintype H := Fintype.ofFinite H
  have hH : IntermediateField.fixedField H = c.fieldRange := by
    ext x
    rw [IntermediateField.mem_fixedField_iff]
    change _ ↔ x ∈ Set.range (algebraMap F L)
    rw [IsGalois.mem_range_algebraMap_iff_fixed]
    constructor
    · intro h τ
      exact h (R τ) ⟨τ, rfl⟩
    · rintro h σ ⟨τ, rfl⟩
      exact h τ
  obtain ⟨D3, hD3⟩ := (divisorPushforwardAdditive_holds k F L hk hF hL c).1 X
  obtain ⟨D4, hD4⟩ := ZarhinThetaJacobians.exists_divisor_pullback k F L hF hL c D3
  have hgal := pullbackPushforwardGaloisSum_holds k F L hk hF hL c H hH X D3 D4 hD3 hD4
  have hprod : B.IsDivOf k L (c (g ^ M)) D4 := by
    rw [hgal]
    have h1 := isDivOf_prod_aut_sum_push (Finset.univ : Finset H) (fun γ => kaA (γ : L ≃ₐ[k] L)) hX
    have h2 : ∏ γ : H, (kaA (γ : L ≃ₐ[k] L)).σ (b f) = c (g ^ M) := by
      have e1 : ∏ γ : H, (kaA (γ : L ≃ₐ[k] L)).σ (b f) = ∏ τ : L ≃ₐ[F] L, τ (b f) := by
        exact (Fintype.prod_equiv (Equiv.ofBijective R.rangeRestrict
          ⟨fun x y h => AlgEquiv.restrictScalarsHom_injective k (congrArg Subtype.val h),
            R.rangeRestrict_surjective⟩)
          (fun τ => τ (b f)) (fun γ : H => (kaA (γ : L ≃ₐ[k] L)).σ (b f)) (fun τ => rfl)).symm
      rw [e1, ← Algebra.norm_eq_prod_automorphisms]
      change algebraMap F L (Algebra.norm F (algebraMap E L f)) = algebraMap F L (g ^ M)
      rw [← Algebra.norm_norm (S := E), Algebra.norm_algebraMap, map_pow]
    rw [← h2]
    exact h1
  obtain ⟨DG, hDG⟩ := hdivF g hg0
  obtain ⟨D5, hD5⟩ := ZarhinThetaJacobians.exists_divisor_pullback k F L hF hL c (M • DG)
  have h5 : B.IsDivOf k L (c (g ^ M)) D5 :=
    divisorPullbackOfPrincipal_holds k F L hk hF hL c (g ^ M) (M • DG) D5 (pow_ne_zero _ hg0)
      (isDivOf_pow_nsmul₆ hDG M) hD5
  have h45 : D4 = D5 := isDivOf_unique_of_isUnif hunifL hprod h5
  rw [← h45] at hD5
  have hm := pushforward_mapDomain hF hL c D4
  have i1 := pushforwardPullbackDegree_holds k F L hk hF hL c D3 D4 _ hD4 hm
  have i2 := pushforwardPullbackDegree_holds k F L hk hF hL c (M • DG) D4 _ hD5 hm
  rw [finrank_toAlgHom_toAlgebra] at i1 i2
  have heqSmulDivisor : D3 = M • DG := by
    rw [i1] at i2
    exact smul_right_injective (B.HDiv k F) Module.finrank_pos.ne' i2
  have hmX := pushforward_mapDomain hE hL b X
  have j1 := pushforwardPullbackDegree_holds k E L hk hE hL b D' X _ hXpu hmX
  rw [finrank_toAlgHom_toAlgebra] at j1
  rw [j1] at hmX
  have hPhM : ZarhinThetaJacobians.IsDivisorPushforward a (M • D') (M • D) := by
    rw [eq_mapDomain_of_pushforward hF hE a D' D hPh, ← Finsupp.mapDomain_smul]
    exact pushforward_mapDomain hF hE a _
  have hC := divisorPushforwardComp_holds k F E L hk hF hE hL a b X (M • D') (M • D) hmX hPhM
  rw [hcomp] at hC
  have hD3' := (divisorPushforwardAdditive_holds k F L hk hF hL c).2.1 X D3 (M • D) hD3 hC
  rw [heqSmulDivisor] at hD3'
  have hDG' : D = DG := (smul_right_injective (B.HDiv k F) hMpos hD3').symm
  exact ⟨g, hg0, hDG' ▸ hDG⟩

end PadicSections.G.Mv
