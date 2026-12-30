import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.Statement
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.Pullback
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.Pushforward
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.FiniteDegree
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.FundamentalIdentity
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.PushforwardPullback
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.GaloisTransitivity
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.AutomorphismPushforward

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem pullbackPushforwardGaloisSum_holds : PullbackPushforwardGaloisSum := by
  intro k F E _ _ _ _ _ hk hF hE a H _ hH Y D D' hPh hPu
  haveI := hk
  letI : Algebra F E := a.toRingHom.toAlgebra
  haveI : IsScalarTower k F E := IsScalarTower.of_algebraMap_eq (fun c => (a.commutes c).symm)
  haveI : FiniteDimensional F E := finiteDimensional_of_funField_algHom hF hE a
  set Z := ∑ γ : H, B.HDiv.push (kaA (γ : E ≃ₐ[k] E)) Y with hZdef
  have hfix : ∀ γ : H, ∀ x, (γ : E ≃ₐ[k] E) (a x) = a x := by
    intro γ x
    have hx : a x ∈ IntermediateField.fixedField H := by rw [hH]; exact ⟨x, rfl⟩
    exact (IntermediateField.mem_fixedField_iff H _).1 hx _ γ.2
  have hD'inv : ∀ γ : H, B.HDiv.push (kaA (γ : E ≃ₐ[k] E)) D' = D' := by
    intro γ
    have h1 := (pullbackPushforwardEquivariant_holds k F E hk hF hE a (kaA (AlgEquiv.refl : F ≃ₐ[k] F))
      (kaA (γ : E ≃ₐ[k] E)) (fun x => hfix γ x)).1 D D' hPu
    rw [divisor_push_aut_refl] at h1
    exact divisorPullbackUnique_holds k F E hk hF hE a D _ _ h1 hPu
  have hZinv : ∀ γ : H, B.HDiv.push (kaA (γ : E ≃ₐ[k] E)) Z = Z := by
    intro γ
    rw [hZdef, map_sum]
    simp_rw [← divisor_push_aut_mul]
    exact Fintype.sum_equiv (Equiv.mulLeft γ) _ _ (fun δ => rfl)
  have hconst : ∀ X : B.HDiv k E, (∀ γ : H, B.HDiv.push (kaA (γ : E ≃ₐ[k] E)) X = X) →
      ∀ W W' : B.HPlace k E, W.1.comap a.toRingHom = W'.1.comap a.toRingHom → X W' = X W := by
    intro X hX W W' h
    obtain ⟨g, rfl⟩ := exists_push_eq_of_comap_eq a H hH W W' h
    conv_lhs => rw [← hX g]
    exact B.HDiv.push_apply _ X W
  have hPD' : ZarhinThetaJacobians.IsDivisorPushforward a D' (Module.finrank F E • D) := by
    have h0 := pushforward_mapDomain hF hE a D'
    rw [pushforwardPullbackDegree_holds k F E hk hF hE a D D' _ hPu h0] at h0
    exact h0
  have hPZ : ZarhinThetaJacobians.IsDivisorPushforward a Z (Fintype.card H • D) := by
    have hY := eq_mapDomain_of_pushforward hF hE a Y D hPh
    have hm : Finsupp.mapDomain (PadicSections.G.VBelowMap.placeBelowAlongEmbedding hF hE a) Z = Fintype.card H • D := by
      rw [hZdef, Finsupp.mapDomain_finsetSum]
      have hγ : ∀ γ : H, Finsupp.mapDomain (PadicSections.G.VBelowMap.placeBelowAlongEmbedding hF hE a)
          (B.HDiv.push (kaA (γ : E ≃ₐ[k] E)) Y) = D := by
        intro γ
        rw [hY]
        simp only [B.HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
        rw [← Finsupp.mapDomain_comp]
        congr 1
        funext W
        apply Subtype.ext
        exact comap_push_place_of_fixes_range a γ (hfix γ) W
      rw [Finset.sum_congr rfl (fun γ _ => hγ γ), Finset.sum_const, Finset.card_univ]
    rw [← hm]
    exact pushforward_mapDomain hF hE a Z
  ext W
  obtain ⟨S, e, hS, -, -⟩ := sum_ramificationIndex_eq_finrank hF hE (PadicSections.G.VBelowMap.placeBelowAlongEmbedding hF hE a W)
  have hS' : ∀ W', W' ∈ S ↔ W'.1.comap a.toRingHom = (PadicSections.G.VBelowMap.placeBelowAlongEmbedding hF hE a W).1 :=
    fun W' => hS W'
  have hWS : W ∈ S := (hS' W).2 rfl
  have hsame : ∀ W' ∈ S, W.1.comap a.toRingHom = W'.1.comap a.toRingHom := by
    intro W' h
    rw [(hS' W').1 h]
    rfl
  have c1 := pushforward_coeff_eq_card_mul a D' _ hPD' _ S hS' (D' W)
    (fun W' h => hconst D' hD'inv W W' (hsame W' h))
  have c2 := pushforward_coeff_eq_card_mul a Z _ hPZ _ S hS' (Z W)
    (fun W' h => hconst Z hZinv W W' (hsame W' h))
  rw [finrank_eq_card_of_fixedField_eq_range a H hH] at c1
  rw [c1] at c2
  have hpos : (S.card : ℤ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 ⟨W, hWS⟩).ne'
  exact mul_left_cancel₀ hpos c2

end PadicSections.G.Mv
