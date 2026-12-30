import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.ChoiceOfParameter

noncomputable section

namespace PadicSections
namespace G

open B

theorem algEquiv_fixes_adjoin_singleton {k₁ F F' : Type} [Field k₁] [Field F] [Field F'] [Algebra k₁ F] [Algebra F F']
    [Algebra k₁ F'] [IsScalarTower k₁ F F'] (σ : F' ≃ₐ[F] F') (t : F') (ht : σ t = t) :
    ∀ s ∈ Algebra.adjoin k₁ ({t} : Set F'), σ s = s := by
  intro s hs
  have hle : Algebra.adjoin k₁ ({t} : Set F') ≤
      AlgHom.equalizer ((σ : F' →ₐ[F] F').restrictScalars k₁) (AlgHom.id k₁ F') :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 ht)
  exact hle hs

theorem isIntegral_adjoin_algEquiv_of_fixed {k₁ F F' : Type} [Field k₁] [Field F] [Field F'] [Algebra k₁ F] [Algebra F F']
    [Algebra k₁ F'] [IsScalarTower k₁ F F'] (σ : F' ≃ₐ[F] F') (t : F') (ht : σ t = t) (b : F')
    (hb : IsIntegral (Algebra.adjoin k₁ ({t} : Set F')) b) :
    IsIntegral (Algebra.adjoin k₁ ({t} : Set F')) (σ b) := by
  obtain ⟨q, hqm, hq⟩ := hb
  refine ⟨q, hqm, ?_⟩
  have h1 := congrArg (σ : F' →+* F') hq
  rw [map_zero, Polynomial.hom_eval₂] at h1
  have hc : (σ : F' →+* F').comp (algebraMap (Algebra.adjoin k₁ ({t} : Set F')) F') =
      algebraMap (Algebra.adjoin k₁ ({t} : Set F')) F' := by
    ext s
    exact algEquiv_fixes_adjoin_singleton σ t ht s s.2
  rw [hc] at h1
  exact h1

theorem gaussRingAndPointGaloisInvariance_holds : GaussRingAndPointGaloisInvariance := by
  intro k₁ F F' _ _ _ _ _ _ _ p O z hzS' σ
  have hσz : σ (algebraMap F F' z) = algebraMap F F' z := σ.commutes z
  have hσk : ∀ c : k₁, σ (algebraMap k₁ F' c) = algebraMap k₁ F' c := by
    intro c
    rw [IsScalarTower.algebraMap_apply k₁ F F', AlgEquiv.commutes]
  have hG : ∀ W', GrdGauss O (algebraMap F F' z) W' →
      GrdGauss O (algebraMap F F' z) (W'.comap σ.toAlgHom.toRingHom) := by
    intro W' hW'
    refine ⟨?_, fun P hP1 hP2 => ?_⟩
    · ext c
      rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap]
      show σ (algebraMap k₁ F' c) ∈ W' ↔ c ∈ O
      rw [hσk, ← ValuationSubring.mem_comap, hW'.1]
    · rw [comap_valuation_eq_one_iff₂]
      have e : σ.toAlgHom.toRingHom (Polynomial.aeval (algebraMap F F' z) P) =
          Polynomial.aeval (algebraMap F F' z) P := by
        show ((σ : F' →ₐ[F] F').restrictScalars k₁) (Polynomial.aeval (algebraMap F F' z) P) = _
        rw [← Polynomial.aeval_algHom_apply]
        exact congrArg (fun x => Polynomial.aeval x P) hσz
      rw [e]
      exact hW'.2 P hP1 hP2
  refine ⟨hG, ?_⟩
  have hLa : ∀ b ∈ gaussIntegralFunctions O (algebraMap F F' z), σ b ∈ gaussIntegralFunctions O (algebraMap F F' z) := by
    intro b hb W hW
    exact hb _ (hG W hW)
  have hBm : ∀ b ∈ gaussIntegralClosure O (algebraMap F F' z), σ b ∈ gaussIntegralClosure O (algebraMap F F' z) := fun b hb =>
    ⟨isIntegral_adjoin_algEquiv_of_fixed σ _ hσz b hb.1, hLa b hb.2⟩
  have hσzi : σ (algebraMap F F' z)⁻¹ = (algebraMap F F' z)⁻¹ := by rw [map_inv₀, hσz]
  have hBm' : ∀ b ∈ gaussIntegralClosureInv O (algebraMap F F' z), σ b ∈ gaussIntegralClosureInv O (algebraMap F F' z) := fun b hb =>
    ⟨isIntegral_adjoin_algEquiv_of_fixed σ _ hσzi b hb.1, hLa b hb.2⟩
  have hAt : ∀ (u : ValuationSubring F') (b : F') (c : k₁), hasValueAtPoint u (σ b) c →
      hasValueAtPoint (u.comap σ.toAlgHom.toRingHom) b c := by
    intro u b c h
    unfold hasValueAtPoint at h ⊢
    rw [valuation_comap_lt_one_iff₂]
    show u.valuation (σ (b - algebraMap k₁ F' c)) < 1
    rw [map_sub, hσk]
    exact h
  have hzmem : ∀ u : ValuationSubring F', algebraMap F F' z ∈ u.comap σ.toAlgHom.toRingHom ↔
      algebraMap F F' z ∈ u := by
    intro u
    rw [ValuationSubring.mem_comap]
    show σ _ ∈ u ↔ _
    rw [hσz]
  intro u' u'' h
  rcases h with ⟨h1, h2, hb⟩ | ⟨h1, h2, hb⟩
  · refine Or.inl ⟨(hzmem u').2 h1, (hzmem u'').2 h2, fun b hb' => ?_⟩
    obtain ⟨c, hc, e1, e2⟩ := hb (σ b) (hBm b hb')
    exact ⟨c, hc, hAt u' b c e1, hAt u'' b c e2⟩
  · refine Or.inr ⟨fun h => h1 ((hzmem u').1 h), fun h => h2 ((hzmem u'').1 h), fun b hb' => ?_⟩
    obtain ⟨c, hc, e1, e2⟩ := hb (σ b) (hBm' b hb')
    exact ⟨c, hc, hAt u' b c e1, hAt u'' b c e2⟩

end G
end PadicSections
