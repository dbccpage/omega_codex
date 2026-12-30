import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.Statements
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Incomparability
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionResidues.RootValue

noncomputable section

namespace PadicSections
namespace G

open B

theorem gaussRingAndPointRestriction_holds : GaussRingAndPointRestriction := by
  intro k₁ F F' _ _ _ _ _ _ _ p O z hfin _ _
  have hlt : ∀ (W : ValuationSubring F') (x : F),
      (W.comap (algebraMap F F')).valuation x < 1 ↔ W.valuation (algebraMap F F' x) < 1 :=
    fun W x => CRdSixC2SecResVal_comap_lt (algebraMap F F') W x
  have hle : ∀ (W : ValuationSubring F') (x : F),
      (W.comap (algebraMap F F')).valuation x ≤ 1 ↔ W.valuation (algebraMap F F' x) ≤ 1 := by
    intro W x
    rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff,
      ValuationSubring.mem_comap]
  have heq : ∀ (W : ValuationSubring F') (x : F),
      (W.comap (algebraMap F F')).valuation x = 1 ↔ W.valuation (algebraMap F F' x) = 1 := by
    intro W x
    rw [eq_iff_le_not_lt, eq_iff_le_not_lt, hle, hlt]
  have hG : ∀ W', GrdGauss O (algebraMap F F' z) W' → GrdGauss O z (W'.comap (algebraMap F F')) := by
    rintro W' ⟨h1, h2⟩
    refine ⟨?_, fun P hP hP1 => ?_⟩
    · rw [← h1]
      ext x
      simp only [ValuationSubring.mem_comap]
      rw [IsScalarTower.algebraMap_apply k₁ F F' x]
    · rw [heq, ← Polynomial.aeval_algebraMap_apply]
      exact h2 P hP hP1
  have hint : ∀ (t b : F), IsIntegral (Algebra.adjoin k₁ {t}) b →
      IsIntegral (Algebra.adjoin k₁ {algebraMap F F' t}) (algebraMap F F' b) := by
    intro t b hb
    let g := IsScalarTower.toAlgHom k₁ F F'
    have hm : ∀ x : Algebra.adjoin k₁ {t}, g x ∈ Algebra.adjoin k₁ {algebraMap F F' t} := by
      intro x
      have h : g (x : F) ∈ (Algebra.adjoin k₁ {t}).map g := Subalgebra.mem_map.2 ⟨(x : F), x.2, rfl⟩
      rw [AlgHom.map_adjoin, Set.image_singleton] at h
      exact h
    let φ : Algebra.adjoin k₁ {t} →+* Algebra.adjoin k₁ {algebraMap F F' t} :=
      RingHom.codRestrict ((g : F →+* F').comp (algebraMap (Algebra.adjoin k₁ {t}) F)) _ hm
    exact IsIntegral.map_of_comp_eq φ (algebraMap F F') (RingHom.ext fun _ => rfl) hb
  have hB : ∀ b ∈ gaussIntegralClosure O z, algebraMap F F' b ∈ gaussIntegralClosure O (algebraMap F F' z) := by
    intro b hb
    exact ⟨hint z b hb.1, fun W' hW' => hb.2 _ (hG W' hW')⟩
  have hB' : ∀ b ∈ gaussIntegralClosureInv O z, algebraMap F F' b ∈ gaussIntegralClosureInv O (algebraMap F F' z) := by
    intro b hb
    refine ⟨?_, fun W' hW' => hb.2 _ (hG W' hW')⟩
    have h := hint z⁻¹ b hb.1
    rw [map_inv₀] at h
    exact h
  have hAt : ∀ (u : ValuationSubring F') (b : F) (c : k₁),
      hasValueAtPoint u (algebraMap F F' b) c → hasValueAtPoint (u.comap (algebraMap F F')) b c := by
    intro u b c h
    unfold hasValueAtPoint at h ⊢
    rw [hlt, map_sub, ← IsScalarTower.algebraMap_apply]
    exact h
  refine ⟨hG, ?_, ?_⟩
  · intro u' W' _ hlt'
    refine lt_of_le_of_ne (fun x hx => hlt'.le hx) (fun he => ?_)
    have : Algebra.IsAlgebraic F F' := Algebra.IsAlgebraic.of_finite F F'
    have h := PadicSections.K.ValuationIncomparability.incomp (K := F) (Z := F') (O := u') (O' := W')
      (fun a => SetLike.ext_iff.1 he a) hlt'.le
    exact hlt'.ne h
  · intro u' u'' h
    rcases h with ⟨hz1, hz2, hb⟩ | ⟨hz1, hz2, hb⟩
    · refine Or.inl ⟨hz1, hz2, fun b hbB => ?_⟩
      obtain ⟨c, hc, h1, h2⟩ := hb _ (hB b hbB)
      exact ⟨c, hc, hAt _ _ _ h1, hAt _ _ _ h2⟩
    · refine Or.inr ⟨hz1, hz2, fun b hbB => ?_⟩
      obtain ⟨c, hc, h1, h2⟩ := hb _ (hB' b hbB)
      exact ⟨c, hc, hAt _ _ _ h1, hAt _ _ _ h2⟩

end G
end PadicSections
