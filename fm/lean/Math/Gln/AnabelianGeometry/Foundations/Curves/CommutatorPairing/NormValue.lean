import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CommutatorPairing.ValuesOnCover

namespace PadicSections
namespace G
namespace NormValueOnDivisor

open B V K UnramifiedGaloisCover

theorem evN {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
    [Algebra F F'] [IsScalarTower k F F'] (c : UnramifiedGaloisCover₂ k F F') (h : F') (n : F) (D : HDiv k F)
    (E : HDiv k F') (b : k) (hEP : ∀ P' : HPlace k F', E P' = D (c.res P'))
    (hn : algebraMap F F' n = ConjugateProduct F h) (hEv : IsValueOnDivisor h E b) : IsValueOnDivisor n D b := by
  classical
  have := c.hfin
  have hnm : ConjugateProduct F h = ∏ τ : F' ≃ₐ[F] F', τ h := finprod_eq_prod_of_fintype _
  have exists_place_above₆ := c.exists_place_above₆
  choose Wof hRestrictFirstCoordinate hWfib using exists_place_above₆
  have hfree := fun W => c.hfree W
  have hsupp : ∀ V ∈ E.support, ∃ z, IsValueAtPlace V h z ∧ z ≠ 0 := exists_value_ne_zero_of_valueOnDivisor hEv
  have hmem : ∀ P ∈ D.support, ∀ τ : F' ≃ₐ[F] F',
      HPlace.push (ConstantPreservingAut₄ (k := k) τ) (Wof P) ∈ E.support := by
    intro P hP τ
    rw [Finsupp.mem_support_iff, hEP, (hWfib P _).2 ⟨τ, rfl⟩]
    exact Finsupp.mem_support_iff.1 hP
  let G : HPlace k F → k := fun P =>
    ∏ τ : F' ≃ₐ[F] F', UnitValueAtPlace (HPlace.push (ConstantPreservingAut₄ (k := k) τ) (Wof P)) h
  have hval : ∀ P ∈ D.support, IsValueAtPlace P n (G P) ∧ G P ≠ 0 := by
    intro P hP
    have hv : ∀ τ : F' ≃ₐ[F] F',
        IsValueAtPlace (HPlace.push (ConstantPreservingAut₄ (k := k) τ) (Wof P)) h
          (UnitValueAtPlace (HPlace.push (ConstantPreservingAut₄ (k := k) τ) (Wof P)) h) ∧
        UnitValueAtPlace (HPlace.push (ConstantPreservingAut₄ (k := k) τ) (Wof P)) h ≠ 0 := by
      intro τ
      obtain ⟨z, hz, hz0⟩ := hsupp _ (hmem P hP τ)
      rw [unitValueAtPlace_eq_of_value hz hz0]
      exact ⟨hz, hz0⟩
    have hv2 : IsValueAtPlace (Wof P) (∏ τ : F' ≃ₐ[F] F', τ h)
        (∏ τ : F' ≃ₐ[F] F', UnitValueAtPlace (HPlace.push (ConstantPreservingAut₄ (k := k) τ⁻¹) (Wof P)) h) := by
      apply isValue_finset_prod
      intro τ _
      have h1 := isValue_push_of_constantsAut (ConstantPreservingAut₄ (k := k) τ) (RingEquiv.refl k) (constantPreservingAut_on_constants τ)
        (hv τ⁻¹).1
      rw [ClPerfEvN_back] at h1
      exact ⟨h1, (hv τ⁻¹).2⟩
    have hG : (∏ τ : F' ≃ₐ[F] F', UnitValueAtPlace (HPlace.push (ConstantPreservingAut₄ (k := k) τ⁻¹) (Wof P)) h) =
        G P := Fintype.prod_equiv (Equiv.inv _) _ _ (fun τ => rfl)
    rw [hG, ← hnm, ← hn, UnramifiedCoverValues.isVal_algebraMap_iff_isVal_res c, hRestrictFirstCoordinate P] at hv2
    exact ⟨hv2, Finset.prod_ne_zero_iff.2 fun τ _ => (hv τ).2⟩
  refine ⟨G, hval, ?_⟩
  rw [eq_valueProdOnDivisor_of_evalOnDivisor hEv]
  unfold ValueProdOnDivisor Finsupp.prod
  rw [← Finset.prod_fiberwise_of_maps_to (s := E.support) (t := D.support) (g := c.res)
    (fun P' hP' => by
      rw [Finsupp.mem_support_iff, ← hEP]
      exact Finsupp.mem_support_iff.1 hP')]
  apply Finset.prod_congr rfl
  intro P hP
  have hset : E.support.filter (fun P' => c.res P' = P) =
      Finset.univ.image (fun τ : F' ≃ₐ[F] F' => HPlace.push (ConstantPreservingAut₄ (k := k) τ) (Wof P)) := by
    ext P'
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨-, hP'⟩
      obtain ⟨τ, rfl⟩ := (hWfib P P').1 hP'
      exact ⟨τ, rfl⟩
    · rintro ⟨τ, rfl⟩
      exact ⟨hmem P hP τ, (hWfib P _).2 ⟨τ, rfl⟩⟩
  rw [hset, Finset.prod_image (fun τ _ τ' _ hτ => hfree (Wof P) τ τ' hτ)]
  simp only [G]
  rw [← Finset.prod_zpow]
  apply Finset.prod_congr rfl
  intro τ _
  rw [hEP, (hWfib P _).2 ⟨τ, rfl⟩]

end NormValueOnDivisor
end G
end PadicSections
