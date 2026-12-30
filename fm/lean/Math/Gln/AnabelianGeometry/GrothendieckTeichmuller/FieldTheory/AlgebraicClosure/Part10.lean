import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Algebra

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

private theorem inv_apply_mem_algebraicClosure (a : RatFuncAbsoluteGaloisGroup) (c : Qb) : (a⁻¹ : RatFuncAbsoluteGaloisGroup) (c : RatFuncClosure₂) ∈ algebraicClosure ℚ RatFuncClosure₂ := by
  have h : IsAlgebraic ℚ (c : RatFuncClosure₂) := mem_algebraicClosure_iff.1 c.2
  exact mem_algebraicClosure_iff.2 (h.algHom ((a⁻¹ : RatFuncAbsoluteGaloisGroup).toRingEquiv.toRingHom.toRatAlgHom))

theorem independenceImplication_holds : independenceImplication := by
  intro hINV hAV hAC1 hAC2 hAC3 hAC6 j J S x π τ t E a hj hπ hE ha
  let J2 : RatFuncClosure₂ →+* ℂ := (τ : ℂ →+* ℂ).comp (J.comp ((a⁻¹ : RatFuncAbsoluteGaloisGroup) : RatFuncClosure₂ →+* RatFuncClosure₂))
  have hJ2 : ∀ w, J2 w = τ (J ((a⁻¹ : RatFuncAbsoluteGaloisGroup) w)) := fun w => rfl
  have hJ2c : ∀ c : Qb, J2 c = j c := by
    intro c
    let c' : Qb := ⟨(a⁻¹ : RatFuncAbsoluteGaloisGroup) (c : RatFuncClosure₂), inv_apply_mem_algebraicClosure a c⟩
    have h1 : a (c' : RatFuncClosure₂) = c := by
      show a ((a⁻¹ : RatFuncAbsoluteGaloisGroup) (c : RatFuncClosure₂)) = c
      rw [← AlgEquiv.mul_apply, mul_inv_cancel]; rfl
    rw [hJ2, show (a⁻¹ : RatFuncAbsoluteGaloisGroup) (c : RatFuncClosure₂) = (c' : RatFuncClosure₂) from rfl, hj.1 c', ha c', h1, hj.1 c]
  have hHm : IsRingMapOverConstants j J2 := ⟨hJ2c, fun v _ w _ => ⟨map_add J2 v w, map_mul J2 v w⟩⟩
  have htt : (a⁻¹ : RatFuncAbsoluteGaloisGroup) tt = tt := AlgEquiv.commutes _ _
  have hx := hπ.2.1
  have hy : (t x).1 = J2 tt := by rw [hE.2.1 x, hJ2, htt, hx]
  obtain ⟨c, hc⟩ := hAC1 j J J2 tt S x (t x) hπ.1.1 hj hHm hAV.1 hx hy
  refine ⟨c, hc.1, ?_⟩
  intro g g' hg
  have h1 := hAC6 τ J (fun w => J (g.1 w)) S S t E x x (π g) hE (hπ.2.2 g)
  have h2 := (hINV _ _ _ _ _ _ h1).1 (a⁻¹)
  have e1 : (fun w => τ (J ((a⁻¹ : RatFuncAbsoluteGaloisGroup) w))) = (fun w => J2 w) := rfl
  have e2 : (fun w => τ (J (g.1 ((a⁻¹ : RatFuncAbsoluteGaloisGroup) w)))) = (fun w => J2 (g'.1 w)) := by
    funext w
    rw [hJ2, hg, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← AlgEquiv.mul_apply (a⁻¹), inv_mul_cancel]
    rfl
  rw [e1, e2] at h2
  have hA := hAC3 J J2 (fun w => J2 (g'.1 w)) S x (t x) (t x) c (E (π g)) hc h2
  have h3 := (hINV _ _ _ _ _ _ hc).1 g'.1
  have hB := hAC3 J (fun w => J (g'.1 w)) (fun w => J2 (g'.1 w)) S x x (t x) (π g') c (hπ.2.2 g') h3
  have hEq := hAC2 J (fun w => J2 (g'.1 w)) tt S x (t x) _ _ hπ.1 hAV.1 hx hA hB
  rw [← hEq]; group

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
