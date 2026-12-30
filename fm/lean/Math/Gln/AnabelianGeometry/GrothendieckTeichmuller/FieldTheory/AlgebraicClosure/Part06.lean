import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Algebra

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

private theorem Tw_symm₂ {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {τ : ℂ ≃+* ℂ}
    {t : X ≃ X'} {A : Set C(X, ℂ)} {A' : Set C(X', ℂ)} (h : CarriesFunctionsAlong τ t A A') :
    CarriesFunctionsAlong τ.symm t.symm A' A := by
  have key : ∀ (f : C(X, ℂ)) (f' : C(X', ℂ)), (∀ x, f' (t x) = τ (f x)) →
      ∀ x, f (t.symm x) = τ.symm (f' x) := by
    intro f f' e x
    have := e (t.symm x)
    rw [t.apply_symm_apply] at this
    rw [this, τ.symm_apply_apply]
  refine ⟨fun f' hf' => ?_, fun f hf => ?_⟩
  · obtain ⟨f, hf, e⟩ := h.2 f' hf'
    exact ⟨f, hf, key f f' e⟩
  · obtain ⟨f', hf', e⟩ := h.1 f hf
    exact ⟨f', hf', key f f' e⟩

private theorem map_mem_kk (φ : ℂ →+* ℂ) {z : ℂ} (h : z ∈ kk) : φ z ∈ kk := by
  have h1 : IsIntegral ℚ z := mem_algebraicClosure_iff'.1 h
  exact mem_algebraicClosure_iff'.2 (h1.map φ.toRatAlgHom)

theorem actionSixthImplication_holds : actionSixthImplication := by
  intro hC1 hR2 hL1 hRNG τ J L S S' t E x y g hE hA
  obtain ⟨hcj, -⟩ := (hL1 τ).2.1 S S' t E hE
  obtain ⟨hS, ht, hI⟩ := hE
  obtain ⟨hg, hA⟩ := hA
  obtain ⟨hEg, hRel⟩ := hI x y g hg
  have hS' : S'.Finite := by
    refine (hS.image τ).subset fun z hz => ?_
    refine ⟨τ.symm z, ?_, τ.apply_symm_apply z⟩
    by_contra hn
    have h1 := (t ⟨_, hn⟩).2
    rw [ht, τ.apply_symm_apply] at h1
    exact h1 hz
  refine ⟨hEg, fun Y' _ p' hp' f' hf' r' s' hr hs hmv w hw hJ => ?_⟩
  have hcj' : ConjugateVarietyPair τ.symm t.symm (LineFunctionAlgebra S') (LineFunctionAlgebra S) := ⟨hcj.r, hcj.l, Tw_symm₂ hcj.tw⟩
  obtain ⟨Y, _, p, ψ, hc⟩ := hR2 _ _ _ τ.symm t.symm _ _ p' hcj' hp'
  have hov : ∀ v, p' (ψ.symm v) = t (p v) := by
    intro v
    have := hc.projComm (ψ.symm v)
    rw [ψ.apply_symm_apply] at this
    rw [this, t.apply_symm_apply]
  have hc' : CjC τ t (LineFunctionAlgebra S) (LineFunctionAlgebra S') p p' ψ.symm := ⟨hc.r, hc.l, hov, Tw_symm₂ hc.tw⟩
  obtain ⟨f, -, hf⟩ := hc.tw.1 f' ((hRNG S' Y' p' hS' hp' kk).2.2.2 hf')
  have hfI : f ∈ PolynomialIntegralFunctions kk p := by
    obtain ⟨q, hm, hq, he⟩ := hf'
    refine ⟨q.map (mapRingHom (τ.symm : ℂ →+* ℂ)), hm.map _, fun i j => ?_, fun v => ?_⟩
    · rw [coeff_map, coe_mapRingHom, coeff_map]
      exact map_mem_kk _ (hq i j)
    · have e1 : f v = (τ.symm : ℂ →+* ℂ) (f' (ψ.symm v)) := by
        have := hf (ψ.symm v)
        rwa [ψ.apply_symm_apply] at this
      have e2 : (p v).1 = (τ.symm : ℂ →+* ℂ) (p' (ψ.symm v)).1 := by
        rw [hov, ht]
        exact (τ.symm_apply_apply _).symm
      rw [e1, e2, map_mapRingHom_evalEval, he, map_zero]
  have hr0 : p (ψ r') = x := by rw [hc.projComm, hr, t.symm_apply_apply]
  obtain ⟨s0, ⟨hs0, hm0⟩, -⟩ := hC1 _ _ p hc.r (ψ r') y g (hr0 ▸ hg)
  have hm1 := hRel Y Y' p p' ψ.symm hc' _ _ hr0 hs0 hm0
  rw [ψ.symm_apply_apply] at hm1
  have hs1 : ψ.symm s0 = s' :=
    (hC1 _ _ p' hp' r' (t y) (E g) (hr ▸ hEg)).unique ⟨by rw [hov, hs0], hm1⟩ ⟨hs, hmv⟩
  have hJ' : τ (J w) = f' r' := hJ
  have h2 := hA Y p hc.r f hfI _ _ hr0 hs0 hm0 w hw
    (by rw [hf, ← hJ', τ.symm_apply_apply])
  have h3 : s0 = ψ s' := by rw [← hs1, ψ.apply_symm_apply]
  show τ (L w) = f' s'
  rw [h2, h3, hf, τ.apply_symm_apply]

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
