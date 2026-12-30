import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SumMapFibres.FreePointsIntersection

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section E6E

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω]

theorem SumFibreFixedPoints.grp {G : Type} [AddCommGroup G] {a b c d : G} (h : a + b = c + d) :
    d + -b = a + -c := by
  rw [← sub_eq_zero, show d + -b - (a + -c) = (c + d) - (a + b) by abel, ← h, sub_self]

theorem SumFibreFixedPoints.translate_class_eq_zero (hXt : PlaceDivisorEleventhStatement) (hJR : CurveWithFormFifthStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ}
    {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {C : Cv K Ω} (hC : C.IsCurveModel) {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T}
    (hM : Mor k C T π) (hI : I1 k C T π) {n : ℤ} (hn : n ≠ 0) {L : IntermediateField K Ω}
    (hL : IsAlgClosedFiniteTrdeg L) {W₁ W₂ : C.CurvePlace₂} {y : T.M} (hy : T.IsFixedOverSubfield L y) (hW : C.IsGenericPointOver L W₁)
    (hs : n • π W₁ + (-n) • π W₂ = ZarhinThetaJacobians.cl T y) : ZarhinThetaJacobians.cl T y = 0 := by
  have hk : k0 K k Ω ≤ L := PadicSections.G.ThetaMultiplierRationality.k0_le hU L hL
  have hMn : Mor k C T (fun V => n • π V) := IntegerMultipleMorphism.morphism_zsmul hT n hM
  have hMm : Mor k C T (fun V => (-n) • π V) := IntegerMultipleMorphism.morphism_zsmul hT (-n) hM
  have hsp := exists_add_eq_class hXt hJR hp hU hT hC hC hMn hMm hL hk hy hW hs
  have ht : -ZarhinThetaJacobians.cl T y = 0 := by
    refine (hI n hn).2 _ fun V => ?_
    obtain ⟨V', hV'⟩ := hsp V
    refine ⟨V', SumOfTwoCurvesPointExistence.alg _ _ _ ?_⟩
    simpa only [neg_smul] using hV'
  exact neg_eq_zero.mp ht

theorem SumFibreFixedPoints.map_galoisAction_eq_of_fixes_pointField {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {C : Cv K Ω}
    {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hM : Mor k C T π) (σ : Ω ≃ₐ[K] Ω) {V : C.CurvePlace₂}
    (hσ : ∀ c ∈ C.ptF (k0 K k Ω) V, σ c = c) : π (C.gp σ V) = π V := by
  have hσk : ∀ c ∈ k0 K k Ω, σ c = c := fun c hc => hσ c (le_pointField₄ C _ V hc)
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (π V)
  have h1 := hM V a ha.symm
  rw [h1.2.1 σ hσk, ← ha]
  refine (QuotientAddGroup.eq (s := T.Λ)).mpr ?_
  have h0 : σ • a - a ∈ T.Λ := hT.o5e a σ fun c hc => hσ c (h1.1 hc)
  have e : -(σ • a) + a = -(σ • a - a) := by abel
  rw [e]; exact T.Λ.neg_mem h0

theorem SumFibreFixedPoints.galoisAction_fixes_pair_of_fixes_pointFields {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {C C' : Cv K Ω}
    {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} {π' : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hM : Mor k C T π) (hM' : Mor k C' T π')
    (hO : SumMapGenericallyInjective C C (k0 K k Ω) T π (-π)) {n : ℤ} (hn : n ≠ 0) {P U : C'.CurvePlace₂} {Q R : C.CurvePlace₂}
    (hG2 : G2 C C (k0 K k Ω) R Q) (he : n • (π' P + π Q) = n • (π' U + π R))
    (σ : Ω ≃ₐ[K] Ω) (hσP : ∀ c ∈ C'.ptF (k0 K k Ω) P, σ c = c)
    (hσU : ∀ c ∈ C'.ptF (k0 K k Ω) U, σ c = c) : C.gp σ R = R ∧ C.gp σ Q = Q := by
  have hσk : ∀ c ∈ k0 K k Ω, σ c = c := fun c hc => hσP c (le_pointField₄ C' _ P hc)
  have hA : Mor k C' T (fun V => n • π' V) := IntegerMultipleMorphism.morphism_zsmul hT n hM'
  have hB : Mor k C T (fun V => n • π V) := IntegerMultipleMorphism.morphism_zsmul hT n hM
  have fP : n • π' (C'.gp σ P) = n • π' P := SumFibreFixedPoints.map_galoisAction_eq_of_fixes_pointField hT hA σ hσP
  have fU : n • π' (C'.gp σ U) = n • π' U := SumFibreFixedPoints.map_galoisAction_eq_of_fixes_pointField hT hA σ hσU
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (n • π' P + n • π Q)
  have h1 : (fun V => n • π' V) P + (fun V => n • π V) Q = ZarhinThetaJacobians.cl T y := hy.symm
  have e1 : n • π' P + n • π Q = n • π' U + n • π R := by
    rw [← smul_add, ← smul_add]; exact he
  have h2 : (fun V => n • π' V) U + (fun V => n • π V) R = ZarhinThetaJacobians.cl T y := by
    show n • π' U + n • π R = _
    rw [← e1]; exact hy.symm
  have t1 := SumFibreGenericPair.tr hT hA hB σ hσk h1
  have t2 := SumFibreGenericPair.tr hT hA hB σ hσk h2
  have t1' : n • π' (C'.gp σ P) + n • π (C.gp σ Q) = ZarhinThetaJacobians.cl T (σ • y) := t1
  have t2' : n • π' (C'.gp σ U) + n • π (C.gp σ R) = ZarhinThetaJacobians.cl T (σ • y) := t2
  rw [fP] at t1'
  rw [fU] at t2'
  have e2 : n • π' P + n • π (C.gp σ Q) = n • π' U + n • π (C.gp σ R) := by rw [t1', t2']
  have g1 := SumFibreFixedPoints.grp e1
  have g2 := SumFibreFixedPoints.grp e2
  refine hO n hn R (C.gp σ R) Q (C.gp σ Q) hG2 ?_
  simp only [Pi.neg_apply, smul_add, smul_neg]
  rw [g1, g2]

end E6E

end PadicSections.G.Mv
