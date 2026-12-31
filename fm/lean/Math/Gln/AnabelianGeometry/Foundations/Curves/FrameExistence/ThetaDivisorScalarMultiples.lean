import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullbackSum.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GenericPowerRoots.MainWithJacobian
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EquivariantJacobianMaps.Part02
import Gln.AnabelianGeometry.Foundations.Curves.CartierStableForms.NegativeMorphism

noncomputable section

open Classical

namespace PadicSections.G.MorphismMultiples

open PadicSections.G.Mv PadicSections.G.ThetaVarieties

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω]

theorem mor_nsmul {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {C : Cv K Ω}
    {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hπ : Mor k C T π) : ∀ n : ℕ, Mor k C T (n • π) := by
  intro n
  induction n with
  | zero => rw [zero_smul]; exact morphism_zero hT C
  | succ n ih => rw [succ_nsmul]; exact MorphismAddition.mor_add hT ih hπ

theorem mor_zsmul {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {C : Cv K Ω}
    {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hπ : Mor k C T π) (m : ℤ) : Mor k C T (m • π) := by
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · rw [natCast_zsmul]; exact mor_nsmul hT hπ n
  · rw [neg_smul, natCast_zsmul]; exact morphism_neg hT (mor_nsmul hT hπ n)

theorem thetaPullback_succ_nsmul_map (hKtd : Ktd) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hπ : Mor k C T π)
    {a : T.M} {D : C.Dv} (hK : HasThetaPullbackDatum C T π a D) : ∀ n : ℕ, HasThetaPullbackDatum C T ((n + 1) • π) a ((n + 1) • D) := by
  intro n
  induction n with
  | zero => simpa using hK
  | succ n ih =>
    obtain ⟨e, c, hc⟩ := ih
    obtain ⟨e', c', hc'⟩ := hK
    obtain ⟨e'', c'', hc'', -⟩ := hKtd p K k Ω hp hU C hC h T hT _ (mor_nsmul hT hπ (n + 1)) π hπ a _ _ e e' c c' hc hc'
    refine ⟨e'', c'', ?_⟩
    rw [succ_nsmul (n := n + 1), succ_nsmul (n := n + 1)]
    exact hc''

theorem kc_zsmul_of_ne_zero (hKtd : Ktd) (hneg : ThetaPullbackAlongNeg) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {C : Cv K Ω} (hC : C.IsCurveModel) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T}
    (hπ : Mor k C T π) {a : T.M} {D : C.Dv} (hK : HasThetaPullbackDatum C T π a D) (m : ℤ) (hm : m ≠ 0) :
    HasThetaPullbackDatum C T (m • π) a (m • D) := by
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
    rw [natCast_zsmul, natCast_zsmul]; exact thetaPullback_succ_nsmul_map hKtd hp hU hC hT hπ hK q
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
    rw [neg_smul, neg_smul, natCast_zsmul, natCast_zsmul]
    exact hneg p K k Ω hp hU C hC h T hT _ (mor_nsmul hT hπ (q + 1)) a _ (thetaPullback_succ_nsmul_map hKtd hp hU hC hT hπ hK q)

end PadicSections.G.MorphismMultiples
