import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.EquivariantFrame.FixedElement

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section A

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem hasThetaPullbackDatum_nsmul_map (hKtd : Ktd) (hKtf : Ktf) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) {C : Cv k Ω}
    (hC : C.IsCurveModel) {h : ℕ} {T : ThetaVarietyData k Ω} (hT : T.IsThetaVariety p k h) {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hM : Mor k C T π)
    (a : T.M) (D : C.Dv) (hK : HasThetaPullbackDatum C T π a D) (m : ℕ) : HasThetaPullbackDatum C T (fun V => m • π V) a (m • D) := by
  induction m with
  | zero =>
    simp only [zero_smul]
    exact hKtf p k k Ω hp hU C hC h T hT _ (morphism_zero hT C) a (Or.inr ⟨0, fun _ => rfl⟩)
  | succ m ih =>
    have hMm : Mor k C T (fun V => (m : ℤ) • π V) := IntegerMultipleMorphism.morphism_zsmul hT m hM
    obtain ⟨e, c, hv⟩ := ih
    obtain ⟨e', c', hv'⟩ := hK
    have hMm' : Mor k C T (fun V => m • π V) := by simpa using hMm
    obtain ⟨e'', c'', hv'', -⟩ := hKtd p k k Ω hp hU C hC h T hT _ hMm' π hM a _ D e e' c c' hv hv'
    have e1 : ((fun V => m • π V) + π) = fun V => (m + 1) • π V := by funext V; simp [succ_nsmul]
    rw [e1, ← succ_nsmul] at hv''
    exact ⟨e'', c'', hv''⟩

theorem hasThetaPullbackDatum_zsmul_map (hKtd : Ktd) (hKtf : Ktf) (hneg : ThetaPullbackAlongNeg) {p : ℕ} (hp : p.Prime)
    (hU : IsUniversalDomain p k k Ω) {C : Cv k Ω} (hC : C.IsCurveModel) {h : ℕ} {T : ThetaVarietyData k Ω} (hT : T.IsThetaVariety p k h)
    {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hM : Mor k C T π) (a : T.M) (D : C.Dv) (hK : HasThetaPullbackDatum C T π a D) (n : ℤ) :
    HasThetaPullbackDatum C T (fun V => n • π V) a (n • D) := by
  rcases n with m | m
  · have := hasThetaPullbackDatum_nsmul_map hKtd hKtf hp hU hC hT hM a D hK m
    simpa using this
  · have h1 := hasThetaPullbackDatum_nsmul_map hKtd hKtf hp hU hC hT hM a D hK (m + 1)
    have hM1 : Mor k C T (fun V => (m + 1) • π V) := by
      have := IntegerMultipleMorphism.morphism_zsmul hT ((m + 1 : ℕ) : ℤ) hM
      simp only [natCast_zsmul] at this
      exact this
    have h2 := hneg p k k Ω hp hU C hC h T hT _ hM1 a _ h1
    convert h2 using 1
    · funext V; simp [Int.negSucc_eq, add_smul]
    · simp [Int.negSucc_eq, add_smul]

theorem hasThetaPullbackDatum_sum_smul_map (hKtd : Ktd) (hKtf : Ktf) (hneg : ThetaPullbackAlongNeg) {p : ℕ} (hp : p.Prime)
    (hU : IsUniversalDomain p k k Ω) {C : Cv k Ω} (hC : C.IsCurveModel) {h : ℕ} {T : ThetaVarietyData k Ω} (hT : T.IsThetaVariety p k h) {ι : Type}
    (s : Finset ι) (n : ι → ℤ) (π : ι → C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (hM : ∀ x, Mor k C T (π x)) (a : T.M)
    (D : ι → C.Dv) (hK : ∀ x, HasThetaPullbackDatum C T (π x) a (D x)) :
    HasThetaPullbackDatum C T (fun V => ∑ x ∈ s, n x • π x V) a (∑ x ∈ s, n x • D x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact hKtf p k k Ω hp hU C hC h T hT _ (morphism_zero hT C) a (Or.inr ⟨0, fun _ => rfl⟩)
  | insert x s hx ih =>
    have hMs : Mor k C T (fun V => ∑ y ∈ s, n y • π y V) :=
      mor_finset_sum hT s _ (fun y => IntegerMultipleMorphism.morphism_zsmul hT (n y) (hM y))
    have hMx : Mor k C T (fun V => n x • π x V) := IntegerMultipleMorphism.morphism_zsmul hT (n x) (hM x)
    obtain ⟨e, c, hv⟩ := hasThetaPullbackDatum_zsmul_map hKtd hKtf hneg hp hU hC hT (hM x) a (D x) (hK x) (n x)
    obtain ⟨e', c', hv'⟩ := ih
    obtain ⟨e'', c'', hv'', -⟩ := hKtd p k k Ω hp hU C hC h T hT _ hMx _ hMs a _ _ e e' c c' hv hv'
    rw [Finset.sum_insert hx]
    have e1 : ((fun V => n x • π x V) + fun V => ∑ y ∈ s, n y • π y V) =
        fun V => ∑ y ∈ insert x s, n y • π y V := by
      funext V; simp [Finset.sum_insert hx]
    rw [e1] at hv''
    exact ⟨e'', c'', hv''⟩

end A

end PadicSections.G.Mv
