import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierStableForms.MultiplicationByFunction
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GenericPowerRoots.Part05
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GenericPowerRoots.RootExistence
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part05

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section S

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem hasThetaPullbackDatum_of_sub_mem_lattice (hKtc : Ktc) (hKtf : Ktf) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω)
    (hC : C.IsCurveModel) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hπ : Mor k C T π)
    {a b : T.M} {D : C.Dv} (hK : HasThetaPullbackDatum C T π a D) (hab : b - a ∈ T.Λ) : HasThetaPullbackDatum C T π b D := by
  obtain ⟨e, c, hv⟩ := hK
  obtain ⟨e₂, c₂, hv₂⟩ := hKtf p K k Ω hp hU C hC h T hT π hπ (b - a) (Or.inl hab)
  obtain ⟨e₃, hv₃⟩ := hKtc p K k Ω hp hU C hC h T hT π hπ a (b - a) D 0 e e₂ c c₂ hv hv₂
  refine ⟨e₃, c * c₂, ?_⟩
  have e1 : a + (b - a) = b := by abel
  rw [e1, add_zero] at hv₃
  exact hv₃

theorem thetaPullback_neg (hKta : Kta) (hKtb : Ktb) (hKtc : Ktc) (hKtf : Ktf) (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
    {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hπ : Mor k C T π) {a : T.M} {D : C.Dv} (hK : HasThetaPullbackDatum C T π a D) :
    HasThetaPullbackDatum C T π (-a) (-D) := by
  obtain ⟨D'', -, e'', hv'', -⟩ := hKta p K k Ω hp hU C hC h T hT π hπ (-a)
  obtain ⟨c'', hc''⟩ := hv''
  obtain ⟨e, c, hv⟩ := hK
  obtain ⟨e₃, hv₃⟩ := hKtc p K k Ω hp hU C hC h T hT π hπ a (-a) D D'' e e'' c c'' hv hc''
  rw [add_neg_cancel] at hv₃
  have hK0 : HasThetaPullbackDatum C T π 0 (D + D'') := ⟨e₃, c * c'', hv₃⟩
  have hKf : HasThetaPullbackDatum C T π 0 0 := hKtf p K k Ω hp hU C hC h T hT π hπ 0 (Or.inl T.Λ.zero_mem)
  have hP : D + D'' - 0 ∈ B.Prin Ω C.F :=
    ((hKtb p K k Ω hp hU C hC h T hT π hπ 0 (D + D'') hK0).2 0).1 hKf
  refine ((hKtb p K k Ω hp hU C hC h T hT π hπ (-a) D'' ⟨e'', c'', hc''⟩).2 (-D)).2 ?_
  have e1 : D'' - -D = D + D'' - 0 := by abel
  rw [e1]
  exact hP

theorem hasThetaPullbackDatum_of_nsmul_morphism (hKta : Kta) (hKtb : Ktb) (hKtc : Ktc) (hKtd : Ktd) (hKtf : Ktf) (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
    {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hπ : Mor k C T π) (n : ℕ) (hn : 1 ≤ n) {a' : T.M} {D' : C.Dv}
    (hK : HasThetaPullbackDatum C T (fun V => n • π V) a' D') : HasThetaPullbackDatum C T π (n • a') D' := by
  obtain ⟨D₁, -, e₁, hv₁, -⟩ := hKta p K k Ω hp hU C hC h T hT π hπ (n • a')
  have hK₁ : HasThetaPullbackDatum C T π (n • a') D₁ := ⟨e₁, hv₁⟩
  have hK₂ : HasThetaPullbackDatum C T (fun V => n • π V) a' D₁ :=
    divisorClassAlongMultiple_of_parts hKta hKtb hKtc hKtd hKtf p K k Ω hp hU C hC h T hT π hπ n (n • a') a' D₁ hn hK₁
      (by rw [sub_self]; exact T.Λ.zero_mem)
  have hmor := morphismAlongMultiple_holds p K k Ω hp hU C hC h T hT π hπ n
  have hP := ((hKtb p K k Ω hp hU C hC h T hT _ hmor a' D₁ hK₂).2 D').1 hK
  exact ((hKtb p K k Ω hp hU C hC h T hT π hπ (n • a') D₁ hK₁).2 D').2 hP

theorem generic_point_neg {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {L : IntermediateField K Ω}
    {a : T.M} (ha : T.Gen h L a) : T.Gen h L (-a) := by
  have e : T.fl (-a) = T.fl a :=
    le_antisymm (PointFieldGenericSum.pointField_neg_le₂ hT a) (by simpa using PointFieldGenericSum.pointField_neg_le₂ hT (-a))
  unfold ThetaVarietyData.Gen at *
  rw [e]
  exact ha

theorem exists_algEquiv_isDivOf_conj_sub_of_kc (hKtb : Ktb) (hKtc : Ktc) (hKtf : Ktf) (hKtg : Ktg) (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
    {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hπ : Mor k C T π) {a a' : T.M} {D D' : C.Dv}
    (ha : T.Gen h (k0 K k Ω) a) (ha' : T.Gen h (k0 K k Ω) a') (hK : HasThetaPullbackDatum C T π a D)
    (hK' : HasThetaPullbackDatum C T π a' D') :
    ∃ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ k0 K k Ω, σ c = c) ∧ ∃ f : C.F, f ≠ 0 ∧
      B.IsDivOf Ω C.F f (C.gs σ D - D') := by
  have hCl := baseConstantField_isClosed hU
  obtain ⟨s, -, -, h3⟩ := (hT.o6d _ hCl a ha).2 a'
  obtain ⟨σ, hσ, hσa⟩ := h3 ha'
  have hKg := (hKtg p K k Ω hp hU C hC h T hT π hπ a D hK).1 σ hσ
  have hK'' : HasThetaPullbackDatum C T π (σ • a) D' := hasThetaPullbackDatum_of_sub_mem_lattice hKtc hKtf hp hU C hC hT hπ hK' hσa
  have hP := ((hKtb p K k Ω hp hU C hC h T hT π hπ (σ • a) (C.gs σ D) hKg).2 D').1 hK''
  obtain ⟨f, hf, hfD⟩ := hP
  exact ⟨σ, hσ, f, hf, hfD⟩

end S

end PadicSections.G.Mv
