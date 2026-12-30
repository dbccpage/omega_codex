import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.EquivariantFrame.ThetaDivisorMorphismSums

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section A

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem hasThetaPullbackDatum_add_point (hKtc : Ktc) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) {C : Cv k Ω} (hC : C.IsCurveModel) {h : ℕ}
    {T : ThetaVarietyData k Ω} (hT : T.IsThetaVariety p k h) {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hM : Mor k C T π) {a a' : T.M} {D D' : C.Dv}
    (hK : HasThetaPullbackDatum C T π a D) (hK' : HasThetaPullbackDatum C T π a' D') : HasThetaPullbackDatum C T π (a + a') (D + D') := by
  obtain ⟨e, c, hv⟩ := hK
  obtain ⟨e', c', hv'⟩ := hK'
  obtain ⟨e'', hv''⟩ := hKtc p k k Ω hp hU C hC h T hT π hM a a' D D' e e' c c' hv hv'
  exact ⟨e'', _, hv''⟩

theorem hasThetaPullbackDatum_neg_point (hKta : Kta) (hKtb : Ktb) (hKtc : Ktc) (hKtf : Ktf) {p : ℕ} (hp : p.Prime)
    (hU : IsUniversalDomain p k k Ω) {C : Cv k Ω} (hC : C.IsCurveModel) {h : ℕ} {T : ThetaVarietyData k Ω} (hT : T.IsThetaVariety p k h)
    {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hM : Mor k C T π) {a : T.M} {D : C.Dv} (hK : HasThetaPullbackDatum C T π a D) :
    HasThetaPullbackDatum C T π (-a) (-D) := by
  obtain ⟨D'', -, e'', hv'', -⟩ := hKta p k k Ω hp hU C hC h T hT π hM (-a)
  have hK'' : HasThetaPullbackDatum C T π (-a) D'' := ⟨e'', hv''⟩
  have h0 := hasThetaPullbackDatum_add_point hKtc hp hU hC hT hM hK hK''
  rw [add_neg_cancel] at h0
  have hz : HasThetaPullbackDatum C T π 0 0 := hKtf p k k Ω hp hU C hC h T hT π hM 0 (Or.inl T.Λ.zero_mem)
  have hP := ((hKtb p k k Ω hp hU C hC h T hT π hM 0 _ h0).2 0).mp hz
  refine ((hKtb p k k Ω hp hU C hC h T hT π hM (-a) _ hK'').2 (-D)).mpr ?_
  simpa [sub_neg_eq_add, add_comm] using hP

theorem hasThetaPullbackDatum_sum_smul_point (hKta : Kta) (hKtb : Ktb) (hKtc : Ktc) (hKtf : Ktf) {p : ℕ} (hp : p.Prime)
    (hU : IsUniversalDomain p k k Ω) {C : Cv k Ω} (hC : C.IsCurveModel) {h : ℕ} {T : ThetaVarietyData k Ω} (hT : T.IsThetaVariety p k h)
    {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hM : Mor k C T π) {ι : Type} (s : Finset ι) (n : ι → ℤ) (a : ι → T.M)
    (D : ι → C.Dv) (hK : ∀ x, HasThetaPullbackDatum C T π (a x) (D x)) :
    HasThetaPullbackDatum C T π (∑ x ∈ s, n x • a x) (∑ x ∈ s, n x • D x) := by
  have hz : HasThetaPullbackDatum C T π 0 0 := hKtf p k k Ω hp hU C hC h T hT π hM 0 (Or.inl T.Λ.zero_mem)
  have hns : ∀ (m : ℕ) (b : T.M) (E : C.Dv), HasThetaPullbackDatum C T π b E → HasThetaPullbackDatum C T π (m • b) (m • E) := by
    intro m b E hb
    induction m with
    | zero => simpa using hz
    | succ m ih => rw [succ_nsmul, succ_nsmul]; exact hasThetaPullbackDatum_add_point hKtc hp hU hC hT hM ih hb
  have hzs : ∀ (m : ℤ) (b : T.M) (E : C.Dv), HasThetaPullbackDatum C T π b E → HasThetaPullbackDatum C T π (m • b) (m • E) := by
    intro m b E hb
    rcases m with m | m
    · simpa using hns m b E hb
    · have := hasThetaPullbackDatum_neg_point hKta hKtb hKtc hKtf hp hU hC hT hM (hns (m + 1) b E hb)
      simpa [Int.negSucc_eq, add_smul] using this
  induction s using Finset.induction_on with
  | empty => simpa using hz
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact hasThetaPullbackDatum_add_point hKtc hp hU hC hT hM (hzs (n x) (a x) (D x) (hK x)) ih

end A

end PadicSections.G.Mv
