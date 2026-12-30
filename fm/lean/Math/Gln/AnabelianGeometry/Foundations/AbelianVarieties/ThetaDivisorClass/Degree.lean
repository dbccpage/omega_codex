import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDivisorExistence.Statements
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.AdditivityInPointMain
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.TrivialDivisorMain
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDivisorClass.ReductionToDegree
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.RiemannRoch

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem hasThetaPullbackDatum_add (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (h : ℕ) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (hπ : Mor k C T π) {a a' : T.M} {D D' : C.Dv} (hK : HasThetaPullbackDatum C T π a D) (hK' : HasThetaPullbackDatum C T π a' D') :
    HasThetaPullbackDatum C T π (a + a') (D + D') := by
  obtain ⟨e, c, hc⟩ := hK
  obtain ⟨e', c', hc'⟩ := hK'
  obtain ⟨e'', he''⟩ := thetaPullback_add_holds p K k Ω hp hU C hC h T hT π hπ a a' D D' e e' c c' hc hc'
  exact ⟨e'', c * c', he''⟩

theorem hasThetaPullbackDatum_nsmul (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (h : ℕ) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (hπ : Mor k C T π) {a : T.M} {D : C.Dv} (hK : HasThetaPullbackDatum C T π a D) :
    ∀ n : ℕ, HasThetaPullbackDatum C T π (n • a) (n • D) := by
  intro n
  induction n with
  | zero =>
    simp only [zero_smul]
    exact thetaPullback_const p K k Ω hp hU C hC h T hT π hπ 0 (Or.inl T.Λ.zero_mem)
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul]
    exact hasThetaPullbackDatum_add p K k Ω hp hU C hC h T hT π hπ ih hK

theorem thetaPullbackDegreeClause_of_familyExists (hV : ThetaDivisorFamilyExists) : ThetaPullbackDegreeClause := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC h T hT π hπ a D hK
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  set d : ℤ := B.HDiv.deg D with hd
  set m : ℕ := p * d.natAbs + 1 with hm
  have hpm : ¬ p ∣ m := by
    intro hdv
    have h1 : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_right p _)).1 hdv
    exact hp.one_lt.ne' (Nat.dvd_one.1 h1)
  obtain ⟨Y, hY⟩ := (Products₂.dv p K k Ω hp hU h T hT m hpm).1 a
  obtain ⟨D', e', he'⟩ := hV p K k Ω hp hU C hC h T hT π hπ Y
  have hKY : HasThetaPullbackDatum C T π Y D' := ⟨e', he'⟩
  have hKm := hasThetaPullbackDatum_nsmul p K k Ω hp hU C hC h T hT π hπ hKY m
  have hl : a - m • Y ∈ T.Λ := by
    have := T.Λ.neg_mem hY
    simpa using this
  have hK0 := thetaPullback_const p K k Ω hp hU C hC h T hT π hπ (a - m • Y) (Or.inl hl)
  have hKa := hasThetaPullbackDatum_add p K k Ω hp hU C hC h T hT π hπ hKm hK0
  rw [add_sub_cancel, add_zero] at hKa
  have hP := sub_mem_prin_of_hasThetaPullbackDatum (thetaZeroPlacesFinite_of_hypotheses (placeDivisorEleventhStatement_of jR_holds) jR_holds genericValuesStatement_holds Products₂.s0a Products₂.s0b
    JacobianConstruction.j8L) p K k Ω hp hU C hC h T hT π hπ a D (m • D') hK hKa
  have h0 := PadicSections.V.principal_degree_zero_of_riemannRoch PadicSections.V.CBaseT_base PadicSections.K.riemannRoch_by_repartitions Ω C.F hF _ hP
  have h2 : B.degHom Ω C.F (D - m • D') = 0 := h0
  rw [map_sub, map_nsmul] at h2
  have h3 : d = (m : ℤ) * B.degHom Ω C.F D' := by
    have : B.degHom Ω C.F D = d := rfl
    rw [nsmul_eq_mul] at h2
    linarith
  by_contra hne
  have h4 : d.natAbs = m * (B.degHom Ω C.F D').natAbs := by
    rw [h3, Int.natAbs_mul, Int.natAbs_natCast]
  have h5 : (B.degHom Ω C.F D').natAbs ≠ 0 := by
    intro hz; rw [hz, mul_zero] at h4; exact hne (Int.natAbs_eq_zero.1 h4)
  have h6 : m ≤ d.natAbs := by
    rw [h4]; exact Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero h5)
  have h7 : d.natAbs < m := by
    rw [hm]; nlinarith [hp.two_le]
  omega

theorem thetaPullback_class_of_familyExists (hV : ThetaDivisorFamilyExists) : Ktb := thetaPullback_class_of_degree (thetaPullbackDegreeClause_of_familyExists hV)

end PadicSections.G.Mv
