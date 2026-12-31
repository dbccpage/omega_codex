import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.EquivariantFrame.EquivariantMorphism

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section A

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem exists_hasThetaPullbackDatum_not_mem_prin (hGv : GenericValuesStatement) (hXt : PlaceDivisorEleventhStatement) (hJR : CurveWithFormFifthStatement) (hOp : AlgebraicBaseChangeAuxiliaryA) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p k k Ω)
    {C C' : Cv k Ω} (hC : C.IsCurveModelWithThetaCharacteristic) (hC' : C'.IsCurveModelWithThetaCharacteristic) (Δ : CoordinateDerivation₂ C) {T : ThetaVarietyData k Ω} {Φ : C.Frm} {d : C.Dv → Ω}
    {η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ} {i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)} (hJ : C.IsJacobianData (k0 k k Ω) T Φ d η i)
    (hT : T.IsThetaVariety p k C.g) {G : Type} [Group G] [Fintype G] (ρ : G →* (C.F ≃ₐ[Ω] C.F))
    (ρ' : G →* (C'.F ≃ₐ[Ω] C'.F)) (hcard : ¬ p ∣ Fintype.card G) (hAu : ∀ g, ρ g ∈ RationalAutomorphisms k C) (ε : G → ℤ)
    (hOd : IsAdmissibleClassFunction p Δ ρ ε) (π : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (hπ : IsEquivariantCurveToJacobianMap C C' T i ρ ρ' (MonoidHom.id G) ε π) :
    ∃ (a : T.M) (e : ℕ) (D : C'.Dv), p ^ e • a ∈ T.Λ ∧ HasThetaPullbackDatum C' T π a D ∧ D ∉ B.Prin Ω C'.F := by
  obtain ⟨hMor, hinf, ⟨V₁, V₂, hne⟩, -, heps⟩ := hπ
  have hcl : IsAlgClosedFiniteTrdeg (k0 k k Ω) := PadicSections.G.SectionZeroSetInvariance.cl_k0 hU
  obtain ⟨P, hP⟩ := (hGv p k k Ω hp hU C' hC'.1 (k0 k k Ω)).1 hcl.2
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (π P)
  have hyP : π P = ZarhinThetaJacobians.cl T y := hy.symm
  have hfl : ∀ z : T.M, C.fl (i z : C.Dv) = T.fl z := fun z => (hJ.2.2.2.2.2.2.1 z).symm
  have hCo : IsPointFieldDivisorDatum k C P ρ ε (i y : C.Dv) := by
    refine ⟨(i y).2, ?_, ?_, ?_⟩
    · rw [hfl]; exact (hMor P y hyP).1
    · intro hle
      rw [hfl] at hle
      obtain ⟨lam, hlam, hFx⟩ := hT.o6b _ hcl y hle
      have hcl' : π P = ZarhinThetaJacobians.cl T (y + lam) := by
        rw [hyP]; apply QuotientAddGroup.eq.mpr; simpa using hlam
      apply hne
      suffices h : ∀ Q, π Q = π P by rw [h V₁, h V₂]
      intro Q
      obtain ⟨s₀, hs₀, -⟩ := exists_specialization_residues_mem_base hU
      obtain ⟨s, hs1, hs2⟩ := (hXt p k k Ω hp hU C' hC'.1 (k0 k k Ω) P le_rfl hP).1 s₀ Q hs₀
      have hsOv : s.IsSpecializationOver (k0 k k Ω) := fun c hc => hs1 c hc c (hs₀ c hc)
      obtain ⟨u, rd, rp, hR⟩ := hJR p k k Ω hp hU C' hC'.1 s hsOv
      have hrp := hs2 u rd rp hR
      have h3 := (hMor P (y + lam) hcl').2.2 s u rd rp hsOv hR
      rw [hrp, (hT.o6a _ hcl _ hFx).2 s hsOv] at h3
      rw [h3, hcl']
    · have h := heps P C'.inf y (fun g => DegreeZeroDivisorPushHom i (ka (ρ g)) y) (by rw [hinf, sub_zero, hyP])
        (fun g => degreeZeroDivisorPushHom_spec i _ y)
      have hΛ : (∑ g, ε g • DegreeZeroDivisorPushHom i (ka (ρ g)) y) - Fintype.card G • y ∈ T.Λ := by
        apply (QuotientAddGroup.eq_iff_sub_mem).1
        show ZarhinThetaJacobians.cl T _ = ZarhinThetaJacobians.cl T _
        rw [h]; exact (QuotientAddGroup.mk_nsmul _ _ _).symm
      have hpr := (hJ.2.2.2.2.1 _).mp hΛ
      have e : ((i ((∑ g, ε g • DegreeZeroDivisorPushHom i (ka (ρ g)) y) - Fintype.card G • y)) : C.Dv) =
          eX ρ ε (i y : C.Dv) - Fintype.card G • (i y : C.Dv) := by
        rw [map_sub, AddSubgroup.coe_sub, map_sum, AddSubgroup.val_finset_sum, map_nsmul, AddSubgroup.coe_nsmul]
        unfold eX
        congr 1
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [map_zsmul, AddSubgroup.coe_zsmul, degreeZeroDivisorPushHom_spec]
      rw [e] at hpr
      exact hpr
  exact hOp p k Ω hp hU C hC.1 Δ C' hC'.1 P hP G ρ ε hcard hAu hOd T Φ d η i hJ hT π (i y : C.Dv) (i y).2
    hMor (by simp [hyP]) hCo

end A

end PadicSections.G.Mv
