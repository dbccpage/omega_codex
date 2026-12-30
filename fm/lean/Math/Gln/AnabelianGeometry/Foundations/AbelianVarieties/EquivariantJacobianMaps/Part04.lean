import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EquivariantJacobianMaps.Part03
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Annihilator.ZeroSetInvariance
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaTensorBasis.ChangeOfDivisor
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.SpecializationExists

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem curveMapPoints_of_hypotheses (hGv : GenericValuesStatement) (hXt : PlaceDivisorEleventhStatement) (hJR : CurveWithFormFifthStatement) : CurveMapPoints := by
  intro p k Ω _ _ _ hp hU C C' hC hC' T Φ d η i hJ hT G G' _ _ _ ρ ρ' φ hAu hAu' ε π hπ
  obtain ⟨hMor, hinf, ⟨V₁, V₂, hne⟩, heqv, heps⟩ := hπ
  have hcl : IsAlgClosedFiniteTrdeg (k0 k k Ω) := PadicSections.G.SectionZeroSetInvariance.cl_k0 hU
  obtain ⟨P, hP⟩ := (hGv p k k Ω hp hU C' hC'.1 (k0 k k Ω)).1 hcl.2
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (π P)
  have hyP : π P = ZarhinThetaJacobians.cl T y := hy.symm
  have hfl : ∀ z : T.M, C.fl (i z : C.Dv) = T.fl z := fun z => (hJ.2.2.2.2.2.2.1 z).symm
  refine ⟨P, (i y : C.Dv), hP, ⟨(i y).2, ?_, ?_, ?_⟩, ?_⟩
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
  · intro g σ hσ hgp
    set γ' := ρ' (φ g)
    obtain ⟨y₀, hy₀⟩ := QuotientAddGroup.mk_surjective (π (B.HPlace.push (ka γ') C'.inf))
    have h1 : π (C'.gp σ P) = ZarhinThetaJacobians.cl T (σ • y) := (hMor P y hyP).2.1 σ hσ
    have h2 := heqv g P C'.inf y (DegreeZeroDivisorPushHom i (ka (ρ g)) y) (by rw [hinf, sub_zero, hyP])
      (degreeZeroDivisorPushHom_spec i _ y)
    have hgp' : C'.gp σ P = B.HPlace.push (ka γ') P := hgp
    have hz : ZarhinThetaJacobians.cl T (σ • y - DegreeZeroDivisorPushHom i (ka (ρ g)) y) = ZarhinThetaJacobians.cl T y₀ := by
      show _ = (QuotientAddGroup.mk y₀ : ZarhinThetaJacobians.ThetaQuotientGroup T)
      rw [hy₀]
      show (QuotientAddGroup.mk (σ • y - DegreeZeroDivisorPushHom i (ka (ρ g)) y) : ZarhinThetaJacobians.ThetaQuotientGroup T) = _
      rw [QuotientAddGroup.mk_sub]
      show ZarhinThetaJacobians.cl T (σ • y) - ZarhinThetaJacobians.cl T (DegreeZeroDivisorPushHom i (ka (ρ g)) y) = _
      rw [← h1, ← h2, hgp']
      abel
    have hrel : (σ • y - DegreeZeroDivisorPushHom i (ka (ρ g)) y) - y₀ ∈ T.Λ := (QuotientAddGroup.eq_iff_sub_mem).1 hz
    have e : C.gs σ (i y : C.Dv) - B.HDiv.push (ka (ρ g)) (i y : C.Dv) =
        (i (σ • y - DegreeZeroDivisorPushHom i (ka (ρ g)) y) : C.Dv) := by
      rw [map_sub, AddSubgroup.coe_sub, hJ.2.2.2.2.2.1 σ y, degreeZeroDivisorPushHom_spec]
    show C.fl (C.gs σ (i y : C.Dv) - B.HDiv.push (ka (ρ g)) (i y : C.Dv)) ≤ k0 k k Ω
    rw [e, hfl]
    have hk0 : k0 k k Ω = ⊥ := by
      ext x; simp [k0, IntermediateField.mem_bot, AlgHom.mem_fieldRange]
    have hPt : C'.IsRationalPointOver (k0 k k Ω) C'.inf := by rw [hk0]; exact hC'.1.2.2.2.2.2.2.2.1
    refine (fl_le_of_sub_mem_lattice hT _ _ hrel).trans ?_
    refine ((hMor _ y₀ hy₀.symm).1).trans ?_
    exact (pointField_place_push_le γ' (hAu' _) C'.inf).trans (ThetaDataNormalization.pointField_le_constants hPt)

end PadicSections.G.Mv
