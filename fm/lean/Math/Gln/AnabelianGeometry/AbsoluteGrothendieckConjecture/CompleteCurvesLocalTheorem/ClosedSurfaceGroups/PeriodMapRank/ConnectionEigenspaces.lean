import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.EigenvectorSum

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.CupProductCoboundary AbsoluteGrothendieck.W71.Ch PowerSeries
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {R : ℕ}
variable (Hp : (Fin R → PowerSeries CC) → Prop) (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (δ : Fin R → PowerSeries CC)

theorem theta_of_mem_kernelEigenSpan (x : CC) : ∀ w ∈ kernelEigenSpan Hp T δ x, ∀ r, ThetaConnection T w r = (1 + C x * X) * w r := by
  intro w hw
  induction hw using Submodule.span_induction with
  | mem w hw => exact hw.1.2
  | zero => intro r; simp [ThetaConnection]
  | add a b _ _ ha hb =>
    intro r
    have := congrFun ((thetaLinearMap₂ T).map_add a b) r
    simp only [thetaLinearMap₂, LinearMap.coe_mk, AddHom.coe_mk] at this
    rw [this, Pi.add_apply, Pi.add_apply, ha, hb, mul_add]
  | smul c a _ ha =>
    intro r
    have := congrFun ((thetaLinearMap₂ T).map_smul c a) r
    simp only [thetaLinearMap₂, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply] at this
    rw [this, Pi.smul_apply, Pi.smul_apply, ha, smul_eq_C_mul, smul_eq_C_mul]
    ring

theorem nabla_of_mem_kernelEigenSpan (x : CC) (w : Fin R → PowerSeries CC) (hw : w ∈ kernelEigenSpan Hp T δ x) : dividedConnection T w = x • w :=
  dividedConnection_eq_smul_of_Th_eq T (theta_of_mem_kernelEigenSpan Hp T δ x w hw)

theorem mem_kernelEigenSpan_of_nabla_eq_smul (x : CC) (w : Fin R → PowerSeries CC) (hw : w ∈ kernelEigenSum Hp T δ) (hx : dividedConnection T w = x • w) :
    w ∈ kernelEigenSpan Hp T δ x := by
  have hind := Module.End.eigenspaces_iSupIndep (dividedConnection T)
  have hle : ∀ y, kernelEigenSpan Hp T δ y ≤ Module.End.eigenspace (dividedConnection T) y := fun y v hv =>
    Module.End.mem_eigenspace_iff.mpr (nabla_of_mem_kernelEigenSpan Hp T δ y v hv)
  rw [kernelEigenSum, iSup_split_single _ x] at hw
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hw
  have hb2 : b ∈ ⨆ (y : CC) (_ : y ≠ x), Module.End.eigenspace (dividedConnection T) y :=
    iSup₂_mono (fun y _ => hle y) hb
  have hb1 : b ∈ Module.End.eigenspace (dividedConnection T) x := by
    rw [Module.End.mem_eigenspace_iff]
    have h1 := nabla_of_mem_kernelEigenSpan Hp T δ x a ha
    rw [map_add, h1, smul_add] at hx
    exact add_left_cancel hx
  have : b = 0 := (Submodule.disjoint_def.mp (hind x)) b hb1 hb2
  rw [this, add_zero]
  exact ha

theorem finrank_ev_part_eq_finrank_kernelEigenSpan {d : ℕ} (hT : T.map constantCoeff * T.map constantCoeff = T.map constantCoeff)
    (Bm : Matrix (Fin R ⊕ Fin R) (Fin d) CC) (Pm : Matrix (Fin d) (Fin R ⊕ Fin R) CC)
    (hBP : ∀ u, isKernelOneJet δ u → Bm.mulVec (Pm.mulVec u) = u) (x : CC) :
    Module.finrank CC (AbsoluteGrothendieck.GaussFields.R1.evalEigenspace ((dividedConnection T).restrict (nabla_mem_kernelEigenSum Hp T δ))
      ((Pm.mulVecLin ∘ₗ oneJetMap T) ∘ₗ (kernelEigenSum Hp T δ).subtype) x) = Module.finrank CC (kernelEigenSpan Hp T δ x) := by
  set f := Pm.mulVecLin ∘ₗ oneJetMap T with hf
  have hKN := kernelEigenSpan_le_kernelEigenSum Hp T δ x
  have heq : AbsoluteGrothendieck.GaussFields.R1.evalEigenspace ((dividedConnection T).restrict (nabla_mem_kernelEigenSum Hp T δ)) (f ∘ₗ (kernelEigenSum Hp T δ).subtype) x =
      (kernelEigenSpan Hp T δ x).map f := by
    ext u
    simp only [AbsoluteGrothendieck.GaussFields.R1.evalEigenspace, Submodule.mem_map, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero, LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w, mem_kernelEigenSpan_of_nabla_eq_smul Hp T δ x w w.2 ?_, rfl⟩
      have := congrArg Subtype.val hw
      simpa [LinearMap.restrict_apply] using this
    · rintro ⟨w, hw, rfl⟩
      refine ⟨⟨w, hKN hw⟩, ?_, rfl⟩
      apply Subtype.ext
      simpa [LinearMap.restrict_apply] using nabla_of_mem_kernelEigenSpan Hp T δ x w hw
  rw [heq, ← LinearMap.range_domRestrict]
  apply LinearMap.finrank_range_of_inj
  intro v1 v2 hv
  have hv' : f (v1 - v2 : kernelEigenSpan Hp T δ x) = 0 := by
    simp only [Submodule.coe_sub, map_sub]
    simpa [sub_eq_zero] using hv
  have hmem : ((v1 - v2 : kernelEigenSpan Hp T δ x) : Fin R → PowerSeries CC) ∈ kernelEigenSum Hp T δ := hKN (v1 - v2).2
  have hZ := ev_cycle_of_mem_kernelEigenSum Hp T δ _ hmem
  have hev : oneJetMap T ((v1 - v2 : kernelEigenSpan Hp T δ x) : Fin R → PowerSeries CC) = 0 := by
    rw [← hBP _ hZ]
    have : Pm.mulVec (oneJetMap T ((v1 - v2 : kernelEigenSpan Hp T δ x) : Fin R → PowerSeries CC)) = 0 := hv'
    rw [this, Matrix.mulVec_zero]
  have h0 := eigensection_eq_zero_of_oneJetMap_eq_zero T hT (theta_of_mem_kernelEigenSpan Hp T δ x _ (v1 - v2).2) hev
  exact sub_eq_zero.mp (Subtype.ext_iff.mpr h0)

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
