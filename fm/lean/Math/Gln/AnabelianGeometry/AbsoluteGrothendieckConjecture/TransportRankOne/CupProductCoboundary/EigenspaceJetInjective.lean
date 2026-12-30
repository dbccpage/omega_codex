import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.CupProductCoboundary.EigensectionModule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.EigenspaceShifts.Statement

namespace AbsoluteGrothendieck.TransportRankOne.CupProductCoboundary
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.W71.Ch PowerSeries
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R : ℕ}
variable (β0 : (Fin h → ℤ_[p]) → CC) (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (δ : Fin R → PowerSeries CC)

theorem Th_eq_of_mem_KZ (x : CC) : ∀ w ∈ EigensectionsInKernelDelta p β0 T δ x, ∀ r, ThetaConnection T w r = (1 + C x * X) * w r := by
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

theorem dividedConnection_eq_smul_of_mem_KZ (x : CC) (w : Fin R → PowerSeries CC) (hw : w ∈ EigensectionsInKernelDelta p β0 T δ x) : dividedConnection T w = x • w :=
  dividedConnection_eq_smul_of_Th_eq T (Th_eq_of_mem_KZ β0 T δ x w hw)

theorem mem_KZ_of_dividedConnection_eq_smul (x : CC) (w : Fin R → PowerSeries CC) (hw : w ∈ kernelEigensectionModule β0 T δ) (hx : dividedConnection T w = x • w) :
    w ∈ EigensectionsInKernelDelta p β0 T δ x := by
  have hind := Module.End.eigenspaces_iSupIndep (dividedConnection T)
  have hle : ∀ y, EigensectionsInKernelDelta p β0 T δ y ≤ Module.End.eigenspace (dividedConnection T) y := fun y v hv =>
    Module.End.mem_eigenspace_iff.mpr (dividedConnection_eq_smul_of_mem_KZ β0 T δ y v hv)
  rw [kernelEigensectionModule, iSup_split_single _ x] at hw
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hw
  have hb2 : b ∈ ⨆ (y : CC) (_ : y ≠ x), Module.End.eigenspace (dividedConnection T) y :=
    iSup₂_mono (fun y _ => hle y) hb
  have hb1 : b ∈ Module.End.eigenspace (dividedConnection T) x := by
    rw [Module.End.mem_eigenspace_iff]
    have h1 := dividedConnection_eq_smul_of_mem_KZ β0 T δ x a ha
    rw [map_add, h1, smul_add] at hx
    exact add_left_cancel hx
  have : b = 0 := (Submodule.disjoint_def.mp (hind x)) b hb1 hb2
  rw [this, add_zero]
  exact ha

theorem finrank_jet_eigenspace_eq {d : ℕ} (hT : T.map constantCoeff * T.map constantCoeff = T.map constantCoeff)
    (Bm : Matrix (Fin R ⊕ Fin R) (Fin d) CC) (Pm : Matrix (Fin d) (Fin R ⊕ Fin R) CC)
    (hBP : ∀ u, isKernelOneJet δ u → Bm.mulVec (Pm.mulVec u) = u) (x : CC) :
    Module.finrank CC (AbsoluteGrothendieck.GaussFields.R1.evalEigenspace ((dividedConnection T).restrict (dividedConnection_mem_eigensectionModule β0 T δ))
      ((Pm.mulVecLin ∘ₗ oneJetMap T) ∘ₗ (kernelEigensectionModule β0 T δ).subtype) x) = Module.finrank CC (EigensectionsInKernelDelta p β0 T δ x) := by
  set f := Pm.mulVecLin ∘ₗ oneJetMap T with hf
  have hKN := KZ_le_eigensectionModule β0 T δ x
  have heq : AbsoluteGrothendieck.GaussFields.R1.evalEigenspace ((dividedConnection T).restrict (dividedConnection_mem_eigensectionModule β0 T δ)) (f ∘ₗ (kernelEigensectionModule β0 T δ).subtype) x =
      (EigensectionsInKernelDelta p β0 T δ x).map f := by
    ext u
    simp only [AbsoluteGrothendieck.GaussFields.R1.evalEigenspace, Submodule.mem_map, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero, LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w, mem_KZ_of_dividedConnection_eq_smul β0 T δ x w w.2 ?_, rfl⟩
      have := congrArg Subtype.val hw
      simpa [LinearMap.restrict_apply] using this
    · rintro ⟨w, hw, rfl⟩
      refine ⟨⟨w, hKN hw⟩, ?_, rfl⟩
      apply Subtype.ext
      simpa [LinearMap.restrict_apply] using dividedConnection_eq_smul_of_mem_KZ β0 T δ x w hw
  rw [heq, ← LinearMap.range_domRestrict]
  apply LinearMap.finrank_range_of_inj
  intro v1 v2 hv
  have hv' : f (v1 - v2 : EigensectionsInKernelDelta p β0 T δ x) = 0 := by
    simp only [Submodule.coe_sub, map_sub]
    simpa [sub_eq_zero] using hv
  have hmem : ((v1 - v2 : EigensectionsInKernelDelta p β0 T δ x) : Fin R → PowerSeries CC) ∈ kernelEigensectionModule β0 T δ := hKN (v1 - v2).2
  have hZ := N_Z β0 T δ _ hmem
  have hev : oneJetMap T ((v1 - v2 : EigensectionsInKernelDelta p β0 T δ x) : Fin R → PowerSeries CC) = 0 := by
    rw [← hBP _ hZ]
    have : Pm.mulVec (oneJetMap T ((v1 - v2 : EigensectionsInKernelDelta p β0 T δ x) : Fin R → PowerSeries CC)) = 0 := hv'
    rw [this, Matrix.mulVec_zero]
  have h0 := eigensection_eq_zero_of_oneJetMap_eq_zero T hT (Th_eq_of_mem_KZ β0 T δ x _ (v1 - v2).2) hev
  exact sub_eq_zero.mp (Subtype.ext_iff.mpr h0)

end
end AbsoluteGrothendieck.TransportRankOne.CupProductCoboundary
