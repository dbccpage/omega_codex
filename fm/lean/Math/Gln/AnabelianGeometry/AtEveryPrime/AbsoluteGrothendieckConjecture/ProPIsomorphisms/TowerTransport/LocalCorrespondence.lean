import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.TowerTransport.LocalCorrespondence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.IntermediateStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.TowerTransport.GroupCorrespondence

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.Tr
open AbsoluteGrothendieck.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X X' : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {A' : ArithAtEveryPrime X'} {σ : padicAbsGaloisGroup p} {φ : X.F ≃* X'.F}

theorem galoisMorphism_symm_atEveryPrime (h : IsOpenOuterEquivariant p σ A.ρ1 A'.ρ1 φ) : IsOpenOuterEquivariant p σ⁻¹ A'.ρ1 A.ρ1 φ.symm := by
  obtain ⟨U, hU, h1⟩ := h
  refine ⟨U.comap (MulAut.conj σ⁻¹).toMonoidHom, isOpen_comap_conj₂ _ hU, fun τ' τ ht he => ?_⟩
  have ht2 : σ⁻¹ * (τ' : padicAbsGaloisGroup p) * σ⁻¹⁻¹ ∈ U := ht
  obtain ⟨u, hu⟩ := h1 τ τ' (by rw [he]; exact ht2) (by rw [he]; group)
  refine ⟨(φ.symm u)⁻¹, fun y => φ.injective ?_⟩
  rw [map_mul, map_mul, hu, inv_inv, map_inv, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
    MulEquiv.apply_symm_apply]
  group

theorem hasLocalPartners_of_openOuterEquivariant_atEveryPrime (hI : CurveSurfaceGroup.Inn_Cut) (c1 : Continuous φ) (c2 : Continuous φ.symm)
    (h : IsOpenOuterEquivariant p σ A.ρ1 A'.ρ1 φ) : hasLocalPartnersAtEveryPrime A A' σ φ := by
  obtain ⟨U, hU, h1⟩ := h
  intro N hN
  let H : Subgroup (padicAbsGaloisGroup p) := U ⊓ (A.G1 ⊓ A'.G1.comap (MulAut.conj σ).toMonoidHom)
  have hH : IsOpen (H : Set (padicAbsGaloisGroup p)) := hU.inter (A.G1_open.inter (isOpen_comap_conj₂ σ A'.G1_open))
  let i1 : H →* A.G1 := H.subtype.codRestrict A.G1 fun τ => τ.2.2.1
  let i2 : H →* A'.G1 := ((MulAut.conj σ).toMonoidHom.comp H.subtype).codRestrict A'.G1 fun τ => τ.2.2.2
  have k1 : Continuous i1 := continuous_subtype_val.subtype_mk _
  have k2 : Continuous i2 :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  let ra : H →* MulAut X'.F := A'.ρ1.comp i2
  let rb : H →* MulAut X'.F := (MulAut.congr φ).toMonoidHom.comp (A.ρ1.comp i1)
  have ca : Continuous fun q : H × X'.F => ra q.1 q.2 :=
    A'.cont.comp ((k2.comp continuous_fst).prodMk continuous_snd)
  have cb : Continuous fun q : H × X'.F => rb q.1 q.2 :=
    c1.comp (A.cont.comp ((k1.comp continuous_fst).prodMk (c2.comp continuous_snd)))
  obtain ⟨W, hW, hW1⟩ := hI H X'.F ra rb N ca cb (fun τ => by
    obtain ⟨u, hu⟩ := h1 (i1 τ) (i2 τ) τ.2.1 rfl
    refine ⟨u, fun y => ?_⟩
    have k := hu (φ.symm y)
    rw [MulEquiv.apply_symm_apply] at k
    exact k) hN
  refine ⟨W.map H.subtype, hH.isOpenMap_subtype_val _ hW, fun e he => ?_⟩
  obtain ⟨τ, hτ, ht⟩ := he
  obtain ⟨u, hu, hu1⟩ := hW1 τ hτ
  have e1 : e.right = i1 τ := Subtype.ext ht.symm
  refine ⟨⟨φ e.left * u, i2 τ⟩, ⟨?_, fun y => ?_⟩, by simpa using hu⟩
  · rw [e1]; rfl
  · have k : φ (A.ρ1 (i1 τ) (φ.symm (φ y))) = u * A'.ρ1 (i2 τ) (φ y) * u⁻¹ := hu1 (φ y)
    rw [MulEquiv.symm_apply_apply] at k
    show _ = φ e.left * u * A'.ρ1 (i2 τ) (φ y) * (φ e.left * u)⁻¹
    rw [map_mul, map_mul, map_inv, e1, k]
    group

theorem towerTransportData_of_openOuterEquivariant_atEveryPrime (hI : CurveSurfaceGroup.Inn_Cut) (hZ : Zen_Cut_atEveryPrime p) (c1 : Continuous φ) (h : IsOpenOuterEquivariant p σ A.ρ1 A'.ρ1 φ) :
    towerTransportDataAtEveryPrime A A' σ φ := by
  have c2 : Continuous φ.symm := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := φ.toEquiv) c1
  exact ⟨c1, c2, fun f hf => (hZ X).2.1 ⊤ f isOpen_univ fun v _ => hf v,
    fun f hf => (hZ X').2.1 ⊤ f isOpen_univ fun v _ => hf v, hasLocalPartners_of_openOuterEquivariant_atEveryPrime hI c1 c2 h,
    hasLocalPartners_of_openOuterEquivariant_atEveryPrime hI c2 c1 (galoisMorphism_symm_atEveryPrime h)⟩

end

end AbsoluteGrothendieck.ProPCurveIsomorphisms.Tr
