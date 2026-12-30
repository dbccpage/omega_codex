import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.TowerTransport.WeightOneHomomorphisms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.ConjugateTower.Places
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.TowerTransport.TransportedTower

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.Tr
open AbsoluteGrothendieck.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X X' : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {A' : ArithAtEveryPrime X'} {σ : padicAbsGaloisGroup p} {φ : X.F ≃* X'.F}

def transportCharacterRelAtEveryPrime (σ : padicAbsGaloisGroup p) (φ : X.F ≃* X'.F) (V : Subgroup X.F) (V' : Subgroup X'.F) (w : X.F → ℂ_[p])
    (w' : X'.F → ℂ_[p]) : Prop := ∀ v, (φ v ∈ V' ↔ v ∈ V) ∧ w' (φ v) = chi p σ * σ • w v
variable {V : Subgroup X.F} {V' : Subgroup X'.F} {w : X.F → ℂ_[p]} {w' : X'.F → ℂ_[p]}

theorem transportCharacterRel_mem_atEveryPrime (hr : transportCharacterRelAtEveryPrime σ φ V V' w w') (v : X'.F) : v ∈ V' ↔ φ.symm v ∈ V := by
  rw [← (hr _).1, MulEquiv.apply_symm_apply]

theorem transportCharacterRel_val_atEveryPrime (hr : transportCharacterRelAtEveryPrime σ φ V V' w w') (v : X'.F) : w' v = chi p σ * σ • w (φ.symm v) := by
  rw [← (hr _).2, MulEquiv.apply_symm_apply]

theorem transportCharacterRel_symm_atEveryPrime (hr : transportCharacterRelAtEveryPrime σ φ V V' w w') : transportCharacterRelAtEveryPrime σ⁻¹ φ.symm V' V w' w := fun v =>
  ⟨(transportCharacterRel_mem_atEveryPrime hr v).symm, by rw [transportCharacterRel_val_atEveryPrime hr v, chi_inv_mul_inv_smul_chi_mul_smul]⟩

theorem transportCharacterRel_open_atEveryPrime (h : towerTransportDataAtEveryPrime A A' σ φ) (hr : transportCharacterRelAtEveryPrime σ φ V V' w w') (hV : IsOpen (V : Set X.F)) :
    IsOpen (V' : Set X'.F) := by
  have e : (V' : Set X'.F) = φ.symm ⁻¹' (V : Set X.F) := Set.ext (transportCharacterRel_mem_atEveryPrime hr)
  rw [e]
  exact hV.preimage h.c2

theorem weightOne_of_transportCharacterRel_atEveryPrime (h : towerTransportDataAtEveryPrime A A' σ φ) (hr : transportCharacterRelAtEveryPrime σ φ V V' w w') (hVo : IsOpen (V : Set X.F))
    (hw : w ∈ WeightOneHomomorphismsAtEveryPrime A V) : w' ∈ WeightOneHomomorphismsAtEveryPrime A' V' := by
  have hV' := transportCharacterRel_mem_atEveryPrime hr
  have hw' := transportCharacterRel_val_atEveryPrime hr
  obtain ⟨hc, ha, U, hU, hU1⟩ := hw
  refine ⟨?_, fun v1 h1 v2 h2 => ?_, ?_⟩
  · have hg : Continuous fun y : ℂ_[p] => chi p σ * σ • y := continuous_const.mul (galoisExtendCompletion_continuous σ)
    refine ContinuousOn.congr (f := fun v' => chi p σ * σ • w (φ.symm v')) ?_ fun v' _ => hw' v'
    exact hg.comp_continuousOn (hc.comp h.c2.continuousOn fun v' hv' => (hV' v').1 hv')
  · rw [hw', hw', hw', map_mul, ha _ ((hV' _).1 h1) _ ((hV' _).1 h2), absGalois_smul_add, mul_add]
  · obtain ⟨W, hW, hW1⟩ := h.l2 V hVo
    refine ⟨W ⊓ U.comap (MulAut.conj σ⁻¹).toMonoidHom, hW.inter (isOpen_comap_conj₂ _ hU), fun u hu v' hv' => ?_⟩
    obtain ⟨e, k1, k2⟩ := hW1 ⟨1, u⟩ hu.1
    have hj : e.left ∈ V := by simpa using k2
    have e2 : ((e.right : A.G1) : padicAbsGaloisGroup p) = σ⁻¹ * u * σ := k1.1.trans (by rw [inv_inv])
    have hu0 : ((e.right : A.G1) : padicAbsGaloisGroup p) ∈ U := by rw [k1.1]; exact hu.2
    obtain ⟨k3, k4⟩ := hU1 _ hu0 _ ((hV' v').1 hv')
    have key : φ.symm (A'.ρ1 u v') = e.left * A.ρ1 e.right (φ.symm v') * e.left⁻¹ := by
      rw [← k1.2 v']; simp
    refine ⟨?_, ?_⟩
    · rw [hV', key]; exact V.mul_mem (V.mul_mem hj k3) (V.inv_mem hj)
    · rw [hw', key, additive_conj_eq₃_atEveryPrime V w ha _ _ hj k3, k4, hw', absGalois_smul_mul, absGalois_smul_chi, absGalois_smul_smul,
        absGalois_smul_mul, absGalois_smul_chi, absGalois_smul_smul, e2, chi_inv_mul_mul_conj,
        show σ * (σ⁻¹ * (u : padicAbsGaloisGroup p) * σ) = u * σ by group]
      ring

theorem weightOne_iff_of_transportCharacterRel_atEveryPrime (h : towerTransportDataAtEveryPrime A A' σ φ) (hr : transportCharacterRelAtEveryPrime σ φ V V' w w') (hV : IsOpen (V : Set X.F)) :
    w' ∈ WeightOneHomomorphismsAtEveryPrime A' V' ↔ w ∈ WeightOneHomomorphismsAtEveryPrime A V :=
  ⟨weightOne_of_transportCharacterRel_atEveryPrime (towerTransportData_symm_atEveryPrime h) (transportCharacterRel_symm_atEveryPrime hr) (transportCharacterRel_open_atEveryPrime h hr hV), weightOne_of_transportCharacterRel_atEveryPrime h hr hV⟩

theorem isHom_comp_transport_atEveryPrime (c : Continuous φ) (hV : ∀ v, v ∈ V → φ v ∈ V') (l : X'.F → ℤ_[p])
    (hl : IsHom p V' l) : IsHom p V fun v => l (φ v) :=
  ⟨hl.1.comp c.continuousOn hV, fun x hx y hy => by
    simp only [map_mul]; exact hl.2 _ (hV x hx) _ (hV y hy)⟩
variable (h : towerTransportDataAtEveryPrime A A' σ φ) (T : PreAtEveryPrime A) (hK : PreservesCuspClasses X.x X'.x φ)

theorem transport_coordinate_atEveryPrime : ((transportPretowerAtEveryPrime h T hK).x : T.KK) = T.x := by
  show algebraMap (RatFunc (Qb p)) T.KK (ratFuncCoeffAutomorphism _ RatFunc.X) = _
  rw [ratFuncCoeffAutomorphism_X]
  rfl

theorem mem_transport_geometricGroup_atEveryPrime (d : X'.F) : d ∈ (transportPretowerAtEveryPrime h T hK).D ↔ φ.symm d ∈ T.D := inl_mem_partnerSubgroup_iff₂_atEveryPrime h T.toPre0AtEveryPrime d

theorem transport_act_symm_atEveryPrime (d : X'.F) (z : T.KK) : (transportPretowerAtEveryPrime h T hK).a d z = T.a (φ.symm d) z := by
  by_cases k : SemidirectProduct.inl d ∈ partnerSubgroupAtEveryPrime h T.toPre0AtEveryPrime
  · have k' := (inl_mem_partnerSubgroup_iff₂_atEveryPrime h T.toPre0AtEveryPrime d).1 k
    have e1 : partnerHomAtEveryPrime h T.toPre0AtEveryPrime ⟨_, k⟩ = ⟨_, k'⟩ := Subtype.ext (partnerHom_eq_atEveryPrime h _ (rel_inl_symm_atEveryPrime d))
    exact (geometricAction_of_mem_atEveryPrime (T := transportBarePretowerAtEveryPrime h T.toPre0AtEveryPrime) k z).trans
      ((congrArg (fun e : T.E => T.act e z) e1).trans (geometricAction_of_mem_atEveryPrime k' z).symm)
  · exact (geometricAction_of_notMem_atEveryPrime (T := transportBarePretowerAtEveryPrime h T.toPre0AtEveryPrime) k z).trans
      (geometricAction_of_notMem_atEveryPrime (fun k' => k ((inl_mem_partnerSubgroup_iff₂_atEveryPrime h T.toPre0AtEveryPrime d).2 k')) z).symm

theorem transport_act_apply_atEveryPrime (d : X.F) (z : T.KK) : (transportPretowerAtEveryPrime h T hK).a (φ d) z = T.a d z :=
  (transport_act_symm_atEveryPrime h T hK (φ d) z).trans (congrArg (fun y => T.a y z) (MulEquiv.symm_apply_apply φ d))

theorem transport_algebraMap_atEveryPrime (s : Qb p) : algebraMap (Qb p) T.KK s = algebraMap (Qb p) (transportPretowerAtEveryPrime h T hK).KK (σ s) := by
  show _ = algebraMap (Qb p) T.KK (σ⁻¹ (σ s))
  rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

end

end AbsoluteGrothendieck.ProPCurveIsomorphisms.Tr
