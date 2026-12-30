import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.NormalisedGroupStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceGroups.UnitAutomorphism
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceGroups.BilinearCommutator
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceGroups.AbelianCoordinates
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ConstantsProjection

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SurfaceGroupOuterActions ProPGrothendieck.SurfaceGroupOuterActions.A
theorem universalFrameExists_holds : ProPGrothendieck.IR.UniversalFrameExists := by
  intro p _ Y
  have hl := padicCharacterCoordinates_holds
  have ml := similitudesLift_of_padicCharacterCoordinates hl
  have hP : ProP p Y.Q := fun U o _ => Y.pro ⟨U, o⟩
  have h := Y.sf
  obtain ⟨L, L1, -, L3, -⟩ := hl p Y.Q Y.g Y.a Y.b hP h
  let N : OpenSubgroup Y.Q :=
    { carrier := {q | ∀ i, (p : ℤ_[p]) ∣ (L i q).toAdd}
      one_mem' := fun i => by simp
      mul_mem' := fun a b i => by rw [map_mul, toAdd_mul]; exact dvd_add (a i) (b i)
      inv_mem' := fun a i => by rw [map_inv, toAdd_inv]; exact (a i).neg_right
      isOpen' := by
        simp only [Set.setOf_forall, ← PadicInt.norm_lt_one_iff_dvd]
        exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_toAdd.comp (L1 i).1).norm continuous_const }
  have he := endomorphismsEquicontinuous_of_proP hP h
  have := continuousMul_meM_of_equicontinuous he
  have := compactSpace_meM_of_equicontinuous he
  have : CompactSpace (similitudesTrivialModP p Y.a Y.b) := isCompact_iff_compactSpace.1 (isClosed_similitudesTrivialModP p Y.a Y.b).isCompact
  have c1 : Continuous fun e : similitudesTrivialModP p Y.a Y.b => e.1.1.1 := Units.continuous_val.comp (continuous_fst.comp continuous_subtype_val)
  have c2 : Continuous fun e : similitudesTrivialModP p Y.a Y.b => e.1.2 := continuous_snd.comp continuous_subtype_val
  have : TotallyDisconnectedSpace (similitudesTrivialModP p Y.a Y.b) :=
    ⟨isTotallyDisconnected_of_image (f := fun e : similitudesTrivialModP p Y.a Y.b => ((meF e.1.1.1 : Y.Q → Y.Q), e.1.2.1))
      ((isEmbedding_meF.continuous.comp c1).prodMk (Units.continuous_val.comp c2)).continuousOn
      (fun e f k => Subtype.ext (Prod.ext (Units.ext (endomorphism_coe_injective (congrArg Prod.fst k))) (Units.ext (congrArg Prod.snd k))))
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  let χ : similitudesTrivialModP p Y.a Y.b →* ℤ_[p]ˣ := (MonoidHom.snd _ _).comp (similitudesTrivialModP p Y.a Y.b).subtype
  refine ⟨{ Q := Y.Q, E := similitudesTrivialModP p Y.a Y.b, g := Y.g, a := Y.a, b := Y.b, j := ((MonoidHom.inl _ _).comp innerAutomorphismUnit).codRestrict _ (innerAutomorphismUnit_mem_similitudesTrivialModP p Y.a Y.b)
            κ := meK.comp ((MonoidHom.fst _ _).comp (similitudesTrivialModP p Y.a Y.b).subtype), G := χ.ker, χ := χ, odd := Y.odd, pro := hP, sf := h
            con := ⟨(continuous_innerAutomorphismUnit.prodMk continuous_const).subtype_mk _, c2, (continuous_meF_uncurry_of_equicontinuous he).comp (c1.prodMap continuous_id)⟩
            inn := fun e q => ⟨?_, rfl, rfl⟩, geo := ⟨inferInstance, isClosed_singleton.preimage c2, le_rfl, ?_⟩
            h2 := fun e => e.2.1, sm := fun e => e.2.2, op := ⟨1, fun u v h1 h2 => ?_⟩ },
          .refl _, N, fun e f r => ?_, fun k u ck hk h2 => ⟨⟨(unitOfContinuousMulAut k ck (Continuous.continuous_symm_of_equiv_compact_to_t2 (f := k.toEquiv) ck), u),
            (SurfaceActionWeightCriterion.h2_action_iff_forall_om_comp_eq_mul _ _ _ _).1 h2, fun l cl q => ?_⟩, rfl, fun q => rfl⟩⟩
  · refine Subtype.ext (Prod.ext (Units.ext (endomorphism_coe_injective (funext fun x => ?_))) ?_)
    · change meF e.1.1.1 q * x * (meF e.1.1.1 q)⁻¹ = meF e.1.1.1 (q * meF (e.1.1⁻¹).1 x * q⁻¹)
      rw [map_mul, map_mul, endomorphism_unit_apply_inv_apply, map_inv]
    · change 1 = e.1.2 * 1 * e.1.2⁻¹
      simp
  · choose e k using exists_meE_unit_eq_one_add_p_mul hl ml hP h
    refine Infinite.of_injective (fun n : ℕ => (⟨χ (e n), e n, rfl⟩ : χ.range)) fun n m r => ?_
    have r1 : (e n).1.2.1 = (e m).1.2.1 := congrArg (fun x : χ.range => x.1.1) r
    rw [k, k, Nat.cast_inj, add_right_inj] at r1
    exact Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos r1
  · obtain ⟨e, e1, e2⟩ := exists_similitude_lift hl ml hP h u v 1 (by simpa using h1) (by simpa only [pow_one] using h2)
    exact ⟨e, e1, e2⟩
  · have r1 : e.1.1 = f.1.1 := Units.ext (endomorphism_coe_injective (funext fun x => DFunLike.congr_fun r x))
    let o : Fin Y.g := ⟨0, by have := h.1; omega⟩
    have r2 : om p Y.a Y.b (L (.inl o)) (L (.inr o)) = 1 := by
      have a1 : ∀ i k, (L i (Y.a k)).toAdd = if i = .inl k then 1 else 0 := fun i k => (L1 i).2 (.inl k)
      have a2 : ∀ i k, (L i (Y.b k)).toAdd = if i = .inr k then 1 else 0 := fun i k => (L1 i).2 (.inr k)
      simp [om, a1, a2]
    have r3 := e.2.1 _ _ (L1 (.inl o)).1 (L1 (.inr o)).1
    rw [r1, f.2.1 _ _ (L1 _).1 (L1 _).1, r2, mul_one, mul_one] at r3
    exact Subtype.ext (Prod.ext r1 (Units.ext r3.symm))
  · change _ ∣ (l (k q / q)).toAdd
    rcases hk with hk | ⟨y, rfl⟩
    · have : (l (k q / q)).toAdd = -(l ((k q)⁻¹ * q)).toAdd := by
        simp only [map_div, map_mul, map_inv, toAdd_div, toAdd_mul, toAdd_inv]; ring
      rw [this, L3 l cl]
      exact (Finset.dvd_sum fun i _ => (hk q i).mul_right _).neg_right
    · simp
end ProPGrothendieck.IR
