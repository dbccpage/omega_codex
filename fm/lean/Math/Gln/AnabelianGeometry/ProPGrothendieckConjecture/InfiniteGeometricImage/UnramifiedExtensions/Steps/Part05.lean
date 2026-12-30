import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.Statements.UnramifiedExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.Steps.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.Lemmas.Part06

noncomputable section
namespace ProPGrothendieck.SO.W
open IntermediateField ProPGrothendieck.IR
open Cardinal in
theorem field_condition_adjoin {K Ω : Type} [Field K] [CharZero K] [Field Ω] [CharZero Ω] [Algebra K Ω] (A : Finset Ω) (h : SingleIrreducibleLayer.IsFiniteOverPurelyTranscendental₂ K) : SingleIrreducibleLayer.IsFiniteOverPurelyTranscendental₂ (adjoin K (A : Set Ω)) := by
  obtain ⟨c, T, i, f⟩ := h
  refine ⟨(cardinalMk_adjoin_le K _).trans (max_le (max_le c (mk_le_aleph0.trans aleph0_le_continuum)) aleph0_le_continuum), ?_⟩
  have : Algebra.EssFiniteType K (adjoin K (A : Set Ω)) := essFiniteType_iff.2 ⟨A, rfl⟩
  generalize adjoin K (A : Set Ω) = L at *
  obtain ⟨S, le, b⟩ := exists_isTranscendenceBasis_superset (R := ℚ) (s := algebraMap K L '' T) ((algebraicIndependent_image (algebraMap K L).injective.injOn).1 (i.map' (f := IsScalarTower.toAlgHom ℚ K L) (algebraMap K L).injective))
  let _ := ((algebraMap (adjoin ℚ T) L).codRestrict (adjoin ℚ S) fun x => adjoin.mono _ _ _ le ((adjoin_map ℚ T (IsScalarTower.toAlgHom ℚ K L)).le ⟨x, x.2, rfl⟩)).toAlgebra
  have : IsScalarTower (adjoin ℚ T) (adjoin ℚ S) L := .of_algebraMap_eq fun _ => rfl
  have : Algebra.EssFiniteType (adjoin ℚ T) L := .comp _ K _
  have : Algebra.EssFiniteType (adjoin ℚ S) L := .of_comp (adjoin ℚ T) _ _
  have a := b.isAlgebraic_field
  rw [Subtype.range_coe] at a
  exact ⟨S, b.1, Algebra.finite_of_essFiniteType_of_isAlgebraic⟩
theorem curveHasNoInvariantForm_of (ab : SingleIrreducibleLayer.CharacterFiniteOrderOverAlgebraic) : CurveHasNoInvariantForm := by
  rintro p _ Y K Ω E _ _ _ _ _ _ _ _ _ _ j π κ pt ⟨jc, ji, -, -, πk, hκ⟩ ⟨F, _, _, _, M, θ, i, mc, ic, is, ik, iθ⟩ f cf ev
  have := mc.2.2.2.1
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have := isGalois_of_isAlgClosed_of_charZero M
  have n := Ge_normal₃ M
  have : T2Space (F ≃ₐ[M] F) := krullTopology_t2
  obtain ⟨V, v⟩ := exists_place_of_trdeg_eq_one mc.2.1
  obtain ⟨fi, hin⟩ := mem_inertia_of_geometric_fixes_place p mc v
  choose h hj using fun s : Ge M => πk.le (show π (i s.1) = 1 from AlgEquiv.ext fun y => θ.injective ((iθ _ y).trans ((mem_Ge_iff_fixes_algebraic _ _).1 s.2 _ ((Algebra.IsAlgebraic.isAlgebraic y).algHom θ))))
  let U : Subgroup (F ≃ₐ[M] F) := ⟨⟨⟨{g | ∀ y, f (κ (i g) y) = f y}, fun a b y => by rw [map_mul, map_mul, MulAut.mul_apply, a, b]⟩, by simp⟩, fun {g} a y => by rw [← a]; simp⟩
  have oU : IsOpen (U : Set (F ≃ₐ[M] F)) := U.isOpen_of_mem_nhds (g := 1) ((ic.tendsto' _ _ (map_one i)).eventually ev)
  have := U.quotient_finite_of_isOpen oU
  have := U.finiteIndex_of_finite_quotient
  have le : Ge M ≤ U := fun s m y => by
    rw [show κ (i s) y = h ⟨s, m⟩ * y * (h ⟨s, m⟩)⁻¹ from ji (by simp [hκ, hj]), map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  have cD : IsClosed (((valuationClosedSubgroup M V).1 ⊓ U : Subgroup _) : Set (F ≃ₐ[M] F)) := (valuationClosedSubgroup M V).isClosed'.inter (U.isClosed_of_isOpen oU)
  have hH : ∀ g, g ∈ (Ge M ⊔ (valuationClosedSubgroup M V).1) ⊓ U ↔ ∃ a ∈ Ge M, ∃ d ∈ (valuationClosedSubgroup M V).1 ⊓ U, a * d = g := fun g => ⟨fun o => by
    obtain ⟨a, x, d, y, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 o.1
    exact ⟨a, x, d, ⟨y, (U.mul_mem_cancel_left (le x)).1 o.2⟩, rfl⟩, by rintro ⟨a, x, d, y, rfl⟩; exact ⟨Subgroup.mul_mem_sup x y.1, mul_mem (le x) y.2⟩⟩
  obtain ⟨ψ, cψ, hψ⟩ := exists_character_extension_over_complement (isClosed_Ge M) cD hH (f.comp (.mk' h fun a b => ji (by simp [hj]))) (cf.comp ((jc.isClosedEmbedding ji).isInducing.continuous_iff.2
    ((ic.comp continuous_subtype_val).congr fun s => (hj s).symm))) (fun d m a => (congrArg f (ji (by simp [hκ, hj]))).trans (m.2 (h a))) fun a m => (congrArg f (ji ((hj a).trans
      ((ik.ge ⟨a, Subgroup.mem_sInf.2 fun W w => w.2.2.2 V v (Set.notMem_empty _) a (hin a m.1), rfl⟩ : i a.1 = 1).trans (map_one j).symm)))).trans (map_one f)
  let H : ClosedSubgroup (F ≃ₐ[M] F) := ⟨(Ge M ⊔ (valuationClosedSubgroup M V).1) ⊓ U, by
    have := (((isClosed_Ge M).isCompact.prod cD.isCompact).image continuous_mul).isClosed
    convert this using 1
    exact Set.ext fun g => (hH g).trans ⟨fun ⟨a, x, d, y, e⟩ => ⟨(a, d), ⟨x, y⟩, e⟩, fun ⟨z, a, b⟩ => ⟨_, a.1, _, a.2, b⟩⟩⟩
  have u := InfiniteGalois.fixingSubgroup_fixedField H
  have fd := (InfiniteGalois.isOpen_iff_finite _).1 (u.symm ▸ H.1.isOpen_of_isClosed_of_finiteIndex H.isClosed')
  generalize fixedField H.1 = L at u fd
  obtain ⟨A, rfl⟩ := mc.1
  have pL := (SingleIrreducibleLayer.closureStatement_holds _).2 (field_condition_adjoin A pt) L fd
  have : IsAlgClosure L F := ⟨inferInstance, inferInstance⟩
  obtain ⟨x, cx, hx⟩ := exists_continuous_hom_units_isOfFinOrder_imp p
  let r : (F ≃ₐ[L] F) →* _ := .mk' (·.restrictScalars (adjoin K (A : Set F))) fun _ _ => rfl
  let r' := r.codRestrict H.1 fun σ => u.le σ.commutes
  refine MonoidHom.ext fun y => hx _ ?_
  obtain ⟨s, e⟩ := is (j y)
  have m : s ∈ Ge (adjoin K (A : Set F)) := (mem_Ge_iff_fixes_algebraic _ _).2 fun z o => by
    let _ := θ.toRingHom.toAlgebra
    have : IsScalarTower K Ω F := .of_algebraMap_eq fun c => (θ.commutes c).symm
    obtain ⟨c, rfl⟩ := (o.tower_top Ω).isIntegral.mem_range_algebraMap_of_minpoly_splits (K := Ω) (IsAlgClosed.splits _)
    exact (iθ s c).symm.trans (by rw [e, show π (j y) = 1 from πk.ge ⟨y, rfl⟩]; rfl)
  have := ab p L F ⟨x.comp (ψ.comp r'), cx.comp (cψ.comp ((continuous_galois_monoidHom_of_apply_eq r fun _ _ => rfl).subtype_mk _))⟩ Y.odd pL.1 pL
    (.ofRingEquiv (f := s.toRingEquiv) (u.ge ⟨Subgroup.mem_sup_left m, le m⟩)) fun z o => (mem_Ge_iff_fixes_algebraic _ _).1 m z (o.tower_top K)
  refine Eq.mp (congrArg IsOfFinOrder (congrArg x ((hψ _ ⟨s, m⟩ ?_).trans (congrArg f (ji ((hj _).trans e)))))) this
  rfl
end ProPGrothendieck.SO.W
