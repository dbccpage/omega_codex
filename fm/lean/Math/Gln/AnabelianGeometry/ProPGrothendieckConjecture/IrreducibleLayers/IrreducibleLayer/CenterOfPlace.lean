import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.UnramifiedQuotients
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.LiftingFiniteQuotients

noncomputable section
namespace ProPGrothendieck.IR.SingleIrreducibleLayer
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurveSurfaceGroup IntermediateField Cardinal ProPGrothendieck.MeasureValuedCocycles
open ProPGrothendieck.MarkedExtensions₂.M (IsInertiaMap)
theorem place_has_center {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (A : Set Ω) (O : ValuationSubring Ω) (a : IsPlaceTrivialOnConstants k O) (b : A ⊆ O)
    (c : ∀ z ∈ O, ∃ c : k, O.valuation (z - algebraMap k Ω c) < 1) : (∀ y : integralClosure (Algebra.adjoin k A) Ω, y.1 ∈ O) ∧
    ∃ m : Ideal (integralClosure (Algebra.adjoin k A) Ω), m.IsMaximal ∧ ∀ y, y ∈ m ↔ O.valuation y.1 < 1 := by
  have d : ∀ y : Algebra.adjoin k A, y.1 ∈ O := fun y => Algebra.adjoin_induction (p := fun y _ => y ∈ O) b (fun c => a.2 _ (isAlgebraic_algebraMap c))
    (fun _ _ _ _ => add_mem) (fun _ _ _ _ => mul_mem) y.2
  have e : ∀ y : integralClosure (Algebra.adjoin k A) Ω, y.1 ∈ O := fun y => by
    obtain ⟨w, h⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := Ω)).1 (IsIntegral.map_of_comp_eq ((algebraMap (Algebra.adjoin k A) Ω).codRestrict O d) (RingHom.id Ω) rfl y.2)
    exact (show w.1 = y.1 from h) ▸ w.2
  obtain ⟨m, h⟩ : ∃ m : Ideal (integralClosure (Algebra.adjoin k A) Ω), ∀ y, y ∈ m ↔ O.valuation y.1 < 1 :=
    ⟨(IsLocalRing.maximalIdeal O).comap ((algebraMap _ Ω).codRestrict O e), fun y => O.valuation_lt_one_iff ⟨_, e y⟩⟩
  refine ⟨e, m, Ideal.isMaximal_iff.2 ⟨by simp [h], fun J x l n o => ?_⟩, h⟩
  obtain ⟨u, q⟩ := c _ (e x)
  let i := (algebraMap _ (integralClosure (Algebra.adjoin k A) Ω)).comp (algebraMap k (Algebra.adjoin k A))
  have r : x - i u ∈ m := (h _).2 q
  have s : u ≠ 0 := fun z => n (by simpa [z] using r)
  have := J.mul_mem_left (i u⁻¹) (sub_mem o (l r))
  rwa [sub_sub_cancel, ← map_mul, inv_mul_cancel₀ s, map_one] at this
theorem fg_holds : CurveCaseImageFinitelyGenerated := by
  intro k Ω B _ _ _ _ _ _ F al A _ _ _ ρ hk hF ur p _ hd pp
  obtain ⟨x, hx⟩ := (trdeg_ne_zero_iff.1 (hd.trans_ne one_ne_zero)).transcendental
  have h3 := ((algebraicIndependent_unique_type_iff.2 hx : AlgebraicIndependent k fun _ : Unit => x).isTranscendenceBasis_of_trdeg_le_of_finite (by simp [hd])).algebraMap_comp (A := Ω)
  have ax : Algebra.IsAlgebraic k⟮x.1⟯ Ω := by
    have := h3.isAlgebraic_field
    rwa [show Set.range (algebraMap F Ω ∘ fun _ : Unit => x) = {x.1} from Set.range_const] at this
  obtain ⟨n, _, _, _, -⟩ := exists_genus_of_adjoin_finset x.1 (algebraicIndependent_unique_type_iff.1 h3.1) A F hF.symm x.2
  have : CharZero F := algebraRat.charZero _
  have : IsAlgClosure F Ω := ⟨inferInstance, al⟩
  obtain ⟨_, _⟩ := isGalois_and_compactSpace_of_isAlgClosed F Ω
  have am : ∀ a : A, a.1 ∈ F := fun a => hF.ge (subset_adjoin _ _ a.2)
  have fin := Set.finite_iUnion fun a : A => FunctionFieldAdelesRiemannRoch.finite_setOf_poles₂ (k := k) (⟨_, am a⟩ : F)
  obtain ⟨α, β, y, h⟩ := unramified_quotients_determined_by_generators k F Ω fin.toFinset hk
  let r := ρ.toMonoidHom.rangeRestrict
  have rc : Continuous r := ρ.continuous.subtype_mk _
  have ki : ∀ V O δ, V ∉ fin.toFinset → Ine V O δ → r δ = 1 := fun V O δ a b => by
    obtain ⟨c, d, e, f⟩ := Pl_Ie_residue_of_Ine x.1 ax b
    obtain ⟨i, m, j, l⟩ := place_has_center (A : Set Ω) O c (fun z o => e ⟨z, am ⟨z, o⟩⟩ (by_contra fun n => a (fin.mem_toFinset.2 (Set.mem_iUnion.2 ⟨⟨z, o⟩, n⟩)))) f
    exact Subtype.ext (ur m j δ fun u w q => (l _).2 (by rw [AddSubgroupClass.coe_sub, q]; exact d _ (i u)))
  let L := {l : ρ.toMonoidHom.range →* Multiplicative (ZMod p) // IsLocallyConstant l}
  have : Finite L := Finite.of_injective (fun l : L => (l.1.comp r ∘ α, l.1.comp r ∘ β, l.1.comp r ∘ y)) fun l m e => Subtype.ext
    ((MonoidHom.cancel_right ρ.toMonoidHom.rangeRestrict_surjective).1 ((h _ (m.1.comp r) (l.1.comp r) (m.2.comp_continuous rc) (l.2.comp_continuous rc)
      (fun V O δ a b => (congrArg m.1 (ki V O δ a b)).trans (map_one _)) fun V O δ a b => (congrArg l.1 (ki V O δ a b)).trans (map_one _)).2
        (congrArg (·.1) e) (congrArg (·.2.1) e) (congrArg (·.2.2) e)))
  obtain ⟨E, _, s⟩ := (krullTopology_mem_nhds_one_iff F Ω _).1 ((isOpen_iInter_of_finite fun l : L => (l.2.comp_continuous rc).isOpen_fiber 1).mem_nhds
    (Set.mem_iInter.2 fun l => (l.1.comp r).map_one))
  obtain ⟨z, hz⟩ := Field.exists_primitive_element F E
  have ez : E = F⟮z.1⟯ := by rw [← lift_adjoin_simple, hz, lift_top]
  refine ⟨z, fun D cl hD => le_antisymm (Subgroup.map_le_range _ _) fun b m => ?_⟩
  have : CompactSpace ρ.toMonoidHom.range := isCompact_iff_compactSpace.1 (isCompact_range ρ.continuous)
  have : Pf ρ.toMonoidHom.range := {}
  have dn := (CuspidalExtension.finite_quotients_auxiliary_lemma_holds p _ pp (D.map r)).1 fun l a c => MonoidHom.ext fun q => by
    obtain ⟨g, rfl⟩ := ρ.toMonoidHom.rangeRestrict_surjective q
    obtain ⟨d, o, e⟩ := hD g
    have f : d⁻¹ * g ∈ E.fixingSubgroup := by
      rw [← Subgroup.zpowers_le, ← le_iff_le, ez, adjoin_simple_le_iff]
      exact fun u => Subgroup.zpowers_le.2 (show d⁻¹ * g ∈ MulAction.stabilizer _ z.1 from (congrArg d.symm e.symm).trans (d.symm_apply_apply _)) u.2
    have t : l (r (d⁻¹ * g)) = 1 := Set.mem_iInter.1 (s f) ⟨l, a⟩
    rwa [map_mul, map_mul, c _ ⟨_, inv_mem o, rfl⟩, one_mul] at t
  obtain ⟨d, o, e⟩ := (cl.isCompact.image rc).isClosed.closure_eq.le (dn ⟨b, m⟩)
  exact ⟨d, o, congrArg Subtype.val e⟩
end ProPGrothendieck.IR.SingleIrreducibleLayer
