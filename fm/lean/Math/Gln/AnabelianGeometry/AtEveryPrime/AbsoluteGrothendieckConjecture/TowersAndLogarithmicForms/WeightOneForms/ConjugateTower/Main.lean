import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.ConjugateTower.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.ConjugateTower.LinearForms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.ConjugateTower.Forms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.LogarithmicFormStatements

namespace AbsoluteGrothendieck.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem conjugatePretower_tower₃_atEveryPrime (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : PreAtEveryPrime A) (f : ArithSemidirectProduct₂AtEveryPrime A)
    (hT : T.Tower) : (conjugatePretower₃AtEveryPrime T f).Tower := by
  intro z
  obtain ⟨V, hV, hz⟩ := hT z
  let V' : Subgroup X.F := V.comap (omKAtEveryPrime A f).symm.toMonoidHom
  have hr : ∀ w : X.F → ℂ_[p], ConjugateCharacterRelAtEveryPrime A f V V' w fun v' => chi p (omSAtEveryPrime f) * omSAtEveryPrime f • w ((omKAtEveryPrime A f).symm v') :=
    fun w v => ⟨by
      show (omKAtEveryPrime A f).symm (omKAtEveryPrime A f v) ∈ V ↔ v ∈ V
      rw [MulEquiv.symm_apply_apply], by
      show chi p (omSAtEveryPrime f) * omSAtEveryPrime f • w ((omKAtEveryPrime A f).symm (omKAtEveryPrime A f v)) = _
      rw [MulEquiv.symm_apply_apply]⟩
  refine ⟨V', isOpen_of_conjugateCharacterRel₆_atEveryPrime A f V V' 0 _ (hr 0) hV, ?_⟩
  have hsub : ∀ g, g ∈ T.Frm V → g ∈ (conjugatePretower₃AtEveryPrime T f).Frm V' := fun g ⟨w, hw, hg⟩ =>
    ⟨_, (weightOne_iff_of_conjugateCharacterRel_atEveryPrime A f V V' w _ (hr w) hV).2 hw, conjugatePretower_form_of_form_atEveryPrime T f hE hN V V' w _ (hr w) g hg⟩
  have h1 : z ∈ Subfield.closure (Set.range (algebraMap (Qb p) T.KK) ∪
      {y | ∃ g ∈ T.Frm V, ∃ g' ∈ T.Frm V, y = g / g'}) := by
    rw [← IntermediateField.adjoin_toSubfield]; exact hz
  show z ∈ (IntermediateField.adjoin (Qb p) _).toSubfield
  rw [IntermediateField.adjoin_toSubfield]
  refine Subfield.closure_mono (K := T.KK) ?_ h1
  rintro y (⟨s, rfl⟩ | ⟨g, hg, g', hg', rfl⟩)
  · left
    refine ⟨omSAtEveryPrime f s, ?_⟩
    show algebraMap (Qb p) T.KK ((omSAtEveryPrime f)⁻¹ (omSAtEveryPrime f s)) = _
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  · right
    exact ⟨g, hsub g hg, g', hsub g' hg', rfl⟩

theorem conjugatePretower_branched_atEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : PreAtEveryPrime A) (f : ArithSemidirectProduct₂AtEveryPrime A) (hT : T.Br) : (conjugatePretower₃AtEveryPrime T f).Br := by
  obtain ⟨O, d, hd, h1, h2⟩ := hT
  refine ⟨placeToConjugateAtEveryPrime T f O, omKAtEveryPrime A f d, fun h => hd ((omKAtEveryPrime A f).injective (h.trans (map_one _).symm)),
    (mem_conjBarePretower_geometric_iff_atEveryPrime T f _).2 (by rw [MulEquiv.symm_apply_apply]; exact h1), fun z => (h2 z).trans ?_⟩
  exact iff_of_eq (congrArg (fun y => y ∈ O.1) ((conjugatePretower_geometricAction_atEveryPrime T f (omKAtEveryPrime A f d) z).trans
    (congrArg (fun y => T.a y z) (MulEquiv.symm_apply_apply (omKAtEveryPrime A f) d))).symm)

theorem conj_main_atEveryPrime (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) : ConjugationStatementAtEveryPrime p := by
  intro X A T f
  refine ⟨conjugatePretower₃AtEveryPrime T f, (RingEquiv.refl T.KK : T.KK ≃+* (conjugatePretower₃AtEveryPrime T f).KK), fun s => ?_, (conjugatePretower_coordinate₃_atEveryPrime T f).symm,
    fun e => ?_, fun e e' he z => ?_, fun V V' w w' hV hrel => ?_, conjugatePretower_tower₃_atEveryPrime hE hN T f, conjugatePretower_branched_atEveryPrime T f⟩
  · show _ = algebraMap (Qb p) T.KK ((omSAtEveryPrime f)⁻¹ (omSAtEveryPrime f s))
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]; rfl
  · show f * e * f⁻¹ ∈ omEAtEveryPrime T.toPre0AtEveryPrime f ↔ _
    rw [mem_conjSubgroup_iff₃_atEveryPrime, show f⁻¹ * (f * e * f⁻¹) * f = e by group]
  · have h1 := conjSubgroupEquiv_symm_atEveryPrime T.toPre0AtEveryPrime f e'
    have h2 : f⁻¹ * (e' : ArithSemidirectProduct₂AtEveryPrime A) * f = e := by rw [he]; group
    have k : (conjSubgroupEquivAtEveryPrime T.toPre0AtEveryPrime f).symm e' = e := Subtype.ext (h1.trans h2)
    exact congrArg (fun x => T.act x z) k
  · have hr : ConjugateCharacterRelAtEveryPrime A f V V' w w' := fun v => hrel v (omKAtEveryPrime A f v) (conj_inl_eq_inl_kernelConj_atEveryPrime A f v).symm
    exact ⟨isOpen_of_conjugateCharacterRel₆_atEveryPrime A f V V' w w' hr hV, weightOne_iff_of_conjugateCharacterRel_atEveryPrime A f V V' w w' hr hV,
      fun g => ⟨form_of_conjugatePretower_form_atEveryPrime T f hE hN V V' w w' hr g, conjugatePretower_form_of_form_atEveryPrime T f hE hN V V' w w' hr g⟩⟩

end

end AbsoluteGrothendieck.CrossedProductTowers.OM
