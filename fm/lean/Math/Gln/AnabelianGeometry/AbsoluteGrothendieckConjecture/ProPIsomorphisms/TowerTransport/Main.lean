import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.TowerTransport.WeightOneHomomorphisms

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.Tr
open AbsoluteGrothendieck.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X X' : Ctx p} {A : Arith X} {A' : Arith X'} {σ : padicAbsGaloisGroup p} {φ : X.F ≃* X'.F}
  {V : Subgroup X.F} {V' : Subgroup X'.F} {w : X.F → ℂ_[p]} {w' : X'.F → ℂ_[p]}
  (h : towerTransportData A A' σ φ) (T : Pre A) (hK : PreservesCuspClasses X.x X'.x φ)

theorem transportPretower_form_of_form (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (hr : transportCharacterRel σ φ V V' w w') (g : T.KK)
    (hg : T.IsFormOfHomomorphism V w g) : (transportPretower h T hK).IsFormOfHomomorphism V' w' g := by
  obtain ⟨m, c, P, hP, hw, hD⟩ := hg
  have hV' := transportCharacterRel_mem hr
  refine ⟨m, fun i => chi p σ * σ • c i, fun v' => P (φ.symm v'),
    fun i => isHom_comp_transport h.c2 (fun v' hv' => (hV' v').1 hv') _ (hP i), fun v' hv' => ?_, ?_⟩
  · rw [form_chi_mul_smul, ← hw _ ((hV' v').1 hv'), transportCharacterRel_val hr]
  · exact logFormPullbackAt_single_transport (KK' := (transportPretower h T hK).KK) (iF' := (transportPretower h T hK).iF) (iK' := (transportPretower h T hK).iK)
      hE hN σ (RingEquiv.refl T.KK) (transport_algebraMap h T hK) T.x (transportPretower h T hK).x (transport_coordinate h T hK).symm T.a
      (transportPretower h T hK).a (T.D ⊓ V) ((transportPretower h T hK).D ⊓ V') φ.symm
      (fun d hd => ⟨(mem_transport_geometricGroup h T hK d).1 hd.1, (hV' d).1 hd.2⟩) (fun d z => transport_act_symm h T hK d z) c _
      (fun i => rfl) P _ (fun d => rfl) g g rfl hD

theorem form_of_transportPretower_form (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (hr : transportCharacterRel σ φ V V' w w') (g : T.KK)
    (hg : (transportPretower h T hK).IsFormOfHomomorphism V' w' g) : T.IsFormOfHomomorphism V w g := by
  obtain ⟨m, c, P, hP, hw, hD⟩ := hg
  refine ⟨m, fun i => chi p σ⁻¹ * σ⁻¹ • c i, fun v => P (φ v),
    fun i => isHom_comp_transport h.c1 (fun v hv => (hr v).1.2 hv) _ (hP i), fun v hv => ?_, ?_⟩
  · rw [form_chi_mul_smul, ← hw _ ((hr v).1.2 hv), (hr v).2, chi_inv_mul_inv_smul_chi_mul_smul]
  · exact logFormPullbackAt_single_transport (KK := (transportPretower h T hK).KK) (KK' := T.KK) (iF := (transportPretower h T hK).iF)
      (iK := (transportPretower h T hK).iK) hE hN σ⁻¹ (RingEquiv.refl T.KK) (fun s => rfl) (transportPretower h T hK).x T.x
      (transport_coordinate h T hK) (transportPretower h T hK).a T.a ((transportPretower h T hK).D ⊓ V') (T.D ⊓ V) φ
      (fun d hd => ⟨(mem_transport_geometricGroup h T hK _).2 (by rw [MulEquiv.symm_apply_apply]; exact hd.1), (hr d).1.2 hd.2⟩)
      (fun d z => (transport_act_apply h T hK d z).symm) c _ (fun i => rfl) P _ (fun d => rfl) g g rfl hD

theorem transportPretower_tower (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (hT : T.Tower) : (transportPretower h T hK).Tower := by
  intro z
  obtain ⟨V, hV, hz⟩ := hT z
  let V' : Subgroup X'.F := V.comap φ.symm.toMonoidHom
  have hr : ∀ w : X.F → ℂ_[p], transportCharacterRel σ φ V V' w fun v' => chi p σ * σ • w (φ.symm v') :=
    fun w v => ⟨by
      show φ.symm (φ v) ∈ V ↔ v ∈ V
      rw [MulEquiv.symm_apply_apply], by
      show chi p σ * σ • w (φ.symm (φ v)) = _
      rw [MulEquiv.symm_apply_apply]⟩
  refine ⟨V', transportCharacterRel_open h (hr 0) hV, ?_⟩
  have hsub : ∀ g, g ∈ T.Frm V → g ∈ (transportPretower h T hK).Frm V' := fun g ⟨w, hw, hg⟩ =>
    ⟨_, weightOne_of_transportCharacterRel h (hr w) hV hw, transportPretower_form_of_form h T hK hE hN (hr w) g hg⟩
  have h1 : z ∈ Subfield.closure (Set.range (algebraMap (Qb p) T.KK) ∪
      {y | ∃ g ∈ T.Frm V, ∃ g' ∈ T.Frm V, y = g / g'}) := by
    rw [← IntermediateField.adjoin_toSubfield]; exact hz
  show z ∈ (IntermediateField.adjoin (Qb p) _).toSubfield
  rw [IntermediateField.adjoin_toSubfield]
  refine Subfield.closure_mono (K := T.KK) ?_ h1
  rintro y (⟨s, rfl⟩ | ⟨g, hg, g', hg', rfl⟩)
  · exact Or.inl ⟨σ s, (transport_algebraMap h T hK s).symm⟩
  · exact Or.inr ⟨g, hsub g hg, g', hsub g' hg', rfl⟩

theorem br_transportPretower (hT : T.Br) : (transportPretower h T hK).Br := by
  obtain ⟨O, d, hd, h1, h2⟩ := hT
  refine ⟨placeToTwisted T.toPre0 σ O, φ d, fun k => hd (φ.injective (k.trans (map_one _).symm)),
    (mem_transport_geometricGroup h T hK _).2 (by rw [MulEquiv.symm_apply_apply]; exact h1), fun z => (h2 z).trans ?_⟩
  exact iff_of_eq (congrArg (fun y => y ∈ O.1) (transport_act_apply h T hK d z).symm)

theorem tower_transport (h : In p) (hZ : Zen_Cut p) : TowerTransport p := by
  intro X X' A A' σ φ T hc hK hG
  have hD := towerTransportData_of_openOuterEquivariant h.inn hZ hc hG
  refine ⟨transportPretower hD T hK, (RingEquiv.refl T.KK : T.KK ≃+* (transportPretower hD T hK).KK), transport_algebraMap hD T hK,
    (transport_coordinate hD T hK).symm, fun e' => Iff.rfl, fun e e' he z => ?_, fun V V' w w' hV hr => ?_,
    transportPretower_tower hD T hK h.w.emb h.hyN, br_transportPretower hD T hK⟩
  · have k : partnerHom hD T.toPre0 e' = e := Subtype.ext (partnerHom_eq hD _ he)
    exact congrArg (fun x => T.act x z) k
  · exact ⟨weightOne_iff_of_transportCharacterRel hD hr hV,
      fun g => ⟨form_of_transportPretower_form hD T hK h.w.emb h.hyN hr g, transportPretower_form_of_form hD T hK h.w.emb h.hyN hr g⟩⟩

end
end AbsoluteGrothendieck.ProPCurveIsomorphisms.Tr
