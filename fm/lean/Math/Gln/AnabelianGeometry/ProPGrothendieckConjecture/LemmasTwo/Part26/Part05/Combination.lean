import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part13.Lemmas.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part28

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1
open ProPGrothendieck.CurveTowers
theorem forallProPQuotientExtension_of_ramifiedLayers (sq : CenterlessWithSurfaceGroupLayers) (pc : ProPQuotientCocyclesPass) (fb : EnoughRamifiedLayers) (ci : TailsGiveRigidCharacters₂) (ey : RamifiedLayerConclusion) (C : ℕ → ℕ → Prop) (ob : ForallGroupOfCompleteCurve fun p _ g _ _ _ _ _ _ _ M h => C p g → ∀ v, HasGoodReductionAt₂ M v → RamifiedLayersHaveCharacters h g v) : ForallProPQuotientExtension fun p g _ f m c _ => C p g → f → m → c := by
  rintro p _ g Ω P _ _ _ _ _ _ _ _ _ M h p2 gn mc K κ E _ _ _ _ _ _ _ _ _ ι j π jc ji πc πs πk lo E' _ _ _ _ φ π' φc φs φk φπ hC ⟨v, gv⟩ mt
  obtain ⟨a, b, sf⟩ := (sq p g Ω P M h p2 gn mc).2 ⊤ p Fact.out
  have : CompactSpace (⊤ : OpenSubgroup P).toSubgroup := isCompact_iff_compactSpace.1 (⊤ : OpenSubgroup P).isClosed.isCompact
  obtain ⟨Y, r, -, rc, rs, rk, -⟩ := pc p _ _ a b p2 sf
  let q : P →* Y.Q := r.comp ((MonoidHom.id P).codRestrict _ fun _ => trivial)
  have qc : Continuous q := rc.comp (continuous_id.subtype_mk _)
  have qk : q.ker = (MaxProPUnramifiedKernel M ∅ p).map h := by
    rw [← T1.M.proPKernel_top_eq_map_maxProPUnramifiedKernel mc, B.ProPQuotientKernel, B.st_lq]
    exact le_antisymm (fun d o => Subgroup.mem_map.2 ⟨⟨d, trivial⟩, rk.le o, rfl⟩) (Subgroup.map_le_iff_le_comap.2 fun e o => rk.ge o)
  have gh : HyperbolicCurves.IsProPCurveGroup p ∅ (q.comp h) := ⟨mc.1, qc.comp mc.2.1, (show Function.Surjective q from fun y => (rs y).elim fun d o => ⟨d, o⟩).comp mc.2.2.1, by
    rw [← MonoidHom.comap_ker, qk]
    exact Subgroup.comap_map_eq_self (mc.2.2.2.1.trans_le (sInf_le_sInf fun U o => ⟨o.1, o.2.1, fun _ _ _ => trivial, o.2.2.2⟩))⟩
  obtain ⟨T, hT, ci⟩ := ci p g Ω P M h p2 gn mc K κ E ι j π jc ji πc πs πk lo mt
  refine ey p g Ω P M h p2 gn mc K κ E ι j π jc ji πc πs πk lo Y q _ gh (fb p g Ω P M h p2 gn mc v Y q gv gh) (fun S ra => ?_) E' φ π' φc φs φk φπ
  obtain ⟨O, le, e, k, ec, o⟩ := ob p g Ω P M h p2 gn mc hC v gv T (S.comap q qc) hT (qk ▸ Subgroup.ker_le_comap q _) fun y => (ra (q y)).imp fun u i => ⟨i.1, show q _ ∈ S.toSubgroup by rw [map_mul, map_inv]; exact i.2⟩
  exact ⟨O, le, e, k, ec, fun l c => (o l c).mono fun m ⟨θ, ψ, a, b, t⟩ => ⟨θ, ψ, a, b, ci O ψ t⟩⟩
theorem t1e_t0 (sq : CenterlessWithSurfaceGroupLayers) (pc : ProPQuotientCocyclesPass) (fb : EnoughRamifiedLayers) (ci : TailsGiveRigidCharacters₂) (ey : RamifiedLayerConclusion) (o : O0) : T0 := forallProPQuotientExtension_of_ramifiedLayers sq pc fb ci ey (fun p g => ¬ p ∣ g - 1) o
end ProPGrothendieck.MotivicMarkedExtensions.T1
