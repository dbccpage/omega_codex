import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part05.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeCase.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.GroupGenus

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.L
open Module PadicSections.B PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.G ProPGrothendieck.FreeCase
open PadicSections.G.ArtinSchreierPicard (PicardTorsionBasis)
open PadicSections.G.Mv (ph)
open scoped Classical
variable (k L L' : Type) [Field k] [Field L] [Algebra k L] [Field L'] [Algebra k L']
def kuE : Pic k L ≃+ FW.Pic k L := (QuotientAddGroup.quotientAddEquivOfEq (AddSubgroup.closure_eq (Prin k L)).symm :)
variable {k L L'} [i : IsAlgClosed k]
theorem isFunField_of_Fn (h : FW.Fn k L) : IsFunField k L := ⟨h.1, by_contra fun n => have : Algebra.IsAlgebraic k L := ⟨fun z => by_contra fun o => n ⟨z, o, isAlgebraic_adjoin_of_trdeg_eq_one h.2 z o⟩⟩; zero_ne_one (trdeg_eq_zero.symm.trans h.2),
  fun a o => minpoly.mem_range_of_degree_eq_one _ a (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible o.isIntegral))⟩
theorem ph_mk_eq_mk_mapDomain (f : IsFunField k L) (f' : IsFunField k L') (e : L →ₐ[k] L') {r : HPlace k L' → HPlace k L} (h : ∀ W, (r W).1 = W.1.comap e.toRingHom) (E : HDiv k L') : ph e (QuotientAddGroup.mk E) = QuotientAddGroup.mk (E.mapDomain r) :=
  PadicSections.G.Mv.pushforwardClass_mk i f f' PadicSections.G.Mv.divisorPushforwardAdditive_holds PadicSections.G.Mv.divisorPushforwardPrincipal_holds e _ _ fun V => by
    rw [Finsupp.mapDomain, Finsupp.sum_apply]
    exact Finsupp.sum_congr fun W _ => by rw [Finsupp.single_apply, ← h]; exact if_congr Subtype.ext_iff rfl rfl
theorem model_aux_statement_holds₂ : PushforwardsExistTorsionCompatible := by
  intro p hp k F _ _ _ _ _ _ m
  refine ⟨fun L L' _ _ _ _ e f f' => ?_, ?_⟩
  · let := e.toRingHom.toAlgebra
    have : FiniteDimensional L L' := PadicSections.G.Mv.finiteDimensional_of_funField_algHom (isFunField_of_Fn f) (isFunField_of_Fn f') e
    let r : HPlace k L' → HPlace k L := fun W => ⟨W.1.comap e.toRingHom, fun c => show e _ ∈ W.1 from (e.commutes c).symm ▸ W.2.1 c, fun o => W.2.2 (valuationSubring_eq_top_of_isAlgebraic (A := L) W.1 fun a => o.ge (ValuationSubring.mem_top a))⟩
    exact ⟨(kuE k L).toAddMonoidHom.comp ((ph e).comp (kuE k L').symm.toAddMonoidHom), r, fun _ => rfl, fun E => congrArg (kuE k L) (ph_mk_eq_mk_mapDomain (isFunField_of_Fn f) (isFunField_of_Fn f') e (r := r) (fun _ => rfl) E)⟩
  obtain ⟨⟨ξ, z⟩, -⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.curveGroupExists_holds p k (RatFunc k) (AlgebraicClosure (RatFunc k)) ∅
  have ff := fun (C : IntermediateField k F) c => (isFunField_and_exists_comparison (C := C) c completeCurveMapsFreeValues_holds m).1
  choose b hb using fun C : IntermediateField k F => show ∃ b : PadicH1OfSubfield p C →+ FW.Pic k C, Cv C ∅ → ∃ (T : PicardTorsionBasis p k C) (e : _), Kw ξ T e ∧ ∀ v, b (e v) = kuE k C (T.b v) from (_root_.em (Cv C ∅)).elim (fun c =>
    let ⟨T⟩ := Pf.tb_holds₂ p k C (Or.inl inferInstance) (ff C c) (Nat.cast_ne_zero.2 hp.out.ne_zero); let ⟨e, K⟩ := (isFunField_and_exists_comparison c completeCurveMapsFreeValues_holds m).2 ξ z T
    ⟨(kuE k C).toAddMonoidHom.comp (T.b.comp e.symm.toLinearMap.toAddMonoidHom), fun _ => ⟨T, e, K, fun v => congrArg (kuE k C <| T.b ·) (e.symm_apply_apply v)⟩⟩) fun n => ⟨0, (n · |>.elim)⟩
  refine ⟨b, fun g => Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom (cyclotomicCharacter k p g), fun C c => ?_⟩
  obtain ⟨T, e, K, h⟩ := hb C c
  refine ⟨⟨_, e, fun v => by rw [h, EmbeddingLike.map_eq_zero_iff, T.ker]⟩, (kuE k C).surjective.forall.2 fun x n o => (T.rng x n ((kuE k C).map_eq_zero_iff.1 ((map_nsmul ..).trans o))).elim fun v q => ⟨e v, (h v).trans (congrArg _ q)⟩,
    fun a => ⟨fun s hs => ?_, fun X q U cx h1 hq ⟨r, r1, r2⟩ => ?_⟩⟩
  · have l z (o : z ∈ C) : a.1.1 z ∈ C := hs ⟨z, o⟩ ▸ Subtype.prop _
    obtain ⟨S, hS⟩ := exists_restriction_aut_of_stable a l fun z o => a.1.1.symm_apply_eq.2 ((hs (s.symm ⟨z, o⟩)).trans (congrArg Subtype.val (s.apply_symm_apply _))).symm ▸ Subtype.prop _
    obtain rfl : s = S.σ := RingEquiv.ext fun z => Subtype.ext ((hs z).symm.trans (hS z))
    refine ⟨(kuE k C).toAddMonoidHom.comp ((Pic.push S).comp (kuE k C).symm.toAddMonoidHom), ⟨HPlace.push S, fun _ => rfl, fun _ => rfl⟩, e.surjective.forall₂.2 fun v v' o => ?_⟩
    have := (injective_comparison_and_mem_iff_range e c).1 ((comparison_aut_eq_cyclotomic_smul_action c K a S hs v).trans ((congrArg (_ • ·) ((g_mv c c l _ _).1 o)).trans (map_smul (th e) _ v').symm))
    refine (congrArg (b C) ((congrArg e this).trans (e.map_smul ..)).symm).trans ((h _).trans (congrArg (kuE k C) ?_))
    rw [h, ← map_torsion_basis_eq_matrix_apply Pf.tm_holds₂]
    exact congrArg _ ((kuE k C).symm_apply_apply _).symm
  obtain ⟨T', e', K', h'⟩ := hb X cx
  have l z (o : z ∈ C) : a.1.1 z ∈ X := hq ⟨z, o⟩ ▸ Subtype.prop _
  obtain rfl : q = em a h1 l := AlgHom.ext fun z => Subtype.ext (hq z).symm
  obtain ⟨M, hM⟩ := exists_linearMap_comparison_eq_action c cx K K' a (ff C c) (ff X cx) h1 l
  refine (exists_push_pull_eq_degree_smul (ff C c) (ff X cx) (em a h1 l)).imp fun d => .imp_right fun hd => e.surjective.forall.2 fun v => e'.surjective.forall.2 fun v' o => ?_
  obtain rfl : M v = v' := (injective_comparison_and_mem_iff_range e' cx).1 ((hM v).2.trans ((g_mv c cx l _ _).1 o))
  rw [h, h', ← map_nsmul, ← hd, (hM v).1]
  obtain ⟨E, q⟩ := QuotientAddGroup.mk_surjective (T'.b (M v))
  rw [← q, ph_mk_eq_mk_mapDomain (ff C c) (ff X cx) _ r1]
  exact r2 E
end ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.L
