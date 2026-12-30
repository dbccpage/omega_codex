import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.LineAutomorphismStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.KummerTheory.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.GaloisExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Lifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.AbsoluteForm.CharacterNormalisedAtPlace

noncomputable section
namespace ProPGrothendieck.Birational₂
open Subgroup IntermediateField
section
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {K F : IntermediateField L Ω} (h : K ≤ F)
include h in
theorem isAlgebraic_larger_constants {x : Ω} (a : IsAlgebraic K x) : IsAlgebraic F x := a.ringHom_of_comp_eq (inclusion h) (RingHom.id Ω) (inclusion h).injective rfl
def bkI : (Ω ≃ₐ[extendScalars h] Ω) →* (Ω ≃ₐ[F] Ω) := .mk' (fun g => .ofRingEquiv (f := g.toRingEquiv) fun x => g.commutes ⟨x.1, x.2⟩) fun _ _ => rfl
theorem bkI_surjective (g : Ω ≃ₐ[F] Ω) : ∃ s, bkI h s = g := ⟨.ofRingEquiv (f := g.toRingEquiv) fun x => g.commutes ⟨x.1, x.2⟩, rfl⟩
variable [a : Algebra.IsAlgebraic F Ω]
instance isAlgebraic_extendScalars : Algebra.IsAlgebraic (extendScalars h) Ω := a
theorem continuous_bkI : Continuous (bkI h) := continuous_of_continuousAt_one _ fun U o => by
  rw [map_one, mem_nhds_one_galois_iff_exists_finset] at o
  rw [Filter.mem_map, mem_nhds_one_galois_iff_exists_finset]
  exact o.imp fun _ o s q => o _ q
end
theorem nonempty_ringHom_of_isAlgebraic_isAlgClosed {K Ω M : Type} [Field K] [Field Ω] [Field M] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [IsAlgClosed M] (f : K →+* M) : Nonempty (Ω →+* M) :=
  let _ := f.toAlgebra
  ⟨(IsAlgClosed.lift (R := K) (S := Ω) (M := M)).toRingHom⟩
theorem nonempty_algebraicClosure_adjoin_to_padicAlgCl (ts : TowerGivesGroupChain) {p n : ℕ} [Fact p.Prime] {k L Ω : Type} [Field k] [CharZero k] [Field L] [Field Ω] [Algebra L Ω] (f : k →+* ℚ_[p]) (t : IsGaloisOrFiniteTower k n L) (U : Finset Ω) :
    Nonempty (AlgebraicClosure (adjoin L (U : Set Ω)) →+* PadicAlgCl p) := by
  obtain ⟨_, -, -, a, -⟩ := ts k L (AlgebraicClosure L) n t
  let _ := ((algebraMap L Ω).comp (algebraMap k L)).toAlgebra
  have : IsScalarTower k L Ω := .of_algebraMap_eq fun _ => rfl
  have g : HyperbolicCurves.IsGaloisOverSubPadic p k := ⟨k, _, _, inferInstance, ℚ_[p], _, _, ⟨∅, Subsingleton.elim _ _⟩, ⟨f⟩⟩
  obtain ⟨e⟩ := (HyperbolicCurves.auxiliaryStatement_holds₃ p _ _ ((HyperbolicCurves.auxiliaryStatement_holds₃ p k (adjoin k (U : Set Ω)) g).2 ((fg_top_iff ..).2 ((essFiniteType_iff ..).2 ⟨U, rfl⟩))) :
    _ ∧ ((⊤ : IntermediateField _ (adjoin k (U : Set Ω))).FG → _)).1
  obtain ⟨e'⟩ := nonempty_ringHom_of_isAlgebraic_isAlgClosed (K := adjoin k (U : Set Ω)) (Ω := algebraicClosure (adjoin k (U : Set Ω)) Ω) (e.comp (algebraMap _ _))
  refine nonempty_ringHom_of_isAlgebraic_isAlgClosed (e'.comp (Subfield.inclusion (S := (adjoin L (U : Set Ω)).toSubfield) (T := (algebraicClosure (adjoin k (U : Set Ω)) Ω).toSubfield) (Subfield.closure_le.2 ?_)))
  rintro _ (⟨c, rfl⟩ | m)
  · exact mem_algebraicClosure_iff.2 ((a.1 c).algebraMap.tower_top _)
  · exact IntermediateField.algebraMap_mem _ (⟨_, subset_adjoin k _ m⟩ : adjoin k (U : Set Ω))
theorem openImage_empty_top (X : Fd) : X.HasOpenImageInClosureGroup ∅ ⊤ := by
  obtain ⟨K, le, fd, m⟩ := NumberFieldCase₂.W.exists_finiteDimensional_algebraic_subfield_of_fg X.fg
  obtain ⟨S, rfl⟩ : K.FG := essFiniteType_iff.1 inferInstance
  have al : ∀ x ∈ adjoin X.L (S : Set X.Ω), IsAlgebraic X.L x := fun x o => isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨x, o⟩ : adjoin X.L (S : Set X.Ω)))
  refine ⟨S, fun x o => (al x (subset_adjoin _ _ o)).tower_top _, fun σ _ o => ?_⟩
  let τ : X.Ω ≃ₐ[adjoin X.L (S : Set X.Ω)] X.Ω := .ofRingEquiv (f := σ.toRingEquiv) fun x =>
    (adjoin_le_iff (T := (σ.toRingEquiv.toRingHom.eqLocusField (RingHom.id _)).toIntermediateField σ.commutes)).2 o x.2
  obtain ⟨s, hs⟩ := restrictToConstants_surjective₂ (extendScalars le) (eq_bot_iff.2 fun x q => ⟨⟨x.1, m _ x.2 ((isAlgebraic_iff.1 (mem_algebraicClosure_iff.1 q)).restrictScalars _)⟩, rfl⟩) τ.algebraicClosure
  exact ⟨bkI le s, trivial, fun x q => (congrArg Subtype.val (DFunLike.congr_fun hs ⟨x, mem_algebraicClosure_iff.2 (isAlgebraic_larger_constants (adjoin.mono _ _ _ (by simp)) q)⟩) :)⟩
theorem exists_vv_singleton_of_pl {X : Fd} {U} (c : X.C1 U) {V} (v : IsPlaceTrivialOnConstants (adjoin X.L (U : Set X.Ω)) V) : ∃ t, X.IsTranscendenceBasisValuation U V ![t] := by
  obtain ⟨t, n⟩ : ∃ t, t ∉ V := by
    by_contra! q
    exact v.1 (eq_top_iff.2 fun x _ => q x)
  have t1 : 1 < V.valuation t := not_le.1 fun o => n ((V.valuation_le_one_iff _).1 o)
  refine ⟨t, v.2, ⟨fun i => ?_, fun c o => funext fun i => ?_⟩, ?_⟩
  · fin_cases i
    rintro rfl
    exact n V.zero_mem
  · fin_cases i
    simpa [zpow_eq_one_iff_right₀ zero_le t1.ne'] using o
  have b : IsTranscendenceBasis (adjoin X.L (U : Set X.Ω)) ![t] :=
    (algebraicIndependent_unique_type_iff.2 fun o => n (v.2 _ o)).isTranscendenceBasis_of_trdeg_le_of_finite (by simp [c.2])
  rw [← adjoin_adjoin_left]
  exact b.isAlgebraic_field
theorem ge_normal₂ {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (F : IntermediateField K Ω) : (Ge F).Normal := ⟨fun _ o g => (hs_mem _).2 fun x a =>
  (congrArg g ((hs_mem _).1 o _ (a.algHom (g.symm.toAlgHom.restrictScalars K)))).trans (g.apply_symm_apply x)⟩
theorem genericFibreGroupImage_of_finitelyGenerated (gf : CompleteCurveGroupFinitelyGenerated) (ts : TowerGivesGroupChain) (kn : NormalSubgroupsOfOpenImage) (ex : ValuationRefinementAndExistence) : GenericFibreGroupImage := by
  classical
  intro p n _ X Y α cl hi U c g hg
  have le : adjoin X.L (U : Set X.Ω) ≤ X.F := adjoin_le_iff.2 c.1
  have := isGalois_curveField_algClosure X.F
  have := isGalois_curveField_algClosure Y.F
  have := ge_normal₂ Y.F
  have d : Algebra.trdeg (adjoin X.L (U : Set X.Ω)) (extendScalars le) = 1 := (hs_tr _).trans c.2
  let Z : Fd := ⟨adjoin X.L (U : Set X.Ω), X.Ω, extendScalars le, FG.of_restrictScalars (K := X.L) X.fg, d ▸ one_ne_zero⟩
  obtain ⟨T, hT⟩ := gf p Z d (cl.2.2.elim (fun o => nonempty_algebraicClosure_adjoin_to_padicAlgCl ts (Rat.castHom _) o.1 U) fun o => nonempty_algebraicClosure_adjoin_to_padicAlgCl ts (RingHom.id _) o.1 U)
  let f : Ge (extendScalars le) →* Y.G := α.toMonoidHom.comp ((bkI le).comp (Ge _).subtype)
  have cf : Continuous f := α.continuous.comp ((continuous_bkI le).comp continuous_subtype_val)
  have e : X.GenericFibreGroup U = (Ge (extendScalars le)).map (bkI le) := Subgroup.ext fun g => ⟨fun o => let ⟨s, q⟩ := bkI_surjective le g; ⟨s, (hs_mem _).2 fun x a =>
    (DFunLike.congr_fun q x).trans (o ⟨x, a⟩), q⟩, fun ⟨s, o, q⟩ x => q ▸ o x⟩
  have nm : ((X.GenericFibreGroup U).map α.toMonoidHom).Normal := (e ▸ (ge_normal₂ _).map _ (bkI_surjective le)).map _ α.surjective
  have cB : IsClosed (X.GenericFibreGroup U : Set X.G) := by
    convert isClosed_iInter fun x : {x | X.IsAlgebraicOverAdjoin U x} => isClosed_setOf_algEquiv_apply_eq (F := X.F) x.1 using 1
    exact Set.ext fun g => ⟨fun o => Set.mem_iInter.2 o, fun o => Set.mem_iInter.1 o⟩
  by_contra ng
  have := ((kn p n Y ⊤ ((X.GenericFibreGroup U).map α.toMonoidHom) ⟨cl.2.1, cl.2.2.imp And.right fun o => o.2.1⟩ isClosed_univ (openImage_empty_top Y)).2 le_top (α.toHomeomorph.isClosedMap _ cB) inferInstance
    fun o => ng (o ⟨g, hg, rfl⟩)).2 (T.image f) ?_ ?_
  · exact cl.2.2.elim (fun o => this.1 o.2) fun o => o.2.2.2 this.2
  · rw [Finset.coe_image]
    rintro _ ⟨s, -, rfl⟩
    exact ⟨_, e.ge ⟨s, s.2, rfl⟩, rfl⟩
  rw [e]
  rintro _ ⟨_, ⟨s, m, rfl⟩, rfl⟩
  refine topologicalClosure_minimal _ (t := (Ge Y.F ⊔ Subgroup.closure (T.image f)).topologicalClosure.comap f) (sup_le (fun s o => le_topologicalClosure _ (mem_sup_left ((hs_mem _).2 fun x a => ?_)))
    ((Subgroup.closure_le _).2 fun s o => le_topologicalClosure _ (mem_sup_right (Subgroup.subset_closure (Finset.mem_image_of_mem f o))))) ((isClosed_topologicalClosure _).preimage cf) (hT.ge (mem_top ⟨s, m⟩))
  obtain ⟨N, hN⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one (G := Y.G) ⟨isClosed_setOf_algEquiv_apply_eq x, stabilizer_isOpen_of_isIntegral x⟩ rfl
  refine sup_le (c := MulAction.stabilizer Y.G x) hN (fun s o => (hs_mem _).1 o x a) (Subgroup.mem_sInf.1 o ((N.toSubgroup ⊔ Ge Y.F).comap f)
    ⟨inferInstance, (isOpen_mono le_sup_left N.isOpen).preimage cf, fun _ _ _ => trivial, fun V v _ s i => mem_sup_right ?_⟩)
  obtain ⟨t, vv⟩ := exists_vv_singleton_of_pl c v
  obtain ⟨W, j, t', l, w⟩ := ex.1 X U V 1 _ vv ∅ (Finset.empty_subset _)
  exact hi W j t' w _ fun x m => W.mem_nonunits_iff.1 (ValuationSubring.nonunits_le_nonunits.2 l (V.mem_nonunits_iff.2 (i x (l m))))
end ProPGrothendieck.Birational₂
