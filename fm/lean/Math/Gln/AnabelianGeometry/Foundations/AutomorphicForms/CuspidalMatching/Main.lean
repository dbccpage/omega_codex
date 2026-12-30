import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalMatching.Purity
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalMatching.TwistExistence
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CurvesAndFunctionFields.ConstantExtension
noncomputable section
open Classical Filter Topology ComplexConjugate
namespace PadicSections.G.FunctionFieldLanglands
open HE HR DegreeCharacterDensity ArtinSchreierMonodromy GeometricEquivalenceCharacter SystemDescentIntertwiner SystemDescent ConjugateConstituents CuspidalMatchingPowerSums SemisimpleTraceIrreducible MatchingTwistExistence
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} {S S' : ValuationSubringSet K} {l : ℕ} [Fact l.Prime] {sq : PadicAlgCl l}
theorem exists_twist_span_eq_top_satake_eq [Fact C.p.Prime] (h2 : IsAdmissibleCurveCoordinates C ka S) (hl : l ≠ C.p) (av2 : PointsAndPlaces l ka C S) (xm : SimpleSystemTraceIndependence) (c2 : CuspidalClosureProperties l ka S sq) {F} (hF : HasDegreeOnConstants C F 1) {k} {A : Sat ka K (PadicAlgCl l)} (hA2 : Cusp k sq S A)
    {X T : Sys C l S} (I : HasInducedTraces X T) (m : HasMinimalFieldOfDefinition h2 F T) (cX : Cusp X.d sq S (X.sat ka)) (fX : HasFiniteDeterminant₂ X) (sT : T.Simple) {u} (hu : ∀ V : P ka K, V.1 ∉ S → A V = (X.sat ka).tw u V) :
    ∃ X' : Sys C l S, X'.c = 1 ∧ X'.d = k ∧ HasFiniteDeterminant₂ X' ∧ Submodule.span (PadicAlgCl l) (Set.range fun g => (X'.ρ g).val) = ⊤ ∧ ∀ V : P ka K, V.1 ∉ S → X'.sat ka V = A V := by
  obtain ⟨V, hV, -⟩ := plp h2 hl av2 xm 0
  have fo : IsOfFinOrder u := isOfFinOrder_of_twist_prod (sat h2 av2 X I.1 V hV).1 (card_satake_eq_of_cusp cX hV ▸ cX.1) (((c2 _ _).1 cX).2.2 V hV) (hu V hV ▸ ((c2 _ _).1 hA2).2.2 V hV)
  obtain ⟨X', x1, x2, -, -, x3, x4⟩ := MatchingTwistExistence.tw h2 hl X u fo.norm_eq_one
  obtain ⟨T', t1, -, t2, t3, -, t4⟩ := MatchingTwistExistence.tw h2 hl T u fo.norm_eq_one
  have I' : HasInducedTraces X' T' := ⟨x1.trans I.1, fun n hn z hz => by simp only [x4, t4, t1, I.2 n hn z hz, Finset.mul_sum]⟩
  have hs := irr h2 av2 I' (t2 sT) hF (by rw [HasMinimalFieldOfDefinition, t1, ← (geoEq_iff_character_eq h2 _ _).1 t3]; exact m)
  have f' : HasFiniteDeterminant₂ X' := by
    obtain ⟨M, m1, m2⟩ := fd1 fX
    obtain ⟨a, a0, a1⟩ := isOfFinOrder_iff_pow_eq_one.1 fo
    refine fd2 h2 av2 X' m1 a0 ?_
    rintro _ - ⟨b, rfl⟩ z -
    simpa [x3, pow_mul, a1] using m2 _ z
  have e : ∀ V : P ka K, V.1 ∉ S → X'.sat ka V = A V := fun V hV => by
    obtain ⟨-, -, z, -, a⟩ := sat h2 av2 X I.1 V hV
    rw [a X' I'.1, hu V hV, Sat.tw, a X I.1, x3]
  have dk : X'.d = k := by rw [← (sat h2 av2 X' I'.1 V hV).2.1, e V hV, card_satake_eq_of_cusp hA2 hV]
  exact ⟨X', I'.1, dk, f', hs, e⟩
theorem satakeTwist_heq {X : Sys C l S} {Y : Sys C l S'} (y0 : Y.c = X.c) (y2 : Y.d = X.d) (y3 : HEq Y.ρ X.ρ) (f : HasFiniteDeterminant₂ X) (hs : Submodule.span (PadicAlgCl l) (Set.range fun g => (X.ρ g).val) = ⊤) :
    HasFiniteDeterminant₂ Y ∧ Submodule.span (PadicAlgCl l) (Set.range fun g => (Y.ρ g).val) = ⊤ := by
  obtain ⟨c, d, hc, ρ, r⟩ := Y
  dsimp only at y0 y2 y3
  subst y0 y2 y3
  exact ⟨f, hs⟩
theorem j9c_holds : J9c := by
  intro oc ke ks rc rs o2 cl sp on ap l _ ka K _ _ _ C _ S j sq h hl hsq
  obtain ⟨e0⟩ := nonempty_padicAlgCl_ringEquiv_complex₂ oc j
  obtain ⟨-, hav, -, -, xr, xm, ho, -⟩ := ks
  obtain ⟨F, hF⟩ := exF h
  have av := hav l ka K C S j sq h hl hsq
  refine ⟨fun k A hA => ?_, fun R c1 d hs f => ?_⟩; swap
  · obtain ⟨T, a, b, c⟩ := red h hl xr hF R c1 d hs
    obtain ⟨v, v1, v2, v3⟩ := plp h hl av xm R.d
    obtain ⟨w, w1, w2, w3⟩ := plp h hl av xm v.deg
    have := on l ka K C S j sq h hl hsq T R a c1 f b.2 ((hasMinimalFieldOfDefinition_iff h hl a hF).1 c)
    exact (cl l ka K C S j sq h hl hsq _ _).2 v w (by rintro rfl; omega) (this v v1 v2 v3).1 (this w w1 w2 (by omega)).1
  obtain ⟨S₁, N, n₀, R, mu, s1, s2, hR, -, H⟩ := sp l ka K C S j sq h hl hsq k A hA
  have h1 := admissible_of_subset_of_finite h s1 s2
  have av1 := hav l ka K C _ j sq h1 hl hsq
  choose U u1 u2 u3 u4 using fun i => nrm h1 hl av1 xr xm hF (R i) (hR.1 i).1
  choose W w1 _ w2 using fun i => InductionUnramifiedTrace.two h1 hl (U i)
  have fW := fun i => in_fd h1 av1 ⟨w1 i, w2 i⟩ (u4 i)
  have g := fun i => (geoEq_iff_character_eq h1 _ _).2 (u2 i)
  have pU := fun i => (CuspidalMatchingPowerSums.pure h1 av1 ⟨w1 i, w2 i⟩ (fW i) (u1 i) (hR.1 i) (geoEq_symm (g i))).1
  have mn := fun i => (hasMinimalFieldOfDefinition_iff h1 hl (u1 i) hF).1 (u3 i)
  choose κ hκ using fun i => Merging₂.two h1 _ _ (hR.1 i).1 (u1 i) (g i)
  obtain ⟨v, v1, v2, v3⟩ := plp h1 hl av1 xm (∑ i, (W i).d)
  have cW := fun i => (on l ka K C _ j sq h1 hl hsq (U i) (W i) (u1 i) (w1 i) (fW i) (w2 i) (mn i) v v1 v2
    ((Finset.single_le_sum (f := fun i => (W i).d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_lt v3)).1
  have s3 := Set.subset_insert v.1 S₁
  have h2 := admissible_of_subset_of_finite h1 s3 (s2.insert _)
  have av2 := hav l ka K C _ j sq h2 hl hsq
  have hA2 := cusp_mono_of_subset hA (s1.trans s3) fun _ _ => rfl
  have I : ∀ i, HasInducedTraces (restrictSystemToLargerSet (W i) s3) (restrictSystemToLargerSet (U i) s3) := fun i => ⟨w1 i, fun n hn z hz => w2 i n hn z (XQ_antitone s3 hz)⟩
  obtain ⟨i, u, hu⟩ := exists_matching_cuspidal_constituent h2 hl av2 ho hsq (o2 l ka K C _ j sq h2 hl hsq) e0 hA2 (fun i => restrictSystemToLargerSet (U i) s3) (fun i => restrictSystemToLargerSet (W i) s3)
    ⟨fun i => ⟨u1 i, fun io n z hz => pU i io n z (XQ_antitone s3 hz)⟩, fun a b e => hR.2 a b ((geoEq_iff_character_eq h1 _ _).2 (by rw [u2, u2]; exact (geoEq_iff_character_eq h1 (U a) (U b)).1 e))⟩ I cW (by
      filter_upwards [eventually_ge_atTop n₀, eventually_ge_atTop 1] with n a hn
      refine ⟨fun i => if (R i).c ∣ n then mu n i * κ i ^ n else 0, fun i x => if_neg fun y => x ((mn i _ (hR.1 i).1 (geoEq_symm (g i))).trans y), fun z hz => ?_⟩
      rw [H n a z (XQ_antitone s3 hz)]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only; split_ifs with y
      · rw [Sys.tr, hκ i n hn y ((mn i _ (hR.1 i).1 (geoEq_symm (g i))).trans y) z (XQ_antitone s3 hz), Multiset.sum_map_mul_left, Multiset.map_id', mul_assoc]; rfl
      · simp [Sys.tr, InductionUnramifiedTrace.ev0 h1 _ y])
  obtain ⟨X', x1, dk, f', hs, e⟩ := exists_twist_span_eq_top_satake_eq h2 hl av2 xm (cl l ka K C _ j sq h2 hl hsq) hF hA2 (I i) (u3 i) (cW i) (fW i) (u1 i) hu
  obtain ⟨Y, y1, y2, y3, y4⟩ := ap l ka K C S j sq h hl hsq k A _ X' hA (s2.insert _) x1 e
  obtain ⟨z1, z2⟩ := satakeTwist_heq (y1.trans x1.symm) y2 y3 f' hs
  refine ⟨Y, y1, y2.trans dk, PurityOfConjugateDualTraces.pure_of_dual_trace_eq_conj h LocalSystemEquidistribution.equidistributionPlaceCorrespondence_holds rc hl Y (by rw [y2, dk]; exact hA.1) z2 z1 fun io n hn z hz => ?_, z1, z2, y4⟩
  have := embedding_trace_inv_eq_conj h av (rs l ka K C S j sq h hl hsq) hA io hn hz
  obtain ⟨W, ⟨⟨s, a, b⟩, x, hr, -⟩, -⟩ := ((av.1 n hn).2 z hz).2.2
  rw [av_eq_powerSum h _ n a W b, av_eq_powerSum h _ n a W b] at this
  rw [Sys.tr, Sys.tr, DualAndTwist.dual_system_ev_eq_map_inv, eigenvalues_eq_satake_map_pow localSystem_roots_holds h av Y y1 hn hz a W b hr, y4 W x]
  simpa only [psm, Sat.inv, Multiset.map_map, Function.comp_def, inv_pow] using this
theorem j9c_of : FrobeniusStableSystemExtends → J9c := fun _ => j9c_holds
end PadicSections.G.FunctionFieldLanglands
