import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement02
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.TwistLifting
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.QuadraticSteps
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.SplitPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.TemperednessDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.FunctionalEquation
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open TotallyRealFunctoriality (TpA TwS)

theorem exactBaseChange_of_iso {k k' : Fld} [NumberField k] [NumberField k'] {n : ℕ} {h : k ≤ k'} (hn : 0 < n) (ρ : Cusp k (Fin n))
    (T : Cusp k' (Fin n)) (L : ∀ u w (e : AdelicSymplecticBasics.Fv k u ≃+* AdelicSymplecticBasics.Fv k' w), IsSplitCompletionIso (incl h) u w e →
      IsIsomorphicRep (ρ.loc u) ⟨(T.loc w).Y, (T.loc w).π.comp (Matrix.GeneralLinearGroup.map e.toRingHom)⟩) :
    IsExactAtSplitPlaces h {cf ρ hn} {cf T hn} := by
  intro v w e hs
  have tp := splE_incl hs (SupportCharacterSeparation.residueDegree_of_localIso hs)
  have a : localComponentClass ρ v = pull e.toRingHom (localComponentClass T w) := by
    rw [pull_cl]; exact cl_of_iso (L v w e hs)
  rw [isobaricSupport, isobaricSupport, Multiset.singleton_bind, Multiset.singleton_bind]
  show supp (localComponentClass T w) = (supp (localComponentClass ρ v)).map _
  rw [← supp_pull tp.symm (by rw [CuspFormLocalComponents₂.rank_localComponent]; exact hn), a, pull_symm]
theorem cuspForm_mk_injective₃ {k : Fld} [NumberField k] {n : ℕ} {hn : 0 < n} {T T' : Cusp k (Fin n)} (e : cf T hn = cf T' hn) : T = T' := by
  have := congrArg Subtype.val e
  simpa using this
theorem upOperator (hm : UnitaryWhittaker.M.UPm) : UPo := by
  intro k k' _ _ d s σ η C hd hyp n hn ρ v v' t t' l l' o u ne sp sp' i i'
  by_cases tc : IsTotallyComplex k
  · have I : SimpleTraceFormula.I1 := SimpleTraceFormula.I1_of BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ BaseChangeAndInduction.Main.poleX BaseChangeAndInduction.Main.glob BaseChangeAndInduction.Main.exponentBounds_holds
    obtain ⟨T, uT, W, L⟩ := I k k' d s σ η C hd tc n hn ρ v t l u sp i
    obtain ⟨T', uT', W', L'⟩ := I k k' d s σ η C hd tc n hn ρ v' t' l' u sp' i'
    have e : cf T hn = cf T' hn := by
      have := BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ k' {cf T hn} {cf T' hn} (TotallyRealFunctoriality.unit_one hn uT) (TotallyRealFunctoriality.unit_one hn uT')
        (by filter_upwards [W, W'] with w a b using a.trans b.symm)
      simpa using this
    have e' := cuspForm_mk_injective₃ e
    subst e'
    have R : ∀ u w (e : AdelicSymplecticBasics.Fv k u ≃+* AdelicSymplecticBasics.Fv k' w), IsSplitCompletionIso (incl C.le) u w e →
        IsIsomorphicRep (ρ.loc u) ⟨(T.loc w).Y, (T.loc w).π.comp (Matrix.GeneralLinearGroup.map e.toRingHom)⟩ := fun x w e hs => by
      by_cases hx : x = v
      · exact L' x w e hs (.inl (hx ▸ ne))
      · exact L x w e hs (.inl hx)
    exact ⟨T, uT, W, exactBaseChange_of_iso hn ρ T R, R⟩
  · obtain ⟨rfl, tk⟩ := hyp.resolve_left tc
    obtain ⟨T, uT, W, L⟩ := hm k k' 2 s σ η C hd rfl tk n hn ρ v t l (o.resolve_left tc) u sp i
    exact ⟨T, uT, W, exactBaseChange_of_iso hn ρ T L, L⟩
end UnitaryConverseTheorem.SolubleBaseChangeInduction
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open TotallyRealFunctoriality (TpA TwS)

section
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem isTotallyComplex_of_le₆ (h : k ≤ k') (tc : IsTotallyComplex k) : IsTotallyComplex k' := ⟨fun w => by
  by_contra hw
  have r := InfinitePlace.not_isComplex_iff_isReal.1 hw
  exact InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex (w.comap (incl h))) (r.comap _)⟩
theorem spl_mid {N : Fld} [NumberField N] (h : k ≤ k') (hN : k' ≤ N) {p : AutomorphicTensorProduct.Pl Q0} (sp : SplitIn (rationals_le N) p)
    {v : AutomorphicTensorProduct.Pl k} (hv : und (rationals_le k) v = p) : SplitIn h v :=
  TotallyRealFunctoriality.QuadraticStepLifting.spl_up (rationals_le N) (rationals_le k) h (inf_le_left.trans (Gal_anti hN)) sp hv
theorem mem_placesOverPair_left {p p' : AutomorphicTensorProduct.Pl Q0} {v : AutomorphicTensorProduct.Pl k} (hv : und (rationals_le k) v = p) : v ∈ ov2 k p p' :=
  Finset.mem_union_left _ (BaseChangeAndInduction.mem_placesOver₆.2 hv)
theorem mem_placesOverPair_right {p p' : AutomorphicTensorProduct.Pl Q0} {v : AutomorphicTensorProduct.Pl k} (hv : und (rationals_le k) v = p') : v ∈ ov2 k p p' :=
  Finset.mem_union_right _ (BaseChangeAndInduction.mem_placesOver₆.2 hv)
theorem under_mem_placesOverPair (h : k ≤ k') {p p' : AutomorphicTensorProduct.Pl Q0} {w : AutomorphicTensorProduct.Pl k'} (hw : w ∈ ov2 k' p p') : und h w ∈ ov2 k p p' := by
  have e : und (rationals_le k') w = und (rationals_le k) (und h w) := BaseChangeAndInduction.placeUnder_trans₂ (rationals_le k) h w
  rcases Finset.mem_union.1 hw with a | a
  · exact mem_placesOverPair_left (e.symm.trans (BaseChangeAndInduction.mem_placesOver₆.1 a))
  · exact mem_placesOverPair_right (e.symm.trans (BaseChangeAndInduction.mem_placesOver₆.1 a))
theorem splitIn_of_mem_placesOverPair {N : Fld} [NumberField N] (h : k ≤ k') (hN : k' ≤ N) {p p' : AutomorphicTensorProduct.Pl Q0} (sp : SplitIn (rationals_le N) p)
    (sp' : SplitIn (rationals_le N) p') {v : AutomorphicTensorProduct.Pl k} (hv : v ∈ ov2 k p p') : SplitIn h v := by
  rcases Finset.mem_union.1 hv with a | a
  · exact spl_mid h hN sp (BaseChangeAndInduction.mem_placesOver₆.1 a)
  · exact spl_mid h hN sp' (BaseChangeAndInduction.mem_placesOver₆.1 a)
end
open SimpleTraceFormula.SpectralComparison in
theorem simpleSupercuspidal_ne {k : Fld} [NumberField k] (v : AutomorphicTensorProduct.Pl k) {n : ℕ} (hn : 0 < n) : Nonempty (SimpleTraceFormula.SimpleSupercuspidalType v n) :=
  (SimpleTraceFormula.simpleSupercuspidal_types k v n (SimpleTraceFormula.SpectralComparison.mv n v) hn).1
theorem temperedCyclicDescent_of_temperedIffHalfIntegral (up : UPo) (hI : WeakBaseChangeInfinitesimalCharacter) (hT : TemperedIffHalfIntegral) : TemperedCyclicDescent := by
  intro k k' _ _ d s σ η C hd hyp TK
  obtain ⟨N, _, hN, H⟩ := TK
  refine ⟨N, inferInstance, C.le.trans hN, fun p p' ne sp sp' n ρ t l hn2 o tw => ?_⟩
  have hn : 0 < n := by omega
  have gl : Glob := BaseChangeAndInduction.Main.glob
  obtain ⟨v, hv⟩ := BaseChangeAndInduction.exists_placeUnder_eq₂ (rationals_le k) p
  obtain ⟨v', hv'⟩ := BaseChangeAndInduction.exists_placeUnder_eq₂ (rationals_le k) p'
  have nv : v ≠ v' := fun e => ne (by rw [← hv, ← hv', e])
  obtain ⟨T, uT, W, X, -⟩ := up k k' d s σ η C hd hyp n hn ρ v v' (t v) (t v') (l v) (l v') o tw.1 nv
    (spl_mid C.le hN sp hv) (spl_mid C.le hN sp' hv') (tw.2 v (mem_placesOverPair_left hv)) (tw.2 v' (mem_placesOverPair_right hv'))
  have tc' : IsTotallyComplex k' := by
    rcases hyp with a | a
    · exact isTotallyComplex_of_le₆ C.le a
    · exact a.2
  let t' : ∀ w : AutomorphicTensorProduct.Pl k', SimpleTraceFormula.SimpleSupercuspidalType w n := fun w =>
    if hx : ∃ e, IsSplitCompletionIso (incl C.le) (und C.le w) w e ∧ fd C.le w = 1 then
      TotallyRealFunctoriality.trS (splE_incl hx.choose_spec.1 hx.choose_spec.2) (t (und C.le w))
    else (simpleSupercuspidal_ne w hn).some
  have tw' : TwS (ov2 k' p p') t' T fun w => l (und C.le w) := ⟨uT, fun w hw => by
    have m := under_mem_placesOverPair C.le hw
    have sw := splitIn_of_mem_placesOverPair C.le hN sp sp' m
    obtain ⟨f1, e, he⟩ := TotallyRealFunctoriality.CompletelySplitPlaces₂.residueDegree_eq_one_and_exists_iso_of_splitIn sw rfl
    have hx : ∃ e, IsSplitCompletionIso (incl C.le) (und C.le w) w e ∧ fd C.le w = 1 := ⟨e, he, f1⟩
    show (t' w).In _ _
    simp only [t', dif_pos hx]
    exact TotallyRealFunctoriality.in_lift gl hx.choose_spec.1 _ hx.choose_spec.2 ρ T hn X (tw.2 _ m)⟩
  have tT := H p p' ne sp sp' n T t' _ hn2 (.inl tc') tw'
  have zT := (hT k' (cf T hn) uT).1.1 tT
  refine (hT k (cf ρ hn) tw.1).1.2 fun φ x hx => ?_
  obtain ⟨φ', rfl⟩ := InductionLocalClassLemmas.ext_emb C.le φ
  have e := (hI k k' d s σ η C hd hyp {cf ρ hn} {cf T hn} (TotallyRealFunctoriality.unit_one hn tw.1) (TotallyRealFunctoriality.unit_one hn uT)).1 W φ'
  exact zT φ' x (e ▸ hx)
theorem temperedFromInduction_of_halfIntegral {r : ℕ} (hd : TensorProductLocalParameters.Del r) (ht : TensorProductLocalParameters.T4i) (hT : TemperedIffHalfIntegral) : TemperedFromInduction := by
  intro k _ _ base M _ h H
  refine ⟨M, inferInstance, le_refl M, fun p p' ne sp sp' n ρ t l hn2 o tw => ?_⟩
  have hn : 0 < n := by omega
  have gl : Glob := BaseChangeAndInduction.Main.glob
  obtain ⟨A, uA, wA, xA, hz⟩ := H (cf ρ hn) tw.1
  obtain ⟨v, hv⟩ := BaseChangeAndInduction.exists_placeUnder_eq₂ (rationals_le k) p
  have sv : SplitIn h v := spl_mid h (le_refl M) sp hv
  have X := xA v (fun w => TotallyRealFunctoriality.pp (incl h) v w) fun w hw => by
    obtain ⟨-, e, he⟩ := TotallyRealFunctoriality.CompletelySplitPlaces₂.residueDegree_eq_one_and_exists_iso_of_splitIn sv (BaseChangeAndInduction.mem_placesOver₆.1 hw)
    exact ⟨e, he, TotallyRealFunctoriality.localPullback_eq_pull_of_split he⟩
  have key : ∀ c ∈ isobaricSupport A v, Ex c 0 := fun c hc => by
    rw [X] at hc
    obtain ⟨w, hw, hc⟩ := Multiset.mem_sum.1 hc
    have hwv := BaseChangeAndInduction.mem_placesOver₆.1 hw
    obtain ⟨f1, e, he⟩ := TotallyRealFunctoriality.CompletelySplitPlaces₂.residueDegree_eq_one_and_exists_iso_of_splitIn sv hwv
    have tp := splE_incl he f1
    have mw : w ∈ ov2 M p p' := mem_placesOverPair_left ((BaseChangeAndInduction.placeUnder_trans₂ (rationals_le k) h w).trans (by rw [hwv, hv]))
    have cu : Cu (localComponentClass ρ w) := ⟨_, _, TotallyRealFunctoriality.supercuspidal_of_simpleType hn (t w) (gl _ _ ρ w hn).1 (tw.2 w mw), rfl⟩
    obtain ⟨c', hc', rfl⟩ := Multiset.mem_map.1 hc
    have hc1 : c' = localComponentClass ρ w := by
      have m : c' ∈ supp (localComponentClass ρ w) := by simpa [isobaricSupport] using hc'
      rw [cu.supp] at m
      exact Multiset.mem_singleton.1 m
    rw [hc1, TotallyRealFunctoriality.localPullback_eq_pull_of_split he]
    exact TotallyRealFunctoriality.TemperednessDescent.ex_pull tp (by rw [CuspFormLocalComponents₂.rank_localComponent]; exact hn) (AutomorphicTensorProduct.cc_unit tw.1 w)
  have hzA : HalfIntegralInfinityType A := fun φ x hx => by
    obtain ⟨a, ha, hx⟩ := Multiset.mem_bind.1 hx
    have d := hd k base a (uA a ha) (.inr ⟨v, fun c hc => key c (Multiset.mem_bind.2 ⟨a, ha, hc⟩)⟩)
    have i := ht k base a (uA a ha) d
    have zz := ((hT k a (uA a ha)).2.1 inferInstance).1 i
    exact zz φ x (by simpa [isobaricInfinitesimalCharacter] using hx)
  exact (hT M (cf ρ hn) tw.1).1.2 (hz hzA) 
end UnitaryConverseTheorem.SolubleBaseChangeInduction
end
end
section
end
