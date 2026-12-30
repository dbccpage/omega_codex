import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.MatchingValues.ConjugatingElement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.DifferenceSizes

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology
theorem Lg_mono₂ {p : ℕ} [Fact p.Prime] {H} {B C : Subgroup (padicAbsGaloisGroup p)} (l : B ≤ C) (h : CurvesOverTowers.HasWildElementsOfLargeOrder H B) : CurvesOverTowers.HasWildElementsOfLargeOrder H C := ⟨h.1, fun t => (h.2 t).imp fun _ a => ⟨l a.1, a.2⟩⟩
theorem exists_open_inf_map_res_le {p n : ℕ} [Fact p.Prime] {X X' : ClosedCurveField p} {A : CurveWithCusps X} {A' : CurveWithCusps X'} {R S : Subgroup (X.Au × X'.Au)} (w : A.IsClosedIsomorphismGraph A' n R) {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) (h : HyperbolicCurves.HoldsNearIdentity₃ X fun s => ∀ s', (s, s') ∈ R → (s, s') ∈ S) :
    ∃ U U' : OpenSubgroup (padicAbsGaloisGroup p), R.map (X.res.comp (.fst _ _)) ⊓ U ≤ S.map (X.res.comp (.fst _ _)) ∧ R.map (X'.res.comp (.snd _ _)) ⊓ U' ≤ S.map (X'.res.comp (.snd _ _)) := by
  have : T2Space (padicAbsGaloisGroup p) := krullTopology_t2
  obtain ⟨F, f, k⟩ := nearOne_inter w.1.nr h
  obtain ⟨U, u⟩ := exists_openSubgroup_res_lift_stabilizer v f
  have q : ∀ g g', (g, g') ∈ R → X.res g ∈ U → ∃ s s', (s, s') ∈ S ∧ X.res s = X.res g ∧ X'.res s' = X'.res g' := fun g g' m o => by
    obtain ⟨s, a, -, b⟩ := u _ o
    obtain ⟨s', c⟩ := (k s a).1 ⟨_, m, b.symm⟩
    have := res_eq_one_of_mem_J ((w.1.nm (s * g⁻¹, s' * g'⁻¹) (mul_mem c (inv_mem m))).2 (by rw [map_mul, map_inv, b, mul_inv_cancel])).2
    rw [map_mul, map_inv, mul_inv_eq_one] at this
    exact ⟨s, s', (k s a).2 s' c, b, this⟩
  obtain ⟨U', u'⟩ := exists_openSubgroup_of_eventually_nhds_one₂ (((w.2.2.1.inter (U.isOpen.isClosed_compl.preimage continuous_fst)).isCompact.image continuous_snd).isClosed.isOpen_compl.eventually_mem (x := 1) (by
    rintro ⟨_, ⟨⟨⟨g, g'⟩, m, rfl⟩, o⟩, e⟩
    exact o ((show X.res g = 1 from res_eq_one_of_mem_J ((w.2.1.nm _ (mem_map_prodComm_iff.2 m)).2 e).2) ▸ U.one_mem : X.res g ∈ U)))
  refine ⟨U, U', ?_, ?_⟩ <;> rintro _ ⟨⟨⟨g, g'⟩, m, rfl⟩, o⟩
  · obtain ⟨s, s', a, b, -⟩ := q g g' m o
    exact ⟨_, a, b⟩
  obtain ⟨s, s', a, -, b⟩ := q g g' m (by_contra fun c => u' _ o ⟨(X.res g, X'.res g'), ⟨⟨_, m, rfl⟩, c⟩, rfl⟩)
  exact ⟨_, a, b⟩
theorem Sn_and_map_res_ne_bot_of_Pu {p n : ℕ} [Fact p.Prime] {X X' : ClosedCurveField p} {A : CurveWithCusps X} {A' : CurveWithCusps X'} {R : Subgroup (X.Au × X'.Au)} (w : A.IsClosedIsomorphismGraph A' n R) :
    Birational₂.IsSubnormalUpToFiniteIndex n (R.map (X'.res.comp (.snd _ _))) ∧ R.map (X.res.comp (.fst _ _)) ≠ ⊥ ∧ R.map (X'.res.comp (.snd _ _)) ≠ ⊥ := by
  obtain ⟨⟨g, g'⟩, m, o⟩ := w.2.2.2
  have s := w.2.1.sn
  rw [Subgroup.map_map] at s
  refine ⟨s, fun q => o (Subgroup.mem_bot.1 (q.le ⟨_, m, rfl⟩)), fun q => ?_⟩
  have a : X'.res g' = 1 := Subgroup.mem_bot.1 (q.le ⟨_, m, rfl⟩)
  have b : X.res g = 1 := res_eq_one_of_mem_J ((w.2.1.nm _ (mem_map_prodComm_iff.2 m)).2 a).2
  exact o b
theorem closedGraphConjugate_of_closedGraphTransport (sm : SmallGroupProperties) (bv : SmallTowerSecondLemma) (ev : CuspOrbitProperty) (lf : LF) (hz : SmallTowerThirdLemma) (sv : ClosedGraphTransport) (ly : ValuesAtPointsOverPoint₂) (gv : GoodClassesGenericAtPoint₂) (gz : ZeroValuesInfiniteOrbits) (g2 : G2) (t4 : T4) : ClosedGraphConjugate := by
  intro p _ X p2 A X' A' n R w
  have H : frameProperties (CurveWithCusps.IsClosedIsomorphismGraph (X := X) (X' := X')) := fun A A' n R w => by
    obtain ⟨a, b, c, d⟩ := sv p X p2 A X' A' n R w
    exact ⟨w.1, w.2.1, w.2.2.1, w.2.2.2, b, fun e h => (c _ _ e h fun _ => Hz_apply_eq_zero_of_mem_K h).exists,
      fun e' h => ((sv p X' p2 A' X A n _ a).2.2.1 _ _ e' h fun _ => Hz_apply_eq_zero_of_mem_K h).exists.imp fun e o => ⟨o.1, fun g m q => (o.2 _ (mem_map_prodComm_iff.2 m) ((mem_J_iff_mem_J_of_Hf w.1 w.2.1 m).1 q)).symm⟩, d⟩
  refine exists_Nr_res_eq_conj p2 H w (fun A A' n R e e' k d d' w z z' => ?_) sm bv ev ly lf gv gz hz
  obtain ⟨s, o, o'⟩ := Sn_and_map_res_ne_bot_of_Pu w
  choose F f1 f2 using fun i => g2 p X p2 A e _ n _ w.1.hy (z i).1 w.1.sn o
  choose G g1 g3 using fun i => g2 p X' p2 A' e' _ n _ w.2.1.hy (z' i).1 s o'
  obtain ⟨E, a, b⟩ := exists_curveWithCusps_upperBound_of_finite p2 F f1
  obtain ⟨E', a', b'⟩ := exists_curveWithCusps_upperBound_of_finite p2 G g1
  refine ⟨E, E', a, a', fun t D D' S f f' m c y y' L l l' v u u' q s m0 j => t4 p X p2 D X' D' _ S L.2.2.1 f f' m c y y' v u u' q s m0 fun i => ?_⟩
  obtain ⟨U, U', x, x'⟩ := exists_open_inf_map_res_le w (u i).1.2.2.2.2.1.2.2.2.1.2.1.1.1 L.2.2.2.2.1
  exact ⟨(j i).1.elim fun r h => Lg_mono₂ x (f2 r D f _ U (hz_le p2 (b r) l) (u i).1 h), (j i).2.elim fun r h => Lg_mono₂ x' (g3 r D' f' _ U' (hz_le p2 (b' r) l') (u' i).1 h)⟩
end ProPGrothendieck.CurvesOverTowers
