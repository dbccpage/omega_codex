import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.MatchingValues.ConjugatingElement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.GaloisActionOnZeros.NormalSubgroupFixingZero

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology
theorem exists_Sn_one_ne_bot_Wl_le {p : ℕ} [Fact p.Prime] (p2 : p ≠ 2) (sm : SmallGroupProperties) {I : Type} [Finite I] (N : I → Subgroup (padicAbsGaloisGroup p)) (h : ∀ i, (N i).Normal ∧ closedSubgroupSmCondition (N i)) : ∃ B, Birational₂.IsSubnormalUpToFiniteIndex 1 B ∧ B ≠ ⊥ ∧ (∀ σ ∈ B, IsWildElement σ) ∧ ∀ i, B ≤ N i := by
  have : ∀ T : Set I, T.Finite → ∃ M : Subgroup (padicAbsGaloisGroup p), M.Normal ∧ closedSubgroupSmCondition M ∧ ∀ i ∈ T, M ≤ N i := fun T f => f.induction_on T ⟨⊤, inferInstance, ⟨isClosed_univ, by simp +contextual⟩, by simp⟩ fun {i _} _ _ ⟨M, a, b, c⟩ =>
    ⟨N i ⊓ M, ⟨fun x m g => ⟨(h i).1.conj_mem x m.1 g, a.conj_mem x m.2 g⟩⟩, closedSubgroupSmCondition_inf (h i).2 b, fun j m => m.elim (fun e => e ▸ inf_le_left) fun m => inf_le_right.trans (c j m)⟩
  obtain ⟨M, a, b, c⟩ := this _ Set.finite_univ
  obtain ⟨σ, s, t, u⟩ := (sm p p2).2.1 M (top_inf_eq M ▸ b.2 ⊤ (sm p p2).2.2.1 isClosed_univ) b.1
  let P := ⨅ y : {y : Qb p // ∃ m, ¬ p ∣ m ∧ y ^ m = p}, MulAction.stabilizer (padicAbsGaloisGroup p) y.1
  have e : ∀ σ, σ ∈ P ↔ IsWildElement σ := fun σ => Subgroup.mem_iInf.trans ⟨fun o m y a b => o ⟨y, m, a, b⟩, fun o y => y.2.elim fun m a => o m y a.1 a.2⟩
  have k : IsClosed (P : Set (padicAbsGaloisGroup p)) := by rw [Subgroup.coe_iInf]; exact isClosed_iInter fun y => Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral _)
  exact ⟨M ⊓ P, ⟨b.1.inter k, ⊤, le_top, .inr ⟨fun x m g => ⟨a.conj_mem _ m.1 g, (e _).2 fun l y q r => g.1.eq_symm_apply.1 ((e _).1 m.2 l (g.1.symm y) q (by rw [← map_pow, r, map_natCast]))⟩⟩, rfl⟩,
    fun o => u (o.le ⟨s, (e σ).2 t⟩), fun σ m => (e σ).1 m.2, fun i => inf_le_left.trans (c i trivial)⟩
theorem smallGraphConjugate_of_smallTowerThirdLemma (sm : SmallGroupProperties) (sv : SmallGraphTransport) (bv : SmallTowerSecondLemma) (ev : CuspOrbitProperty) (ly : ValuesAtPointsOverPoint₂) (lf : LF) (gv : GoodClassesGenericAtPoint₂) (t3 : T3) (gz : ZeroValuesInfiniteOrbits) (hz : SmallTowerThirdLemma) : SmallGraphConjugate := by
  intro p _ X p2 A X' A' n R w
  have H : frameProperties (CurveWithCusps.IsSmallIsomorphismGraph (X := X) (X' := X')) := fun A A' n R w => by
    obtain ⟨a, b, c, d⟩ := sv p X p2 A X' A' n R w
    exact ⟨w.1, w.2.1, w.2.2.1, ((sm p p2).2.1 _ w.2.2.2.1 (isClosed_of_subnormal w.1.sn)).elim fun _ ⟨⟨g, m, e⟩, _, o⟩ => ⟨g, m, fun q => o (e.symm.trans q)⟩, b, fun e h => (c _ _ e h fun _ => Hz_apply_eq_zero_of_mem_K h).exists,
      fun e' h => ((sv p X' p2 A' X A n _ a).2.2.1 _ _ e' h fun _ => Hz_apply_eq_zero_of_mem_K h).exists.imp fun e o => ⟨o.1, fun g m q => (o.2 _ (mem_map_prodComm_iff.2 m) ((mem_J_iff_mem_J_of_Hf w.1 w.2.1 m).1 q)).symm⟩, d⟩
  refine exists_Nr_res_eq_conj p2 H w (fun A A' n R e e' k d d' w z z' => ?_) sm bv ev ly lf gv gz hz
  choose N n1 n2 _ n3 _ n4 using fun i => gz p X p2 A e _ w.1.hy (z i).1
  choose N' k1 k2 _ k3 _ k4 using fun i => gz p X' p2 A' e' _ w.2.1.hy (z' i).1
  obtain ⟨B, b1, b2, b3, b4⟩ := exists_Sn_one_ne_bot_Wl_le p2 sm (Sum.elim N N') (Sum.rec (fun i => ⟨n1 i, n2 i, n3 i⟩) fun i => ⟨k1 i, k2 i, k3 i⟩)
  choose F f1 f2 using fun i => n4 i 1 B (b4 (.inl i)) b1 b2
  choose G g1 g2 using fun i => k4 i 1 B (b4 (.inr i)) b1 b2
  obtain ⟨E, a, b⟩ := exists_curveWithCusps_upperBound_of_finite p2 F f1
  obtain ⟨E', a', b'⟩ := exists_curveWithCusps_upperBound_of_finite p2 G g1
  exact ⟨E, E', a, a', fun t D D' S f f' m c y y' L l l' v u u' q s m0 j => t3 p X p2 D X' D' _ S L.2.2.1 f f' m c y y' v u u' q s B m0 b3 fun i =>
    ⟨(j i).1.elim fun r => f2 r D f _ (hz_le p2 (b r) l) (u i).1, (j i).2.elim fun r => g2 r D' f' _ (hz_le p2 (b' r) l') (u' i).1⟩⟩
end ProPGrothendieck.CurvesOverTowers
