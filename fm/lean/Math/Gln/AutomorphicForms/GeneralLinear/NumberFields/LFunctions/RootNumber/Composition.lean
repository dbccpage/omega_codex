import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.Composition
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletedRiemannHypothesis.Theorem

open NumberField Filter RamanujanSelberg

namespace GeneralLinearForms.EpsilonFactors₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Link GeneralLinearForms.Main.Top
variable {K : Type} [Field K] [NumberField K]

theorem base_of (ur : Main.Unramified K) (w : CompletedRiemannHypothesisSystems K) : Base K := by
  have api := s_lr K ur
  refine ⟨ur, api, fun γ wa => ?_⟩
  obtain ⟨Y, h, c⟩ := api.full γ wa
  obtain ⟨L, hL, -⟩ := (exact_transfers_aux_one K).2.2.1 Y _ h.2
  obtain ⟨T, b, μ, N, ε, Λ, -, h3, h4, h5, h6, h7, -, h9⟩ := w γ L wa hL
  refine ⟨μ, N, ε, ⟨_, fun v => ⟨(c v).1, fun z hz => ⟨?_, b v z hz⟩⟩⟩, h3, h4, h5, T, Λ, h6, h7, fun s hs => h9 s (by linarith)⟩
  obtain ⟨_, _, -, -, po⟩ := api.ex γ wa v
  rintro rfl
  simpa [hz] using po 0

theorem base_cond {R : Family} (ur : Main.Unramified K) (c : Conductor K R) : Base K :=
  ⟨ur, s_lr K ur, fun γ wa => let ⟨Y, h, _⟩ := (s_lr K ur).full γ wa; let ⟨_, _, _, _, _, e, _⟩ := c γ Y h; ⟨_, _, _, (e _ _ _).2 ⟨rfl, rfl, rfl⟩⟩⟩

def Three : Prop := Main.Everywhere ℚ → Base ℚ → ∀ (K : Type) [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K], Base K → WeakInduction ℚ K → All K ∧ Iwahori K ∧ Product K

theorem three_of (c : St_cancel) (e : FunctionalEquationRules) (z : St_zeta) (l9 : St_eps) (l10 : IwahoriAndUnramifiedCases) (sd : St_side) (l11 : ExplicitFunctionalEquationStep) (l12 : St_arch) (l13 : RationalRootNumberProductStep) (li : St_lift)
    (l15 : ExplicitGodementJacquetStep) (tw : St_twist) (l16 : St_ind) (l17 : DedekindZetaRootNumberOne) (l18 : NumberFieldRootNumberProductStep) : Three := fun eQ bQ K _ _ _ b wi =>
  have := s_Ra_adelesLocallyCompact ℚ
  have aQ : All ℚ := ⟨bQ, l9 ℚ bQ, (l10 ℚ bQ (l9 ℚ bQ)).2⟩
  have a : All K := ⟨b, l9 K b, (l10 K b (l9 K b)).2⟩
  have i := ((inverseRootsTwistInduction_holds K).2 b.2.1).2 bQ.2.1 wi
  ⟨a, (l10 K b a.2.1).1, l18 e l17 K a aQ i (l13 c e z (l11 sd) l12 eQ aQ) (l16 li K a aQ i (tw K a.2.1 (l15 sd li K)) (tw ℚ aQ.2.1 (l15 sd li ℚ)))⟩

theorem joinEps_of (t : Three) : JoinEps := fun rh r1 eQ K _ _ _ ur wi =>
  have rt := H.right rh r1 (G.ur eQ)
  have aQ := s_lr ℚ (G.ur eQ)
  have h := t eQ (base_of (G.ur eQ) (Y.s_wholeQ (G.ur eQ) rt (Y.s_mu Y.s_rat eQ rt) aQ (s_cmp s_refl aQ))) K (base_of ur (joinWhole rh r1 eQ K ur wi).1) wi
  ⟨h.1.2.1.loc, h.2⟩

theorem equal_of (o : One) (c : ∀ (M : Model) ι, RationalConductorFormula ι M.j → M.Rules → M.PlacesHaveEmbeddings → M.Well → ∀ (K : Type) [Field K] [NumberField K], Conductor K M.fam)
    (th : Three) (cd : St_codim) (li : St_lift) (l19 : St_deep) (l20 : St_equal) (t : AllWeakTransfers) (m : Match) (R : Family) (i : IsRec R)
    (K : Type) [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] : Local K ∧ Iwahori K ∧ Product K ∧ Equal K R := by
  obtain ⟨M, ι, cq⟩ := model o t m
  have r := s_rules M
  have n := descentParameterListMatch_holds₂ M r (embeddings_match_places M r)
  have w := s_well s_pos M r n
  have c := c M ι cq r n w
  obtain ⟨a, iw, pr⟩ := th (m ℚ).1 (base_cond (G.ur (m ℚ).1) (c ℚ)) K (base_cond (G.ur (m K).1) (c K)) (t ℚ K).1
  refine ⟨a.2.1.loc, iw, pr, fun Y γ h p t v hv => ?_⟩
  rw [artin_congr (fam_eq M i t γ ((r K).1.sat Y γ h).1)]
  exact l20 cd M r n w (s_good s_pos M r n w) K a pr (l19 li K a.2.1) (c K) Y γ h p t v hv

end GeneralLinearForms.EpsilonFactors₂
