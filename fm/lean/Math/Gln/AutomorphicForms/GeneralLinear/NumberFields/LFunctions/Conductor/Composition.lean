import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.Main

open NumberField Filter RamanujanSelberg MeasureTheory
open GaussianFoundations LanglandsGroupTheory
open GaussianFoundations.Motives (Qbar)

noncomputable section
namespace GeneralLinearForms.EpsilonFactors₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local

abbrev Match : Prop := ∀ (K : Type) [Field K] [NumberField K], Main.Everywhere K ∧
  ∀ (L : Lin) [World L] [Integers.Large L] (Θ : Integers.Theta L), Equipped L → ∀ α : Sys K, LanglandsGroupTheory.Represents Θ α ↔ IsWeaklyAutomorphic α

theorem model (us : One) (wt : AllWeakTransfers) (h : Match) : ∃ (M : Model) (ι : QuaternionForms.WeilReal →ₜ* M.Z), RationalConductorFormula ι M.j := by
  obtain ⟨L₀, _, _, ⟨Θ⟩, hE⟩ := LanglandsGroupTheory.Main.equipped_exists
  obtain ⟨Z, N, hA⟩ := (LanglandsGroupTheory.Main.theorem4 L₀ Θ).2
  obtain ⟨L, _, _, _, S, hE, -, nm⟩ := FiniteCoverTheory.Join.exists_stage hE hA
  have := S.ground.large
  obtain ⟨ι, j, κ, Sp, ⟨-, -, pos_j_eq_deg_mul_log, jfr, -, eqn, -⟩, cq, e, je⟩ := us L Z S hE
  choose X XT X1 XF using fun p : Nat.Primes => s_one p
  have lab (K : Type) [Field K] [NumberField K] : ∃ (k : IntermediateField ℚ Qbar) (_ : NumberField k) (ε : k ≃+* K) (Λ : Labels S.E.toCover K), S.FrobeniusCompatibleLabels ε Λ :=
    let ε : K ≃+* (IsAlgClosed.lift : K →ₐ[ℚ] Qbar).fieldRange := (AlgEquiv.ofInjectiveField _).toRingEquiv
    have := NumberField.of_ringEquiv _ _ ε
    ⟨_, this, ε.symm, nm K _ _⟩
  choose k _ ε Λ hΛ using lab
  have api (K : Type) [Field K] [NumberField K] := s_lr K fun g => ((h K).1.1 g).2.2.2.1
  have aut (K : Type) [Field K] [NumberField K] (γ : Sys K) : IsWeaklyAutomorphic γ ↔ ∃ φ, TraceMatchesFrobenius (Λ K).IsFrob φ γ := by
    rw [← (h K).2 L S.Θ hE]
    refine ⟨fun r => ?_, fun ⟨φ, ⟨d, hd⟩, hγ⟩ => ?_⟩
    · obtain ⟨d, ρ, hρ⟩ := (r.absolute S.absolute).2 (Λ K)
      exact ((s_tr K _ (Link.level S.absolute (Λ K))).par d ρ γ hρ).imp fun _ => And.left
    · obtain ⟨α, r, hα⟩ := FormsAsCovers.Close.exists_represents (Λ K) hd
      exact r.congr <| (((Λ K).eventually_exists.and hα).and hγ).mono fun v ⟨⟨⟨u, hu⟩, a⟩, b⟩ => Mod.ps_inj fun j => (a u hu j).symm.trans (b u hu j)
  refine ⟨⟨Z, S.T.galois, S.T.toFrobenius.5, j, e, je, fun K _ _ => (algebraMap (k K) Qbar).comp (ε K).symm.toRingHom, fun K _ _ => (Λ K).group,
    fun K _ _ z => ((hΛ K).1 z).trans (ε K).symm.surjective.forall, fun K _ _ => (Λ K).2, fun K _ _ => (Λ K).IsFrob, fun K _ _ => (Λ K).eventually_exists,
    fun K _ _ => Mod.frobenius (hΛ K), fun K _ _ φ d hd => (FormsAsCovers.Close.exists_represents (Λ K) hd).imp fun _ a => ⟨⟨d, hd⟩, a.2⟩, aut,
    fun K _ _ φ γ t p w hw => ?_, fun K _ _ => (h K).1, wt⟩, ι, cq⟩
  obtain ⟨ψ, eψ, ⟨n, hn⟩, fr⟩ := Mod.induce (Λ K) t
  obtain ⟨tr, fr'⟩ := Mod.isLogDerivTerms_and_eventually_eq_frobenius pos_j_eq_deg_mul_log jfr eqn XT X1 XF hn
  obtain ⟨wa, li⟩ := ((inverseRootsTwistInduction_holds K).2 (api K)).2 (api ℚ) (wt ℚ K).1 γ ((aut K γ).2 ⟨φ, t⟩)
  rw [← eψ, ← li]
  refine s_mean p (X p) (XF p) (ψ.comp (j p)) n _ (hn.comp (j p).toMonoidHom (j p).continuous) ?_ fun m => ?_
  · obtain ⟨_, _, -, -, po⟩ := (api ℚ).ex _ wa w
    simpa using po 0
  · exact (s_cmp s_refl (api ℚ) _ _ wa tr ((fr.and fr').mono fun p a m => ((a.2 m).trans (a.1 m)).trans ((inverseRootsTwistInduction_holds K).1 γ p m).symm) p m).trans (Mod.sm_eq_ps_of_mem_asIdeal _ hw m)

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
theorem codim_congr {t : K →+* PadicAlgCl p} {F G : LG p → ℂ} (h : ∀ g ∈ CompletionLanglandsSubgroup t, F g = G g) : codim (inert t) F = codim (inert t) G := by
  funext s
  rw [codim, codim, h 1 (one_mem _), integral_congr_ae]
  unfold QuaternionForms.Ram.prob
  split_ifs with c
  · exact (MeasurableEmbedding.subtype_coe c.measurableSet).ae_map_iff.2 (.of_forall fun τ => h _ τ.2.1.2)
  · rw [ae_dirac_eq]; exact h _ (one_mem _)

theorem artin_congr {t : K →+* PadicAlgCl p} {F G : LG p → ℂ} (h : ∀ g ∈ CompletionLanglandsSubgroup t, F g = G g) : artin (inert t) F = artin (inert t) G := by
  funext β; rw [artin, artin, swanIntegral, swanIntegral, codim_congr h, h 1 (one_mem _)]

theorem fam_eq (M : Model) {R : Family} (i' : IsRec R) (t : K →+* PadicAlgCl p) γ (w : IsWeaklyAutomorphic γ) : ∀ g ∈ CompletionLanglandsSubgroup t, R t γ g = M.fam t γ g := by
  have r := s_rules M
  have n := descentParameterListMatch_holds₂ M r (embeddings_match_places M r)
  have w' := s_well s_pos M r n
  obtain ⟨R₀, -, u⟩ := endRec M
  have i : IsRec M.fam := ⟨fun K _ _ p t Y γ h => ?_, fun K _ _ p t v γ h hv => ?_, fun K E _ _ _ _ _ p t γ h => (s_base M r n w' (s_good s_pos M r n w') K E γ h).2 p t⟩
  · exact fun g hg => ((u K).2.2.2 R i' p t γ w g hg).trans ((u K).2.2.2 _ i p t γ w g hg).symm
  · obtain ⟨φ, hφ⟩ := (M.aut K γ).1 ((r K).1.sat Y γ h).1
    obtain ⟨J, hJ⟩ := ((r K).2.2.2 p).1.hom t
    obtain ⟨ρ, c, un, e⟩ := ((r K).2.2.1.dim φ γ Y hφ h).1
    exact ⟨ρ.comp J.toMonoidHom, c.comp J.continuous, fun _ => un _, fun x => by rw [w' K φ γ hφ]; exact (e _).trans (hJ φ x).symm⟩
  · obtain ⟨φ, hφ⟩ := (M.aut K γ).1 h
    rw [w' K φ γ hφ]
    exact (((n K).2 p t).2 v hv).2 φ γ hφ

theorem one_of (cr : St_cross) (c : ∀ (Z : Flow) (θ : Nat.Primes → Z) ι j κ S, Maps θ ι j κ S → RationalConductorFormula ι j) : One := fun L _ _ _ _ Z S h =>
  let ⟨ι, j, κ, Sp, m, e⟩ := cr L Z S h; ⟨ι, j, κ, Sp, m, c _ _ _ _ _ _ m, e⟩

theorem conductor_of (o : One) (c : ∀ (M : Model) ι, RationalConductorFormula ι M.j → M.Rules → M.PlacesHaveEmbeddings → M.Well → ∀ (K : Type) [Field K] [NumberField K], Conductor K M.fam)
    (t : AllWeakTransfers) (m : Match) (R : Family) (i : IsRec R) (K : Type) [Field K] [NumberField K] : Conductor K R := fun γ Y h => by
  obtain ⟨M, ι, cq⟩ := model o t m
  have r := s_rules M
  have n := descentParameterListMatch_holds₂ M r (embeddings_match_places M r)
  obtain ⟨a, a0, ha, e⟩ := c M ι cq r n (s_well s_pos M r n) K γ Y h
  refine ⟨a, a0, fun p t v hv => ?_, e⟩
  have := fam_eq M i t γ ((r K).1.sat Y γ h).1
  rw [codim_congr this, artin_congr this]; exact ha p t v hv

theorem match_of (H : FormsAsCovers.Summit.Tempered.KnownAtInfinity → FormsAsCovers.Statement.Gaussian ∧ FormsAsCovers.Statement.Rational) (hI : FormsAsCovers.Summit.Tempered.KnownAtInfinity)
    {Q : AutomorphicGLn.Statement.RationalCuspForms} {F : AutomorphicGLn.Statement.AllForms} (hK : AutomorphicGLn.Statement.AllSatisfyClassicalTheorems Q F) (hC : FormsAsCovers.Statement.Complete Q)
    (hB : FormsAsCovers.Statement.BaseChange (CyclotomicField 4 ℚ)) (t : AllWeakTransfers) : Match := fun K _ _ =>
  have a := Link.joinAll_of H hI Q F hK hC hB K; ⟨(a.2 t).1.1, (a.1 (t ℚ K).1 (t ℚ K).2).2⟩

end GeneralLinearForms.EpsilonFactors₂
