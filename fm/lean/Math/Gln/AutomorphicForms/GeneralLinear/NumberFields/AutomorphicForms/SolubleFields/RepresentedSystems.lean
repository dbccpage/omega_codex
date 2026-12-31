import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.InductionLemmas

open NumberField Filter RamanujanSelberg
open GaussianFoundations LanglandsGroupTheory
open GaussianFoundations.Motives (Qbar)

noncomputable section
namespace GeneralLinearForms.Soluble
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.Main.Top
open GeneralLinearForms.GoodFieldModel (s_member s_hecke s_lrInd s_name localParametersOfInduction_holds IsGoodFieldOrRankOne TrO GoodField)

theorem s_tied : St_tied := by
  intro C
  have mb := s_member
  have hk := s_hecke mb
  have li := s_lrInd
  have nk := s_name mb
  obtain ⟨L₀, _, _, ⟨Θ⟩, hE⟩ := LanglandsGroupTheory.Main.equipped_exists
  obtain ⟨Z, N, hA⟩ := (LanglandsGroupTheory.Main.theorem4 L₀ Θ).2
  obtain ⟨L, _, _, _, S, hE, -, nm⟩ := FiniteCoverTheory.Join.exists_stage hE hA
  have := S.ground.large
  obtain ⟨ι, hι⟩ := FiniteCoverTheory.Main.setting.infinite S.E.toCover hE
  obtain ⟨ι', j, κ, Sp, ⟨-, -, pos_j_eq_deg_mul_log, jfr, -, eqn, -⟩, cq, e, je⟩ := EpsilonFactors₂.one L Z S hE
  choose X XT X1 XF using fun p : Nat.Primes => s_one p
  have lab (K : Type) [Field K] [NumberField K] : ∃ (k : IntermediateField ℚ Qbar) (_ : NumberField k) (ε : k ≃+* K) (Λ : Labels S.E.toCover K), S.FrobeniusCompatibleLabels ε Λ :=
    let ε : K ≃+* (IsAlgClosed.lift : K →ₐ[ℚ] Qbar).fieldRange := (AlgEquiv.ofInjectiveField _).toRingEquiv
    have := NumberField.of_ringEquiv _ _ ε
    ⟨_, this, ε.symm, nm K _ _⟩
  choose k _ ε Λ hΛ using lab
  have api (K : Type) [Field K] [NumberField K] := s_lr K (Descent.unr K)
  let F := Descent.frame4 C hE S.absolute Λ hι.choose_spec.1 hι.choose_spec.2
  have rep (K : Type) [Field K] [NumberField K] (γ : Sys K) (o : IsGoodFieldOrRankOne γ) : LanglandsGroupTheory.Represents S.Θ γ ↔ IsWeaklyAutomorphic γ :=
    o.elim (fun g => ((endAll F.toFrame3 K).1 g.1 g.2).1 γ) (hk L S.Θ hE K γ)
  have ind (K : Type) [Field K] [NumberField K] (γ : Sys K) (w : IsWeaklyAutomorphic γ ∧ IsGoodFieldOrRankOne γ) : IsWeaklyAutomorphic (inductionToRat γ) ∧ lr (inductionToRat γ) = inductionToRat (lr γ) := by
    rcases w.2 with g | r
    · exact ((inverseRootsTwistInduction_holds K).2 (api K)).2 (api ℚ) g.1 γ w.1
    have wa := (GoodFieldModel.Name.ring F.toFrame2 K).ind γ ((rep K γ w.2).2 w.1)
    obtain ⟨f, hf⟩ := GoodFieldModel.Hecke.form mb w.1 r
    have fin := eventually_cofinite.1 hf
    exact ⟨wa, li ℚ K f fin.toFinset γ (fun u hu => not_not.1 fun h => hu (fin.mem_toFinset.2 h)) wa⟩
  have sys (K : Type) [Field K] [NumberField K] (φ : C((Λ K).group, ℂ)) d (hd : Automorphic.IsChar d φ) (o : GoodField K ∨ d = 1) : ∃ γ, TrO (Λ K).IsFrob φ γ := by
    obtain ⟨α, -, a⟩ := FormsAsCovers.Close.exists_represents (Λ K) hd
    refine ⟨α, ⟨d, hd⟩, a, o.imp_right fun o => ((Λ K).eventually_exists.and a).mono fun v ⟨⟨u, hu⟩, a⟩ => ?_⟩
    have : φ (u ^ 0) = FunctorialLifts₂.ps 0 (α v) := a u hu 0
    rw [pow_zero, hd.map_one, o] at this
    simpa [FunctorialLifts₂.ps] using this.symm
  have aut (K : Type) [Field K] [NumberField K] (γ : Sys K) : IsWeaklyAutomorphic γ ∧ IsGoodFieldOrRankOne γ ↔ ∃ φ, TrO (Λ K).IsFrob φ γ := by
    refine ⟨fun ⟨w, o⟩ => ?_, fun ⟨φ, ⟨d, hd⟩, hγ, o⟩ => ⟨(rep K γ o).1 ?_, o⟩⟩
    · obtain ⟨d, ρ, hρ⟩ := (((rep K γ o).2 w).absolute S.absolute).2 (Λ K)
      exact ((s_tr K _ (Link.level S.absolute (Λ K))).par d ρ γ hρ).imp fun _ a => ⟨a.1.1, a.1.2, o⟩
    · obtain ⟨α, r, hα⟩ := FormsAsCovers.Close.exists_represents (Λ K) hd
      exact r.congr <| (((Λ K).eventually_exists.and hα).and hγ).mono fun v ⟨⟨⟨u, hu⟩, a⟩, b⟩ => Mod.ps_inj fun j => (a u hu j).symm.trans (b u hu j)
  choose b hb using fun (K : Type) [Field K] [NumberField K] => nk F K
  refine ⟨L, _, this, S.Θ, ⟨Z, S.T.galois, S.T.toFrobenius.5, j, e, je, fun K _ _ => (algebraMap (k K) Qbar).comp (ε K).symm.toRingHom, fun K _ _ => (Λ K).group,
    fun K _ _ z => ((hΛ K).1 z).trans (ε K).symm.surjective.forall, fun K _ _ => (Λ K).2, fun K _ _ => (Λ K).IsFrob, fun K _ _ => (Λ K).eventually_exists,
    fun K _ _ => Mod.frobenius (hΛ K), sys, aut,
    fun K _ _ φ γ t p w hw => ?_⟩, hE, localParametersOfInduction_holds li _, ⟨fun K _ _ => ⟨(Λ K).index ▸ Module.finrank_pos.ne'⟩, fun K _ _ γ => ⟨fun r => ?_, fun h => ?_⟩,
      fun K _ _ φ d hd => (FormsAsCovers.Close.exists_represents (Λ K) hd).imp fun _ a => ⟨⟨d, hd⟩, a.2⟩, frob S.E.toCover, fun K _ _ φ γ t => (Mod.induce (Λ K) t).elim fun _ h => h.1 ▸ h.2.2⟩,
    ⟨ι', cq⟩, ⟨ι, b, fun K _ _ φ γ l t hl x ζ => ?_, fun K _ _ φ γ t => ?_⟩⟩
  rotate_left
  · obtain ⟨d, ρ, hρ⟩ := (LanglandsGroupTheory.Represents.absolute r S.absolute).2 (Λ K)
    exact ((s_tr K _ (Link.level S.absolute (Λ K))).par d ρ γ hρ).imp fun _ => And.left
  · obtain ⟨φ, ⟨d, hd⟩, hγ⟩ : ∃ φ : C((Λ K).group, ℂ), TraceMatchesFrobenius (Λ K).IsFrob φ γ := h
    obtain ⟨α, r, hα⟩ := FormsAsCovers.Close.exists_represents (Λ K) hd
    exact r.congr <| (((Λ K).eventually_exists.and hα).and hγ).mono fun v ⟨⟨⟨u, hu⟩, a⟩, b⟩ => Mod.ps_inj fun j => (a u hu j).symm.trans (b u hu j)
  · obtain ⟨⟨d, hd⟩, hγ, o⟩ := t
    obtain ⟨ρ, c, eρ⟩ := Automorphic.isChar_iff.1 hd
    have m : x⁻¹ * ι (eW ζ) * x ∈ (Λ K).group := by simpa using FiniteCoverTheory.Join.conj_mem (Λ K).2 (ι.comp FiniteCoverTheory.toWeil) x⁻¹ (expUnit₃ ζ)
    have := hb K d ⟨ρ, c⟩ γ l o (hγ.mono fun v a u hu => Mod.ps_inj fun j => (uni_pow _ j).trans <| by
      rw [← a u hu j, ← eρ]; exact congrArg (·.val.trace) (map_pow ρ u j).symm) hl x ζ ⟨_, m⟩ rfl
    refine Eq.trans ?_ (congrArg Multiset.sum this)
    rw [Automorphic.Curve.extend, dite_eq_left m, ← eρ]
    exact (by simpa using (uni_pow (ρ ⟨_, m⟩) 1).symm : (ρ ⟨_, m⟩).val.trace = (ρ ⟨_, m⟩).val.charpoly.roots.sum)
  · obtain ⟨ψ, eψ, ⟨n, hn⟩, fr⟩ := Mod.induce (Λ K) ⟨t.1, t.2.1⟩
    obtain ⟨π, c, eπ⟩ := Automorphic.isChar_iff.1 hn
    obtain ⟨μ, hμ, cp⟩ := (hι.completes (.of_forall (isFrobenius_frob _))).out ⟨π, c⟩
    obtain ⟨wa, -⟩ := ind K γ ((aut K γ).2 ⟨φ, t⟩)
    obtain ⟨_, u⟩ := (cuspidalSumRulesImplication_holds (dirichletMeanRulesImplication_holds s_chr) s_chr ℚ).tm _ wa
    refine ⟨μ, by rw [← eψ]; exact (funext fun w => eπ (ι w)) ▸ hμ, hμ.re_nonneg, _, cp, ?_⟩
    filter_upwards [fr, (s_deg (dirichletMeanRulesImplication_holds s_chr) ℚ).evP _ u] with p a u v hv
    refine vandermonde_moment_uniqueness.2 _ _ (fun h => (Multiset.mem_add.1 h).elim (fun h => by simpa using s_uni _ _ 0 h) fun h => by simpa using (u v hv).2 0 h) fun j hj => ?_
    refine (uni_pow _ j).trans (Eq.trans ?_ ((a ⟨j, hj⟩).trans (((inverseRootsTwistInduction_holds K).1 γ p ⟨j, hj⟩).symm.trans (Mod.sm_eq_ps_of_mem_asIdeal _ hv j))))
    rw [← eπ, map_pow]; rfl
  obtain ⟨ψ, eψ, ⟨n, hn⟩, fr⟩ := Mod.induce (Λ K) ⟨t.1, t.2.1⟩
  obtain ⟨tr, fr'⟩ := Mod.isLogDerivTerms_and_eventually_eq_frobenius pos_j_eq_deg_mul_log jfr eqn XT X1 XF hn
  obtain ⟨wa, li⟩ := ind K γ ((aut K γ).2 ⟨φ, t⟩)
  rw [← eψ, ← li]
  refine s_mean p (X p) (XF p) (ψ.comp (j p)) n _ (hn.comp (j p).toMonoidHom (j p).continuous) ?_ fun m => ?_
  · obtain ⟨_, _, -, -, po⟩ := (api ℚ).ex _ wa w
    simpa using po 0
  · exact (s_cmp s_refl (api ℚ) _ _ wa tr ((fr.and fr').mono fun p a m => ((a.2 m).trans (a.1 m)).trans ((inverseRootsTwistInduction_holds K).1 γ p m).symm) p m).trans (Mod.sm_eq_ps_of_mem_asIdeal _ hw m)

end GeneralLinearForms.Soluble
