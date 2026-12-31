import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.RepresentationsGoodField.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.Model
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter RamanujanSelberg
open GaussianFoundations.Motives (Qbar)

namespace GeneralLinearForms.GoodFieldModel.Stage
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted

section
open GaussianFoundations LanglandsGroupTheory GeneralLinearForms.Main.Top
open GeneralLinearForms.MainStatements₂.GoodField₂ (Extra)
theorem model (C : Descent.Core) : ∃ (M : GoodFieldModel.Model) (ι : QuaternionForms.WeilReal →ₜ* M.Z), EpsilonFactors₂.RationalConductorFormula ι M.j ∧ ∃ P : GoodFieldModel.RealPlace M, Extra M P := by
  have mb := GoodFieldModel.s_member
  have hk := GoodFieldModel.s_hecke mb
  have li := GoodFieldModel.s_lrInd
  have nk := GoodFieldModel.s_name mb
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
    have wa := (Name.ring F.toFrame2 K).ind γ ((rep K γ w.2).2 w.1)
    obtain ⟨f, hf⟩ := Hecke.form mb w.1 r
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
  refine ⟨⟨Z, S.T.galois, S.T.toFrobenius.5, j, e, je, fun K _ _ => (algebraMap (k K) Qbar).comp (ε K).symm.toRingHom, fun K _ _ => (Λ K).group,
    fun K _ _ z => ((hΛ K).1 z).trans (ε K).symm.surjective.forall, fun K _ _ => (Λ K).2, fun K _ _ => (Λ K).IsFrob, fun K _ _ => (Λ K).eventually_exists,
    fun K _ _ => Mod.frobenius (hΛ K), sys, aut,
    fun K _ _ φ γ t p w hw => ?_⟩, ι', cq, ⟨ι, b, fun K _ _ φ γ l t hl x ζ => ?_, fun K _ _ φ γ t => ?_⟩,
    fun K _ _ φ ψ d e a b s => funext (ModelCorollaries.Statement.chebotarev (Λ := Λ K) a b s),
    fun K _ _ d ρ s => FiniteCoverTheory.Main.no_legs hE S.absolute hι (Λ K).group d ρ (Λ K).2 fun g u x e => s g⁻¹ (Complex.log u) x (by
      rw [e, inv_inv, eW, show expUnit₃ (Complex.log u) = u from Units.ext (Complex.exp_log u.ne_zero)]),
    fun K _ _ => .of_forall fun v u f => LanglandsGroupTheory.Labels.IsFrob.pos f⟩
  rotate_left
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
end

section
open GeneralLinearForms.Link GeneralLinearForms.Descent
theorem localAt (C : Descent.Core) (M : GoodFieldModel.Model) {ι : QuaternionForms.WeilReal →ₜ* M.Z} (cq : EpsilonFactors₂.RationalConductorFormula ι M.j) (P : GoodFieldModel.RealPlace M) (fd : GoodFieldModel.GoodFieldModelHypotheses M) :
    ∃ A : ArchFamily, P.Gives A ∧ ∀ (K : Type) [Field K] [NumberField K], GoodField K → LocalAt K M.fam A := by
  have api (K : Type) [Field K] [NumberField K] : LocalRootRules K := s_lr K (unr K)
  obtain ⟨n, A, g, ok, a⟩ := GoodFieldModel.s_arch M P fd
  have li := GoodFieldModel.s_lifts GoodFieldModel.s_infty M P A fd n g ok
  obtain ⟨L, _, _, ⟨Θ⟩, hE⟩ := LanglandsGroupTheory.Main.equipped_exists
  obtain ⟨Z, N, hA⟩ := (LanglandsGroupTheory.Main.theorem4 L Θ).2
  obtain ⟨κ, hκ⟩ := FiniteCoverTheory.Main.setting.infinite N hE
  have Λ (E : Type) [Field E] [NumberField E] : LanglandsGroupTheory.Labels N E := (FiniteCoverTheory.Main.setting.labels hE hA hκ E).1.some
  let F := frame4 C hE hA Λ hκ.choose_spec.1 hκ.choose_spec.2
  have eQ : Main.Everywhere ℚ := (rationalFieldConclusion_holds F.toFrame).2.1
  have ir (K : Type) [Field K] [NumberField K] (k : GoodField K) : ArtinIrreducible K := ((endInf F K).1 k.1 k.2).2.2.2 (I.galois hE hA hκ (Λ K))
  refine ⟨A, g, fun K _ _ k => ?_⟩
  obtain ⟨fu, as, id, bc, i⟩ := li K k
  obtain ⟨ws, wf, -⟩ := whole eQ K (unr K) k.1
  have u := GoodFieldModel.s_unique (GoodFieldModel.s_cut M fd) M fd K
  have co : Link.Corollaries K := AllFieldCorollaries.corollaries (C.coverK k.1 k.2) (AllFieldCorollaries.converse fun L _ _ Θ hE α => by
    obtain ⟨X, e⟩ := C.frame L Θ hE
    have h := ((endAll X K).1 k.1 k.2).1 α
    rwa [e] at h)
  have c := conductor_of_goodField EpsilonFactors₂.eqnApi EpsilonFactors₂.s_codim (EpsilonFactors₂.s_mass EpsilonFactors₂.s_codim) EpsilonFactors₂.s_zeta EpsilonFactors₂.herbrandIntegralFormula_holds M cq fd.rules fd.named fd.well k
  have th [RankinSelbergDefinitions.AdeleTopologyProperties K] := EpsilonFactors₂.three eQ (EpsilonFactors₂.base_of (unr ℚ) (whole eQ ℚ (unr ℚ) goodField_rat.1).1) K (EpsilonFactors₂.base_of (unr K) ws) k.1
  have eq [RankinSelbergDefinitions.AdeleTopologyProperties K] := equal EpsilonFactors₂.s_codim fd.rules fd.named fd.well fd.good k th.1 th.2.2 (EpsilonFactors₂.s_deep EpsilonFactors₂.s_lift K th.1.2.1) c
  have ev := everywhere F fd k fu.1 fu.2.1
  refine ⟨⟨i, u, fd.sph K k, a K k ws⟩, (fd.named K).1, fun R i' γ Y h => ?_, ⟨th.1.2.1.loc, th.2.1, th.2.2, fun R i' Y γ h p t v hv => ?_⟩, fun γ w => ?_, id, bc, fu, as,
    ⟨strongArtin fd k fu.1 fu.2.1 ws wf (cuspidal co), artinType fd k fu.1 fu.2.1 (ir K k) ev, ev⟩,
    fun K _ _ p t Y γ h o => ⟨fd.char K p t Y γ h o, fun v => fd.factor K p t v γ ((api K).sat Y γ h).1 o⟩, ok⟩
  · obtain ⟨a, a0, ha, e⟩ := c γ Y h
    refine ⟨a, a0, fun p t v hv => ?_, e⟩
    have := u _ R i i' p t γ ((api K).sat Y γ h).1
    rw [EpsilonFactors₂.codim_congr this, EpsilonFactors₂.artin_congr this]; exact ha p t v hv
  · rw [EpsilonFactors₂.artin_congr (u _ R i i' p t γ ((api K).sat Y γ h).1)]
    exact eq Y γ h p t v hv
  · have := Main.Top.s_Ra_adelesLocallyCompact K
    exact hasEquation fd ws th.2.2 eq w
end

section
open IntermediateField
theorem emb (M : GoodFieldModel.Model) (P : GoodFieldModel.RealPlace M) (n : P.Natural) : ∃ e : Qbar →+* ℂ,
    (∀ (K : Type) [Field K] [NumberField K] (x : M.Z) a, P.b K x a = e (M.gal x (M.ε K a))) ∧ ∀ w a, e (M.gal (P.ι w) a) = ac w (e a) := by
  have ex (K : Type) [Field K] [NumberField K] (η : K →+* Qbar) : ∃ x : M.Z, ∀ a, M.gal x (M.ε K a) = η a := by
    obtain ⟨s, hs⟩ := GeneralLinearForms.Langlands.exists_conj (M.ε K) η
    obtain ⟨x, rfl⟩ := M.onto s
    exact ⟨x, hs⟩
  choose X hX using ex
  have nf (S : Finset Qbar) : NumberField (adjoin ℚ (S : Set Qbar)) :=
    have := finiteDimensional_adjoin (K := ℚ) (S := (S : Set Qbar)) fun x _ => Algebra.IsIntegral.isIntegral x
    NumberField.of_module_finite ℚ _
  have up (K : Type) [Field K] [NumberField K] (y : M.Z) (F : IntermediateField ℚ Qbar) [NumberField F] (h : ∀ a, M.gal y (M.ε K a) ∈ F) (a : K) :
      P.b F (X F (algebraMap F Qbar)) ⟨_, h a⟩ = P.b K y a :=
    RingHom.congr_fun (n.comp K F (((M.gal y : Qbar →+* Qbar).comp (M.ε K)).codRestrict F h) _ y fun a => hX F _ _) a
  obtain ⟨e, he⟩ : ∃ e : Qbar → ℂ, ∀ (F : IntermediateField ℚ Qbar) [NumberField F] (a : F), e a = P.b F (X F (algebraMap F Qbar)) a := by
    refine ⟨fun a => have := nf {a}; P.b (adjoin ℚ (({a} : Finset Qbar) : Set Qbar)) (X (adjoin ℚ (({a} : Finset Qbar) : Set Qbar)) (algebraMap _ Qbar)) ⟨a, subset_adjoin _ _ (by simp)⟩, fun F _ a => ?_⟩
    have := nf {a.1}
    have le : adjoin ℚ (({a.1} : Finset Qbar) : Set Qbar) ≤ F := adjoin_le_iff.2 (by simp)
    refine (up _ _ F (fun b => by rw [hX]; exact le b.2) _).symm.trans ?_
    exact congrArg _ (Subtype.ext (hX _ _ _))
  have two (a b : Qbar) : ∃ (F : IntermediateField ℚ Qbar) (_ : NumberField F), a ∈ F ∧ b ∈ F := by
    classical
    exact ⟨_, nf {a, b}, subset_adjoin _ _ (by simp), subset_adjoin _ _ (by simp)⟩
  have all (K : Type) [Field K] [NumberField K] (x : M.Z) (a : K) : P.b K x a = e (M.gal x (M.ε K a)) := by
    let η : K →ₐ[ℚ] Qbar := ((M.gal x : Qbar →+* Qbar).comp (M.ε K)).toRatAlgHom
    have : NumberField η.fieldRange := NumberField.of_ringEquiv _ _ (AlgEquiv.ofInjectiveField η).toRingEquiv
    exact (up K x η.fieldRange (fun a => ⟨a, rfl⟩) a).symm.trans (he η.fieldRange _).symm
  refine ⟨⟨⟨⟨e, ?_⟩, fun a b => ?_⟩, ?_, fun a b => ?_⟩, all, fun w a => ?_⟩
  · obtain ⟨F, _, -⟩ := two 0 0
    exact (he F 1).trans (map_one _)
  · obtain ⟨F, _, ha, hb⟩ := two a b
    exact (he F (⟨a, ha⟩ * ⟨b, hb⟩)).trans ((map_mul _ _ _).trans (by rw [← he, ← he]))
  · obtain ⟨F, _, -⟩ := two 0 0
    exact (he F 0).trans (map_zero _)
  · obtain ⟨F, _, ha, hb⟩ := two a b
    exact (he F (⟨a, ha⟩ + ⟨b, hb⟩)).trans ((map_add _ _ _).trans (by rw [← he, ← he]))
  · obtain ⟨F, _, ha, -⟩ := two a a
    have := RingHom.congr_fun (n.act F (X F (algebraMap F Qbar)) w) ⟨a, ha⟩
    rw [RingHom.comp_apply, all, all, map_mul, AlgEquiv.mul_apply, hX] at this
    exact this
end

end GeneralLinearForms.GoodFieldModel.Stage

open scoped Classical in
theorem GeneralLinearForms.MainStatements₂.GoodField₂.s_stage [Footing] : GeneralLinearForms.MainStatements₂.GoodField₂.St_stage := by
  obtain ⟨M, ι, cq, P, x⟩ := GoodFieldModel.Stage.model Footing.core
  have fd := GoodFieldModel.localParametersOfInduction_holds GoodFieldModel.s_lrInd M
  have n := GoodFieldModel.s_nat M P fd
  obtain ⟨A, g, loc⟩ := GoodFieldModel.Stage.localAt Footing.core M cq P fd
  obtain ⟨c, names, act⟩ := GoodFieldModel.Stage.emb M P n
  refine ⟨⟨M, P, A, x, fd, n, g, loc, c, names, fun w a => ?_, MainStatements₂.Scene.flow_split M.Z⟩⟩
  rw [act, Twisted.ac]
  split_ifs with h h' h'
  exacts [rfl, (h' h).elim, (h h').elim, rfl]
