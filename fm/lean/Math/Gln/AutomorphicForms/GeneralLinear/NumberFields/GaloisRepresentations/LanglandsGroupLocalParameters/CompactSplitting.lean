import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.LanglandsGroupLocalParameters.Main

open NumberField Filter RamanujanSelberg
open GaussianFoundations LanglandsGroupTheory
open GaussianFoundations.Motives (Qbar)
open Automorphic (ind)
open Automorphic.Curve (extend)

noncomputable section
namespace GeneralLinearForms.Langlands

def Compact (D : LocalLanglandsTheory.Datum) : Prop := ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : CompactSpace G) (_ : TopologicalSpace.MetrizableSpace G)
  (_ : T2Space G) (f : D.Z ≃ₜ* Multiplicative ℝ × G),
    (∀ (p : Nat.Primes) σ (n : ℤ) c, LocalLanglandsTheory.Deg (D.P p) p σ n → (f (D.w p σ * D.s p c)).1.toAdd = n * Real.log p) ∧
    (∀ u : ℂˣ, (f (D.ι u)).1.toAdd = Real.log (‖(u : ℂ)‖ ^ 2)) ∧ (f D.j).1.toAdd = 0

def split (Z : Flow) : Z ≃ₜ* Multiplicative ℝ × Z.ker where
  toFun z := (.ofAdd (Z.pos z), ⟨Z.phase z, Z.mem_ker.2 (Z.pos_phase z)⟩)
  invFun x := Z.real x.1.toAdd * x.2
  left_inv z := Z.real_mul_phase z
  right_inv x := by
    have : Z.pos (Z.real x.1.toAdd * x.2) = x.1.toAdd := by rw [Z.pos_mul, Z.pos_real, Z.mem_ker.1 x.2.2, add_zero]
    refine Prod.ext (congrArg Multiplicative.ofAdd this) (Subtype.ext ?_)
    change Z.phase _ = _
    rw [Z.phase_apply, this, Z.real_neg, inv_mul_cancel_left]
  map_mul' z z' := Prod.ext (congrArg Multiplicative.ofAdd (Z.pos_mul z z')) (Subtype.ext (map_mul Z.phase z z'))
  continuous_toFun := (continuous_ofAdd.comp Z.continuous_pos).prodMk (Z.continuous_phase.subtype_mk _)
  continuous_invFun := (Z.continuous_real.comp (continuous_toAdd.comp continuous_fst)).mul (continuous_subtype_val.comp continuous_snd)

section
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.Main.Top

theorem compact {M : Model} {dg : St_deg} {P : RealPlace M} {e he} (a : ∀ p g, M.Z.pos (M.j p g) = QuaternionForms.WeilGroup.deg g.1 * Real.log p)
    (b : ∀ w, M.Z.pos (P.ι w) = QuaternionForms.WeilReal.pos w) : Compact (datum dg P e he) := by
  refine ⟨M.Z.ker, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, split M.Z, fun p σ n c h => ?_, fun u => ?_, ?_⟩
  · obtain ⟨w, rfl, rfl⟩ := of_deg dg h
    change M.Z.pos (wOf M p _ * M.j p (1, _)) = _
    rw [wOf_res M dg, ← map_mul, a, Prod.fst_mul, mul_one]
  · refine (b (bar u)).trans ?_
    rw [QuaternionForms.WeilReal.pos, bar_val]
    congr 1
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Complex.sq_norm, Complex.normSq_apply]
    simp; ring
  · refine (b quaternionJ₃).trans ?_
    simpa using pos_j_bar (u := 1) (t := 0) (by simp)

theorem real_pos (us : St_usual) (me : St_mean) (wt : AllWeakTransfers) (h : ∀ (K : Type) [Field K] [NumberField K], Main.Everywhere K ∧
    ∀ (L : Lin) [World L] [Integers.Large L] (Θ : Integers.Theta L), Equipped L → ∀ α : Sys K, Represents Θ α ↔ IsWeaklyAutomorphic α)
    (np : ∀ (K : Type) [Field K] [NumberField K], FiniteCoverTheory.Statement.Always fun _ N ι => ∀ Λ : Labels N K, Link.InfinitePlacesLabelled Λ ι) :
    ∃ (M : Model) (P : RealPlace M), Weak M ∧ (∀ p g, M.Z.pos (M.j p g) = QuaternionForms.WeilGroup.deg g.1 * Real.log p) ∧ ∀ w, M.Z.pos (P.ι w) = QuaternionForms.WeilReal.pos w := by
  obtain ⟨L₀, _, _, ⟨Θ⟩, hE⟩ := LanglandsGroupTheory.Main.equipped_exists
  obtain ⟨Z, N, hA⟩ := (LanglandsGroupTheory.Main.theorem4 L₀ Θ).2
  obtain ⟨L, _, _, _, S, hE, -, nm⟩ := FiniteCoverTheory.Join.exists_stage hE hA
  have := S.ground.large
  obtain ⟨ι, hι⟩ := FiniteCoverTheory.Main.setting.infinite S.E.toCover hE
  obtain ⟨_, j, e, je, pos_j_eq_deg_mul_log, jfr, eqn⟩ := us L Z S hE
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
  choose b hb using fun (K : Type) [Field K] [NumberField K] => np K hE S.absolute hι (Λ K)
  refine ⟨⟨Z, S.T.galois, S.T.toFrobenius.5, j, e, je, fun K _ _ => (algebraMap (k K) Qbar).comp (ε K).symm.toRingHom, fun K _ _ => (Λ K).group,
    fun K _ _ z => ((hΛ K).1 z).trans (ε K).symm.surjective.forall, fun K _ _ => (Λ K).2, fun K _ _ => (Λ K).IsFrob, fun K _ _ => (Λ K).eventually_exists,
    fun K _ _ => Mod.frobenius (hΛ K), fun K _ _ φ d hd => (FormsAsCovers.Close.exists_represents (Λ K) hd).imp fun _ a => ⟨⟨d, hd⟩, a.2⟩, aut,
    fun K _ _ φ γ t p w hw => ?_, fun K _ _ => (h K).1, wt⟩, ⟨ι, b, fun K _ _ φ γ l t hl x ζ => ?_, fun K _ _ φ γ t => ?_⟩,
    fun K _ _ _ _ _ a b => ind_eq_of (Λ K) a b, pos_j_eq_deg_mul_log, hι.choose_spec.2.pos⟩
  rotate_left
  · obtain ⟨⟨d, hd⟩, hγ⟩ := t
    obtain ⟨ρ, c, eρ⟩ := Automorphic.isChar_iff.1 hd
    have m : x⁻¹ * ι (eW ζ) * x ∈ (Λ K).group := by simpa using FiniteCoverTheory.Join.conj_mem (Λ K).2 (ι.comp FiniteCoverTheory.toWeil) x⁻¹ (expUnit₃ ζ)
    have := hb K d ⟨ρ, c⟩ γ l (hγ.mono fun v a u hu => Mod.ps_inj fun j => (uni_pow _ j).trans <| by
      rw [← a u hu j, ← eρ, map_pow]; rfl) hl x ζ ⟨_, m⟩ rfl
    rw [tx, ← this, Automorphic.Curve.extend, dite_eq_left m, ← eρ]
    exact (by simpa using (uni_pow (ρ ⟨_, m⟩) 1).symm : (ρ ⟨_, m⟩).val.trace = (ρ ⟨_, m⟩).val.charpoly.roots.sum)
  · obtain ⟨ψ, eψ, ⟨n, hn⟩, fr⟩ := Mod.induce (Λ K) t
    obtain ⟨π, c, eπ⟩ := Automorphic.isChar_iff.1 hn
    obtain ⟨μ, hμ, cp⟩ := (hι.completes (.of_forall (isFrobenius_frob _))).out ⟨π, c⟩
    obtain ⟨wa, -⟩ := ((inverseRootsTwistInduction_holds K).2 (api K)).2 (api ℚ) (wt ℚ K).1 γ ((aut K γ).2 ⟨φ, t⟩)
    obtain ⟨_, u⟩ := (cuspidalSumRulesImplication_holds (dirichletMeanRulesImplication_holds s_chr) s_chr ℚ).tm _ wa
    refine ⟨μ, by rw [← eψ]; exact (funext fun w => eπ (ι w)) ▸ hμ, hμ.re_nonneg, _, cp, ?_⟩
    filter_upwards [fr, (s_deg (dirichletMeanRulesImplication_holds s_chr) ℚ).evP _ u] with p a u v hv
    refine vandermonde_moment_uniqueness.2 _ _ (fun h => (Multiset.mem_add.1 h).elim (fun h => by simpa using s_uni _ _ 0 h) fun h => by simpa using (u v hv).2 0 h) fun j hj => ?_
    refine (uni_pow _ j).trans (Eq.trans ?_ ((a ⟨j, hj⟩).trans (((inverseRootsTwistInduction_holds K).1 γ p ⟨j, hj⟩).symm.trans (Mod.sm_eq_ps_of_mem_asIdeal _ hv j))))
    rw [← eπ, map_pow]; rfl
  obtain ⟨ψ, eψ, ⟨n, hn⟩, fr⟩ := Mod.induce (Λ K) t
  obtain ⟨tr, fr'⟩ := Mod.isLogDerivTerms_and_eventually_eq_frobenius pos_j_eq_deg_mul_log jfr eqn XT X1 XF hn
  obtain ⟨wa, li⟩ := ((inverseRootsTwistInduction_holds K).2 (api K)).2 (api ℚ) (wt ℚ K).1 γ ((aut K γ).2 ⟨φ, t⟩)
  rw [← eψ, ← li]
  refine me p (X p) (XF p) (ψ.comp (j p)) n _ (hn.comp (j p).toMonoidHom (j p).continuous) ?_ fun m => ?_
  · obtain ⟨_, _, -, -, po⟩ := (api ℚ).ex _ wa w
    simpa using po 0
  · exact (s_cmp s_refl (api ℚ) _ _ wa tr ((fr.and fr').mono fun p a m => ((a.2 m).trans (a.1 m)).trans ((inverseRootsTwistInduction_holds K).1 γ p m).symm) p m).trans (Mod.sm_eq_ps_of_mem_asIdeal _ hw m)

end

open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.Descent GeneralLinearForms.MainTheorems₃ in
theorem tiedCompact : AdelicTransferComparison.Transfers → ∃ D : LocalLanglandsTheory.Datum, D.IsLanglands ∧ LocalParameterCompatibility D ∧ Compact D := fun t => by
  have pot := MainTheorems₃.potential t
  have o := analytic t
  have e := (conclusionsOfTransfersAndPotential₂ t pot).2.2.2
  obtain ⟨M, P, wk, jp, ip⟩ := real_pos s_usual s_mean (AdelicTransferComparison.toBoth t).2 (base t pot) fun K _ _ _ _ _ _ _ _ _ hE hA hι Λ => ((e K).2.1.1 hE hA hι Λ).1
  obtain ⟨G⟩ := frame t pot
  have h := liftingCondition M
  have fu : Functorial M.fam := functorial_of wreathRulesAndCycleRepresentatives_holds s_dec s_par s_cls s_sat Twisted.s_fac Twisted.s_inf G M
  have n := s_nat s_weil M P h
  obtain ⟨A, g, a⟩ := s_arch s_shifts (fun K _ _ => (o.riemann K).2.1) M P h n
  have fi : FunctorialInf A := s_exInf_of wreathRulesAndCycleRepresentatives_holds s_dec s_cls s_sat M P A h n g
  obtain ⟨c, hb, he⟩ := s_emb M P n
  exact ⟨datum s_deg' P c he, fun K _ _ => laws h (unique M wk) n (hb K) g (a K) (artinType fu fi (fun E _ _ _ => (o.transfers K E).2) (e K).2.1.2.2.1 (e K).2.1.2.2.2),
    datum_compatibility h n hb g a (Local.endRec M) (archimedeanParameterUniqueness_holds s_weil s_shifts fun K _ _ => (h.rules K).1), compact jp ip⟩

end GeneralLinearForms.Langlands
