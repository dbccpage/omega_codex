import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.ClassSpace

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Polynomial

noncomputable section
namespace GeneralLinearForms.Newforms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂
open GeneralLinearForms.GodementJacquet (Mx TsF ex0 muM)
open GeneralLinearForms.LocalZetaFunction (LocalMatrixIntegral restrictToDetValuation TA ConjTransposeFourierTransform IsSimpleVector HasLevelAlong HasScalarZetaCoefficients Rep aJ Au)
open GeneralLinearForms.LocalLevelBound (IsFixedByLastRowCongruence Row IR)
open GeneralLinearForms.SpinorDefinitions (kv od TranslatedInnerProduct)
namespace Base
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ} {F : CuspEigenformOfRank k m} {v : Pl k}

theorem chr_le {χ : kv v → ℂ} {x : kv v} {ρ} (h : LocalZetaFunction.Chr χ ‖x‖) (h' : LocalZetaFunction.Chr χ ρ) : ‖x‖ ≤ ρ := not_lt.1 fun l =>
  let ⟨y, hy, n⟩ := h'.non x l; n (h.one _ (norm_mul x y ▸ mul_le_of_le_one_right (norm_nonneg _) hy))

theorem heckeAct_eq_finsupp_sum (ν : GL (Fin (m + 1)) (kv v) →₀ ℂ) (φ : G k (m + 1) → ℂ) : aJ v ν φ = ν.sum fun x c => c • R v x φ := by
  funext g
  rw [aJ, act, Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _, Finsupp.sum, Finsupp.sum, Finset.sum_apply]
  rfl

theorem spn_singleton_eq_span (φ : G k (m + 1) → ℂ) : spn {v} φ = Submodule.span ℂ (Set.range fun x => R v x φ) := by
  refine congrArg _ (Set.ext fun ψ => ⟨?_, ?_⟩)
  · rintro ⟨y, hy, rfl⟩
    exact ⟨gv v y, by rw [LocalCutoffOperators.on_eq (adelicAnalysis_aux_three_holds k _) hy, ((adelicAnalysis_aux_three_holds k _).jF v _).2.1]; rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, RecurrencesAndSeparation_Lib_co.on_jFin (adelicAnalysis_aux_three_holds k _) v x, rfl⟩

theorem span_singleton_le_of_stable {U} (h : F.Stable v U) {φ} (hφ : φ ∈ U) : spn {v} φ ≤ U := by
  rw [spn_singleton_eq_span, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  exact (h φ hφ).2 x

theorem local_span_stable {φ} (h : F.V φ) : F.Stable v (spn {v} φ) := fun _ hψ => ⟨V_of_mem_spn F h hψ, R_mem_spn hψ⟩

theorem bc {φ} (h : F.V φ) : ∃ b : AdelicBoundedContinuous k (m + 1), ⇑b = φ := by
  obtain ⟨ω, -, a⟩ := au F.eigen
  obtain ⟨c, C, b⟩ := (a φ h).1
  exact ⟨.ofNormedAddCommGroup φ c C b, rfl⟩

theorem proj : ∃ p : (G k (m + 1) → ℂ) →ₗ[ℂ] sp F, ∀ φ, F.V φ → (p φ : G k (m + 1) → ℂ) = φ :=
  let ⟨p, h⟩ := LinearMap.exists_extend (LinearMap.id (R := ℂ) (M := sp F)); ⟨p, fun φ hφ => congrArg Subtype.val (LinearMap.congr_fun h ⟨φ, hφ⟩)⟩

theorem row_iff {t : kv v} {κ : Matrix (Fin (m + 1)) (Fin (m + 1)) (kv v)} : Row v t κ ↔ ∀ b, ‖(κ - 1) (Fin.last m) b‖ ≤ ‖t‖ := by
  simp only [Row, Matrix.sub_apply, one_apply, eq_comm]

theorem fix {ϖ} (h : Unif v ϖ) (l : ℕ) (φ : G k (m + 1) → ℂ) : Fix v l φ ↔ IsFixedByLastRowCongruence v (ϖ.val ^ l) (finitePlaceEmbedding v) φ :=
  ⟨fun x => x ϖ h, fun x ϖ' h' κ hκ r => x κ hκ fun b => (r b).trans_eq (by rw [pow h, pow h'])⟩

theorem levelInvariant_of_fix {ϖ} (h : Unif v ϖ) {l : ℕ} {φ : G k (m + 1) → ℂ} (x : Fix v l φ) {t : kv v} (ht : ‖t‖ ≤ ‖ϖ.val ^ l‖) : HasLevelAlong v (finitePlaceEmbedding v) t φ :=
  fun κ hκ => x ϖ h κ hκ.1 fun b => (LocalLevelBoundSimpleVector.row_of hκ b).trans ht

theorem pow_le {ϖ} (h : Unif v ϖ) {l l' : ℕ} (le : l ≤ l') : ‖ϖ.val ^ l'‖ ≤ ‖ϖ.val ^ l‖ := by
  rw [pow h, pow h]
  exact inv_anti₀ (pow_pos (one_pos.trans (q1 v)) _) (pow_le_pow_right₀ (q1 v).le le)

theorem modulus {ϖ} (h : Unif v ϖ) (l : ℕ) : ∃ M : (Ad k)ˣ, pv v M.val = ϖ.val ^ l :=
  (s_LocalZetaFunction_modulusWithGivenComponent k v _ (pow_ne_zero l ϖ.ne_zero) (by simpa using pow_le h l.zero_le)).imp fun _ x => x.2

end Base
open Base HermiteNormalFormExistence

theorem s_base : St_base := fun k _ _ _ m F v L => by
  obtain ⟨ω, n, a⟩ := au F.eigen
  obtain ⟨p, hp⟩ := proj (F := F)
  have C := adelicAnalysis_aux_three_holds k
  have lj := s_LocalZetaFunction_levelIffLocalLevel k v (m + 1)
  have pi := fun x y z (hx : F.V x) (hy : F.V y) (hz : F.V z) => s_LocalZetaFunction_St_pi k (m + 1) ω x y z m.succ_pos n (a x hx) (a y hy) (a z hz)
  have her : ∀ φ φ', F.V φ → F.V φ' → conj (TranslatedInnerProduct φ φ' 1) = TranslatedInnerProduct φ' φ 1 := fun φ φ' h h' => by simpa using (pi φ φ φ' h h h').2.2.1 1
  have ad : ∀ x y z : sp F, TranslatedInnerProduct (x + y).1 z.1 1 = TranslatedInnerProduct x.1 z.1 1 + TranslatedInnerProduct y.1 z.1 1 := fun x y z => by simpa using congrFun ((pi _ _ _ x.2 y.2 z.2).2.1 1) 1
  have sm : ∀ (c : ℂ) (x z : sp F), TranslatedInnerProduct (c • x).1 z.1 1 = c • TranslatedInnerProduct x.1 z.1 1 := fun c x z => by
    simpa [PoleOrderIdentity.pairing_zero_left₂] using congrFun ((pi _ _ _ x.2 (.inl rfl) z.2).2.1 c) 1
  have k1 : ∀ t κ, κ ∈ KO v (m + 1) ∧ Row v t κ.val ↔ CongruenceMatrixGroup ‖t‖ κ := fun t κ => and_congr (((C _).ko v κ).trans (by simp only [IntegralMatrixGroup, HasIntegralEntries₆, forall_and])) row_iff
  exact {
    q1 := q1 v
    pow := pow L.unif
    dif D hD := have χ := (FunctionalEquationGrowth.chrD (adelic_analysis_basis_statement k) (adelic_analysis_additive_character k).1 D hD v).1; (chr_le χ L.dif.2).antisymm (chr_le L.dif.2 χ)
    ne := ne F
    sub := ⟨_, stable F v, fun _ => .rfl⟩
    au := ⟨ω, n, a⟩
    lev := by
      rintro φ (rfl | h)
      · exact .of_forall fun _ _ _ _ => rfl
      obtain ⟨t, t0, ht⟩ := LocalLevelTopDegree.lev_cl (v := v) s_LocalZetaFunction_levelIffLocalLevel _ _ h
      filter_upwards [(tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (q1 v))).eventually_le_const (norm_pos_iff.2 t0)] with l hl κ hκ
      exact ht κ ⟨hκ.1, fun a b => (hκ.2 a b).trans ((pow L.unif l).trans_le hl)⟩
    mem φ ψ := by simp only [spn_singleton_eq_span, heckeAct_eq_finsupp_sum, Finsupp.mem_span_range_iff_exists_finsupp, eq_comm]
    local_span_stable φ h := ⟨LocalLevelBoundSimpleVector.self_mem_translateSpan₃ _ φ, local_span_stable h⟩
    spanLeOfStable _ h _ := span_singleton_le_of_stable h
    existsWhittakerLinearMap c := by
      obtain ⟨T, -, hT⟩ := (s_Rw_St_co1 k (m + 1) c).clm 0
      refine ⟨LinearMap.comp ⟨⟨fun x : sp F => co c 0 x.1, fun x y => ?_⟩, fun r x => ?_⟩ p, fun φ h => congrArg (co c 0) (hp φ h)⟩
      · obtain ⟨b, hb⟩ := bc x.2
        obtain ⟨b', hb'⟩ := bc y.2
        rw [Submodule.coe_add, ← hb, ← hb', ← BoundedContinuousFunction.coe_add, ← hT, ← hT, ← hT, map_add]; rfl
      · obtain ⟨b, hb⟩ := bc x.2
        show co c 0 (r • x.1) = r • co c 0 x.1
        rw [← hb, ← hT, show r • ⇑b = ⇑(r • b) from rfl, ← hT, map_smul]; rfl
    eq_zero_of_whittaker_eq_zero c hc φ h z := by
      obtain ⟨b, rfl⟩ := bc h
      refine h.elim id fun h => ?_
      exact ((s_Rw_St_co4 k _ c b hc ((adelicAnalysis_cusp_holds k _ _).1 h.1)).2 (fun e => h.1.ne (by rw [e]; rfl)) z).elim
    whittaker_translate c x φ := funext ((s_Rw_St_co1 k (m + 1) c).rt 0 φ _)
    inner := ⟨(LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (fun x y => TranslatedInnerProduct (p x).1 (p y).1 1) (fun x y z => by rw [map_add, ad]) (fun c x z => by rw [map_smul, sm]; rfl)
      (fun x y z => by rw [map_add, ← her _ _ (p y + p z).2 (p x).2, ad, map_add, her _ _ (p y).2 (p x).2, her _ _ (p z).2 (p x).2])
      fun c x y => by rw [map_smul, ← her _ _ (c • p y).2 (p x).2, sm, smul_eq_mul, map_mul, her _ _ (p y).2 (p x).2]; rfl),
      fun φ φ' h h' => by rw [LinearMap.mk₂'ₛₗ_apply, hp φ h, hp φ' h']⟩
    herm φ φ' h h' := ⟨her φ φ' h h', fun x => by have := (pi φ φ φ' h h h').2.2.2.2.2 (finitePlaceEmbedding v x) 1; rwa [mul_one, mul_inv_cancel] at this⟩
    pos φ h h0 := by
      have e := (conj_eq_iff_re.1 (her φ φ h h)).symm
      have := (pi φ φ φ h h h).2.2.2
      exact ⟨_, this.1.lt_of_ne fun z => h0 (this.2.1 (by rw [e, ← z]; rfl)), e⟩
    grp l := ⟨⟨⟨⟨{κ | CongruenceMatrixGroup ‖L.ϖ.val ^ l‖ κ}, CongruenceMatrixGroup.mul⟩, ⟨HasIntegralEntries₆.one, HasIntegralEntries₆.one⟩, fun b => by simp⟩, CongruenceMatrixGroup.inv⟩, fun κ => (k1 _ κ).symm⟩
    fix := fix L.unif
    fix_sub l := ⟨⟨⟨⟨{φ | Fix v l φ}, fun h h' ϖ u κ x y g => congrArg₂ (· + ·) (h ϖ u κ x y g) (h' ϖ u κ x y g)⟩, fun _ _ _ _ _ _ => rfl⟩,
      fun c _ h ϖ u κ x y g => congrArg (c • ·) (h ϖ u κ x y g)⟩, fun _ => .rfl⟩
    fix_mono l l' φ le h ϖ u κ x y := h ϖ u κ x fun b => (y b).trans (pow_le u le)
    fix_lev l φ h := by
      refine ⟨levelInvariant_of_fix L.unif h le_rfl, fun κ hκ g => ?_, fun M hM => ⟨fun x hx qs => h _ L.unif x hx fun b => ?_, (lj M φ).2 (levelInvariant_of_fix L.unif h hM)⟩⟩
      · obtain ⟨M, hM⟩ := modulus L.unif l
        have := LocalHeckeEigenvalue₂.k1_up reductionTheory_matrix_holds M hκ
        rw [LocalHeckeEigenvalue₂.adelicBlockEmbed_localEmbed adelicAnalysis_aux_three_holds]
        exact h _ L.unif _ this.1 (row_iff.2 (hM ▸ this.2)) g
      · simp [qs (Fin.last m) b le_rfl b.le_last, eq_comm]
    simple := by
      rintro _ ⟨φ, M, h, hM, s, rfl⟩
      refine ⟨(Submodule.ne_bot_iff _).2 ⟨φ, LocalLevelBoundSimpleVector.self_mem_translateSpan₃ _ φ, h.1.ne⟩, local_span_stable (.inr h), fun ψ hψ h0 =>
        (IwahoriHeckeLinearity.translateSpan_le_of_mem₃ _ _ _ hψ).antisymm (IwahoriHeckeLinearity.translateSpan_le_of_mem₃ _ _ _ (s_LocalLevelBound_St_irr k v _ φ M h hM s ψ hψ h0)), fun l => ?_⟩
      obtain ⟨N, hN⟩ := modulus L.unif l
      have := s_WhittakerRays_St_adm1 k F.f φ {v} N h
      exact Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {ψ | ψ ∈ spn {v} φ ∧ Lev ({v} : Finset (Pl k)) N ψ})
        (Submodule.span_mono fun ψ x => ⟨x.1, by rw [Finset.coe_singleton]; exact (lj N ψ).2 (levelInvariant_of_fix L.unif x.2 (hN ▸ le_rfl))⟩) }

end GeneralLinearForms.Newforms
