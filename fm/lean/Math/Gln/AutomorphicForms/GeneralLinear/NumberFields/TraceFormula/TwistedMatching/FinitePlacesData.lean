import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedMatching.LocalData
import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.TraceComparison
import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.TwistedConjugation

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix MeasureTheory Topology Polynomial
open scoped Classical ComplexConjugate ENNReal NNReal Pointwise ContDiff Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.TwistedTrace
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg GeneralLinearForms.Main.Top
open GeneralLinearForms.JacquetLanglandsSteinberg hiding Splits
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi SimpleSupercuspidalTypeProps IsPositiveScalarInvariant mu0)
open GeneralLinearForms.NoTransfers (nrm Cyc Splits Eta)
open RamanujanBound.Statement (HasSatake)
open Module (finrank)
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] {m : ℕ} (X : CyclicTwistData k K)

theorem CyclicTwistData.pow_s (a : ℕ) (x : G K m) : (glInfiniteComponent x = 1 → glInfiniteComponent ((X.τ m ^ a) x) = 1) ∧ ∀ v, mp (ProjectionToCompletionsAbove v) ((X.τ m ^ a) x) = mp (X.sv v ^ a) (mp (ProjectionToCompletionsAbove v) x) := by
  induction a with
  | zero => exact ⟨id, fun v => Units.ext (Matrix.ext fun _ _ => rfl)⟩
  | succ a ih =>
    rw [pow_succ', Monoid.End.coe_mul, Function.comp_apply]
    exact ⟨fun h => (X.ginf_mp_s _).trans (by rw [ih.1 h, map_one]), fun v => (X.mPv_s v _).trans (by rw [ih.2, pow_succ', RingHom.mul_def, mp_mp])⟩
theorem comm_of {x y : G K m} (i : glInfiniteComponent y = 1) (h : ∀ w, gv w x = 1 ∨ gv w y = 1) : Commute x y :=
  (adelicAnalysis_aux_three_holds K m).ext _ _ (by simp [i]) fun w => by rcases h w with h | h <;> simp [h]
theorem CyclicTwistData.mp_Pv_jFin_lo {v : Pl k} (w : ∀ v : Pl k, Ov K v) (x : AdicGeneralLinear v m) (v') : mp (ProjectionToCompletionsAbove v') (finitePlaceEmbedding (w v).1 (X.lo (w v) x)) = X.at (w v') (gv v' (finitePlaceEmbedding v x)) := by
  by_cases e : v' = v
  · subst e; rw [((adelicAnalysis_aux_three_holds k m).jF _ _).2.1]; rfl
  · rw [((adelicAnalysis_aux_three_holds k m).jF _ _).2.2 _ e, map_one]
    exact ext_componentAbove fun w' => (((adelicAnalysis_aux_three_holds K m).jF _ _).2.2 _ fun h => e (by rw [← w'.2, h, (w v).2])).trans (map_one _).symm
theorem CyclicTwistData.irr {u : Pl k} (h : Splits K u) (w : Ov K u) {δ : GL (Fin m) K} {z : AdicGeneralLinear u m} (c : IsConj (gv w.1 (rat δ)) (X.lo w z)) (i : Irreducible z.val.charpoly) :
    Irreducible δ.val.charpoly := by
  refine (charpoly_monic _).irreducible_of_irreducible_map ((pv w.1).comp (algebraMap K (Ad K))) _ ?_
  rw [← charpoly_map]
  have : Irreducible (z.val.map (X.loc w.1 u w.2)).charpoly := by
    rw [charpoly_map]
    exact (MulEquiv.irreducible_iff (mapEquiv (RingEquiv.ofBijective _ (X.iso' u h w).1))).2 i
  exact (congrArg Irreducible (TwistedConjugation₄.charpoly_eq_of_isConj c)).mpr this

theorem localData_at_finite_places (go : St_good X) (ba : St_bad X) {u : Pl k} {δ ϖ J χ g} {φ : G k m → ℂ} (su : Splits K u) (Y : SimpleSupercuspidalTypeProps (m := m) u δ ϖ J χ g) (φv : IsBoundedInvariantOfLevel φ) (eq : Eqv u δ ϖ φ)
    (w₀ : ∀ v : Pl k, Ov K v) : ∃ Q : Pl k → Prop, (∀ᶠ v in cofinite, Q v) ∧ ∀ v, ∃ B c, ∃ D : TwistedLocalData X (w₀ v) B c, (∀ x ∈ B, ∀ g, φ (g * finitePlaceEmbedding v x) = c x * φ g) ∧
      (v ≠ u → c = ind B ∧ (Q v → D.Std)) ∧ (v = u → HEq B J ∧ HEq c (Set.indicator J χ)) := by
  have A := adelicAnalysis_aux_three_holds k m
  have χ1 : χ 1 = 1 := by simpa [Y.neg.2] using (Y.mul _ Y.neg.1).2.2 _ Y.neg.1
  have oJ := J.isOpen_of_mem_nhds (mem_of_superset (Y.top.2.mem_nhds Y.neg) fun _ h => h.1)
  have LJ : IsLocalSubgroupCharacter J (Set.indicator J χ) := by
    have mu : ∀ κ ∈ J, ∀ y, Set.indicator J χ (κ * y) = χ κ * Set.indicator J χ y ∧ Set.indicator J χ (y * κ) = χ κ * Set.indicator J χ y := fun κ hκ y => by
      by_cases h : y ∈ J
      · simp [h, mul_mem hκ h, mul_mem h hκ, (Y.mul _ hκ).2.2 _ h, (Y.mul _ h).2.2 _ hκ, mul_comm]
      · simp [h, mul_mem_cancel_left hκ, mul_mem_cancel_right hκ]
    refine ⟨⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_, _, Y.top.1, Set.support_indicator_subset⟩, fun _ h => Set.support_indicator_subset h,
      fun κ hκ => by rw [Set.indicator_of_mem hκ]; exact ⟨(Y.mul _ hκ).1, mu κ hκ⟩⟩
    filter_upwards [(Y.top.2.preimage (continuous_const_mul x⁻¹)).mem_nhds (x := x) (by simp [χ1])] with y hy
    simpa [hy.2] using (mu _ hy.1 x).2
  obtain ⟨M, -, lv⟩ := φv.2.2.2.2
  obtain ⟨Q, hQ, ex⟩ := exists_twistedLocalData_standard_cofinite X go ba w₀ (fun v => (Proofs₂.ConvolutionKernelExistence.FiniteLevelSubgroup A M).comap (finitePlaceEmbedding v))
    (fun v => ((Proofs₂.ConvolutionKernelExistence.isClopen_HM A M).isOpen.preimage (Proofs₂.SphericalFunctionSplitting.cj (adelic_analysis_basis_statement k) v)).mem_nhds (by simp))
    ((ae_unit M).mono fun v hv x hx => (Proofs₂.ConvolutionKernelExistence.mem_HM_iff A).2 fun v' => by
      by_cases e : v' = v
      · subst e; rw [(A.jF _ _).2.1]; exact hv x hx
      · simp [(A.jF _ _).2.2 _ e])
  refine ⟨Q, hQ, fun v => ?_⟩
  by_cases e : v = u
  · subst e
    obtain ⟨D, -⟩ := exists_twistedLocalData_of_splits X su (w₀ v) Y.top.1 oJ LJ
    exact ⟨_, _, D, fun x hx g => let ⟨a, h⟩ := (Y.mem x).1 hx; by rw [Set.indicator_of_mem hx, Y.val a x h, eq a x g h], fun n => (n rfl).elim, fun _ => ⟨.rfl, .rfl⟩⟩
  · obtain ⟨B, le, D, h⟩ := ex v
    refine ⟨B, _, D, fun x hx g => ?_, fun _ => ⟨rfl, h⟩, fun n => (e n).elim⟩
    have := lv _ g (le hx)
    rw [Proofs₂.ConvolutionKernelExistence.fp, (A.jF _ _).1, map_one, inv_one, one_mul] at this
    rw [this, ind_one hx, one_mul]

theorem s_fin (go : St_good X) (ba : St_bad X) (gl : St_glue X) (ei : St_eis k) : St_fin X := by
  intro m hm u u' δ ϖ J χ g φ su hϖ Y φv eq
  have A := adelicAnalysis_aux_three_holds k m
  have A' := adelicAnalysis_aux_three_holds K m
  replace ei := ei m hm u δ ϖ J χ g hϖ Y
  obtain ⟨w₀, rfl⟩ : ∃ w₀ : ∀ v : Pl k, Ov K v, w₀ u = u' := ⟨Function.update (fun v => (X.fib v).2.some) u u', Function.update_self ..⟩
  obtain ⟨Q, hQ, this⟩ := localData_at_finite_places X go ba su Y φv eq w₀
  choose B c D tφ off on using this
  obtain rfl := eq_of_heq (on u rfl).1
  have cu := eq_of_heq (on u rfl).2
  have sd : ∀ᶠ v in cofinite, (D v).Std := (hQ.and (eventually_cofinite_ne u)).mono fun v h => (off v h.2).2 h.1
  have hc := sd.mono fun _ h => h.1.2
  have hc' := sd.mono fun _ h => h.2.1
  have hF := sd.mono fun _ h => h.2.2.1
  have S := isSystem_localComponent (E := k) (m := m)
  have S' := isSystem_projectionToCompletionsAbove (E := K) (m := m) k
  obtain ⟨ι, ιi, ιv⟩ : ∃ ι : G k m →* G K m, (∀ y, glInfiniteComponent (ι y) = 1) ∧ ∀ y v, mp (ProjectionToCompletionsAbove v) (ι y) = X.at (w₀ v) (gv v y) := by
    choose f a b using fun y : G k m => mPv_ex 1 _ ((A.ae y).mono fun v h => X.singlePlace_mem_integralGLAbove (w₀ v) h)
    exact ⟨.mk' f fun x y => mPv_ext (k := k) (by simp [a]) fun v => by simp only [b, map_mul], a, b⟩
  have ιj : ∀ x, finitePlaceEmbedding (w₀ u).1 (X.lo (w₀ u) x) = ι (finitePlaceEmbedding u x) := fun x => mPv_ext (k := k) (by rw [ιi, (A'.jF _ _).1]) fun v => by rw [ιv, X.mp_Pv_jFin_lo]
  obtain ⟨H, hH⟩ : ∃ H : Subgroup (G k m), ∀ y, y ∈ H ↔ glInfiniteComponent y = 1 ∧ ∀ v, ¬(v ≠ u ∧ Splits K v) → gv v y = 1 :=
    ⟨glInfiniteComponent.ker ⊓ ⨅ v, ⨅ _ : ¬(v ≠ u ∧ Splits K v), (gv v).ker, fun y => by simp only [Subgroup.mem_inf, Subgroup.mem_iInf]; rfl⟩
  have Hv := fun y : H => ((hH _).1 y.2).2
  have Hu := fun y => Hv y u fun h => h.1 rfl
  choose ρ hρ using fun v => X.rot_at (m := m) (w₀ v)
  have τi := fun a y => (X.pow_s a (ι y)).1 (ιi y)
  have τv : ∀ a (y : H) v, mp (ProjectionToCompletionsAbove v) ((X.τ m ^ a) (ι y)) = X.at (ρ v a) (gv v y.1) := fun a y v => by
    rw [(X.pow_s a _).2, ιv]
    by_cases h : Splits K v
    · exact (hρ v h).2.2 a _
    · simp only [Hv y v fun a => h a.2, map_one]
  have cm : ∀ a x (y : H), (∀ v, v ≠ u ∧ Splits K v → cw (ρ v a) (mp (ProjectionToCompletionsAbove v) x) = 1) → Commute x ((X.τ m ^ a) (ι y)) := fun a x y h => comm_of (τi a y) fun w => by
    change _ ∨ cw (ovr k w) (mp (ProjectionToCompletionsAbove _) ((X.τ m ^ a) _)) = 1
    rw [τv, X.componentAbove_singlePlace_eq_ite]
    split_ifs with e
    · exact (em _).imp (fun s => by have := h (w.under (𝓞 k)) s; rwa [← e] at this) fun s => by rw [Hv y _ s, map_one]
    · exact .inr (map_one _)
  have fix := fun κ => type_all (κ := κ) φv (sd.mono fun _ h => h.1) tφ
  have lift : ∀ x : ∀ v, AdicGeneralLinear v m, (∀ v, v ≠ u ∧ Splits K v → x v ∈ B v) → ∃ κ : H, (∀ g, φ (g * κ) = φ g) ∧ ∀ v, v ≠ u ∧ Splits K v → gv v κ.1 = x v := fun x hx => by
    have b : ∀ v, (if v ≠ u ∧ Splits K v then x v else 1) ∈ B v := fun v => by split_ifs with h; exacts [hx v h, one_mem _]
    obtain ⟨κ, i, e⟩ := A.ex 1 _ (sd.mono fun v h => h.1.1.le (b v))
    refine ⟨⟨κ, (hH κ).2 ⟨i, fun v h => (e v).trans (ite_eq_right h)⟩⟩, fun g => ?_, fun v h => (e v).trans (ite_eq_left h)⟩
    rw [fix κ (fun v => e v ▸ b v) i, pr, finprod_eq_one_of_forall_eq_one fun v => ?_, one_mul]
    rw [e]; split_ifs with h
    exacts [by rw [(off v h.1).1, ind_one (hx v h)], (D v).chr.1.one]
  have sp : ∀ a (F : G K m → ℂ), (∀ y, F y ≠ 0 → ∀ v, Splits K v → mp (ProjectionToCompletionsAbove v) y ∈ (D v).B') → JacquetLanglandsSteinberg.Splits H.subtype φ (MonoidHom.comp (X.τ m ^ a) (ι.comp H.subtype)) F := fun a F h y hy => by
    choose! x hx e using fun v (s : v ≠ u ∧ Splits K v) => ((D v).sp s.2).2.2.1 _ (h y hy v s.2) (ρ v a)
    obtain ⟨κ, f, e'⟩ := lift x hx
    exact ⟨y * ((X.τ m ^ a) (ι κ))⁻¹, κ, (inv_mul_cancel_right ..).symm, f, fun b => cm a _ b fun v s => by
      rw [map_mul, map_inv, map_mul, map_inv, τv, X.componentAbove_singlePlace_eq_ite, ite_eq_left rfl, e' v s, e v s, mul_inv_cancel]⟩
  have yu : ∀ y : H, gv u ((finitePlaceEmbedding u g)⁻¹ * y.1) = g⁻¹ := fun y => by rw [map_mul, Hu, map_inv, (A.jF _ _).2.1, mul_one]
  have yi : ∀ y : H, (finitePlaceEmbedding (w₀ u).1 (X.lo (w₀ u) g))⁻¹ * ι.comp H.subtype y = ι ((finitePlaceEmbedding u g)⁻¹ * y.1) := fun y => by rw [ιj, map_mul, map_inv]; rfl
  refine ⟨⟨H, ι.comp H.subtype, _, _, _, _, pr (fun v => mp (ProjectionToCompletionsAbove v)) fun v => (D v).F', {t | ∀ v, mp (ProjectionToCompletionsAbove v) t ∈ (D v).C},
    ⟨S.chr hc fun v => (D v).chr.1, S'.chr hc' fun v => (D v).chr.2.1, S'.fn hF fun v => (D v).chr.2.2.1,
      fun κ hκ t => S'.mul hF hc' fun v => by rw [map_mul, (D v).chr.2.2.2 _ (Subgroup.mem_iInf.1 hκ v)]⟩, fun x hx => ?_,
    fun κ hκ => fix κ (Subgroup.mem_iInf.1 hκ), fun y => finprod_congr fun v => ?_, fun y => ⟨((hH _).1 y.2).1, ιi _⟩, ⟨fun y hy => ?_, fun a _ =>
      ⟨sp a _ fun y hy v _ => (D v).chr.2.1.mem _ (S'.ne hc' hy v), sp a _ fun y hy v s => (D v).chr.2.1.mem _ (((D v).sp s).1 ▸ S'.ne hF hy v)⟩⟩,
    fun a ha y => ⟨cm a _ y fun v s => by rw [ιj, ιv, (A.jF _ _).2.2 _ s.1, map_one, map_one], fun h0 y' => cm a _ y fun v s =>
      (congrArg _ (ιv _ v)).trans (by rw [X.componentAbove_singlePlace_eq_ite, ite_eq_right ((hρ v s.2).2.1 a ha h0), map_one])⟩, fun v n s w => ?_, fun y => ⟨fun γ x h => ?_, fun γ t h => ?_⟩, fun CE a ce => ?_⟩⟩
  · have t : ∀ v, gv v (finitePlaceEmbedding u x) ∈ B v ∧ mp (ProjectionToCompletionsAbove v) (ι (finitePlaceEmbedding u x)) ∈ (D v).B' ∧ (D v).c' (mp (ProjectionToCompletionsAbove v) (ι (finitePlaceEmbedding u x))) = c v (gv v (finitePlaceEmbedding u x)) ∧
        ∀ t, (D v).F' (t * mp (ProjectionToCompletionsAbove v) (ι (finitePlaceEmbedding u x))) = (D v).c' (mp (ProjectionToCompletionsAbove v) (ι (finitePlaceEmbedding u x))) * (D v).F' t := fun v => by
      rw [ιv]
      by_cases e : v = u
      · subst e
        obtain ⟨a, b, -⟩ := (D v).sp su
        rw [(A.jF _ _).2.1, a]
        exact ⟨hx, (b x hx).1, (b x hx).2, fun t => (((D v).chr.2.1.mul _ (b x hx).1).2 t).2⟩
      · simp [(A.jF _ _).2.2 _ e, (D v).chr.1.one, (D v).chr.2.1.one]
    have e : pr (fun v => gv v) c (finitePlaceEmbedding u x) = χ x := (finprod_eq_single _ u fun v e => by rw [(A.jF _ _).2.2 _ e, (D v).chr.1.one]).trans (by
      rw [(A.jF _ _).2.1, cu, Set.indicator_of_mem hx])
    have e' := (finprod_congr fun v => (t v).2.2.1).trans e
    rw [ιj]
    exact ⟨Subgroup.mem_iInf.2 fun v => (t v).1, e, Subgroup.mem_iInf.2 fun v => (t v).2.1, e', fun y => e' ▸ S'.mul hF hc' fun v => by rw [map_mul, (t v).2.2.2]⟩
  · by_cases e : v = u
    · subst e
      simp only [map_mul, map_inv, (A.jF _ _).2.1, cu]
      by_cases h : g⁻¹ * gv v y * g ∈ B v
      · have := Y.nor _ h
        simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] at this h ⊢
        rw [Set.indicator_of_mem h, Set.indicator_of_mem this.1, this.2]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun a => h (ei _ a).2]
    · simp [(A.jF _ _).2.2 _ e]
  · obtain ⟨κ, f, e⟩ := lift (fun v => gv v y) fun v _ => (D v).chr.1.mem _ (S.ne hc hy v)
    exact ⟨y * κ.1⁻¹, κ, (inv_mul_cancel_right ..).symm, f, fun b => comm_of ((hH _).1 b.2).1 fun v => (em _).imp (fun s => by simp [e v s]) (Hv b v)⟩
  · obtain ⟨a, ha, rfl⟩ := (hρ v s).1 w
    refine ⟨a, ha, fun x => ?_⟩
    have hx := (hH (finitePlaceEmbedding v x)).2 ⟨(A.jF _ _).1, fun v' h => (A.jF _ _).2.2 _ fun e => h (e ▸ ⟨n, s⟩)⟩
    exact ⟨hx, mPv_ext (k := k) ((τi a _).trans (A'.jF _ _).1.symm) fun v' => (τv a ⟨_, hx⟩ v').trans (X.mp_Pv_jFin_lo (fun v => ρ v a) x v').symm⟩
  · have := (ei _ ((D u).chr.1.mem _ (S.ne hc h u))).1
    rw [map_mul, yu, inv_mul_cancel_right] at this
    rw [Irr, ← charpoly_map]
    refine X.irr su (w₀ u) (δ := mp (algebraMap k K) γ) (isConj_iff.2 ⟨(X.lo _ (gv u x))⁻¹, ?_⟩) this
    rw [show gv (w₀ u).1 (rat (mp (algebraMap k K) γ)) = X.lo _ (gv u (rat γ)) from Units.ext (Matrix.ext fun a b =>
      (congrArg (pv _) (X.alg _).symm).trans (X.fin _ u (w₀ u).2 _))]
    simp only [map_mul, map_inv, inv_inv]
  · have := S'.ne hF h u
    rw [map_mul, yi, ιv, yu] at this
    obtain ⟨x, hx, κ, hκ, e⟩ := ((D u).sp su).2.2.2 g _ this
    rw [← map_nrm (mp (ProjectionToCompletionsAbove u)) (X.mPv_s u), cw_mp_Pv_eq_gv, TwistedConjugation₄.nrm_tw, TwistedConjugation₄.iter _ X.pow,
      ← map_nrm rat (σ := mp (X.σ : K →+* K)) (σ' := mp X.s) fun _ => Units.ext (Matrix.ext fun _ _ => (X.cmp.1 _).symm)] at e
    refine X.irr su (w₀ u) (isConj_iff.2 ⟨X.lo _ κ * (gv _ t)⁻¹, ?_⟩) (ei _ (mul_mem hκ hx)).1
    simp only [map_mul, map_inv] at e ⊢
    rw [_root_.mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_eq_iff_eq_mul]
    simpa only [mul_assoc, mul_right_inj] using e
  obtain ⟨ce', gl⟩ := gl m CE a _ ce (fun v => (D v).cell) (sd.mono fun _ h => h.2.2.2.1)
  refine ⟨ce', fun fE fE' y γ hγ mE => ?_⟩
  have st := (sd.and (A.ae ((finitePlaceEmbedding u g)⁻¹ * y.1))).mono fun v h => And.intro (funext fun t => (congrFun h.1.1.2 _).trans (ind_mul h.2 t).2)
    (funext fun t => (congrFun h.1.2.2.1 _).trans (ind_mul (X.singlePlace_mem_integralGLAbove (w₀ v) h.2) t).2)
  have := gl fE fE' _ _ γ st mE (fun v => (D v).mt _ (fun n => by simp [(A.jF u g).2.2 v fun e => n (e ▸ su), Hv y v fun s => n s.2]) _ (hγ v))
    ((st.and (sd.and (A.ae γ))).mono fun v h => by rw [h.1.1, h.1.2]; exact h.2.1.2.2.2.2 _ h.2.2 (hγ v))
  simp only [← ιv, ← map_mul, ← yi] at this
  exact this

end GeneralLinearForms.TwistedTrace
