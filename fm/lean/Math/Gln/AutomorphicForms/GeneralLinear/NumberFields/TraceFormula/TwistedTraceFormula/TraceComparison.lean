import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.TestFunctionLemmas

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
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [AdeleTopologyProperties k] [AdeleTopologyProperties K] (X : CyclicTwistData k K)

theorem mp_pow {R : Type} [CommRing R] {m : ℕ} (s : R →+* R) (a : ℕ) (g : GL (Fin m) R) : ((show Monoid.End _ from mp s) ^ a) g = mp (s ^ a) g := by
  induction a with
  | zero => ext; rfl
  | succ a h => rw [pow_succ', pow_succ', Monoid.End.coe_mul, Function.comp_apply, h]; ext; rfl
theorem CyclicTwistData.twist_realCentral_eq (m : ℕ) (t : ℝ) : mp X.s (realScalarOfLogDet K m t) = realScalarOfLogDet K m t := by
  have r : (finrank k K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  rw [realScalarOfLogDet, map_scalarMatrix]
  refine congrArg _ (Units.ext ((X.fix.1 _).2 ⟨(zr k (t / m / finrank k K)).val, ?_⟩))
  have := congrArg Units.val (X.scal (t / m / finrank k K))
  rwa [mul_div_cancel₀ _ r] at this

theorem s_core (sp : St_spec) (T : TwistedTestFunctionProperties k) (T' : TwistedTestFunctionProperties K) (sd : St_side k) (sd' : St_side K) (bu : St_bump k) (dm : DixmierMalliavinFactorisation K) (ar : St_arch X) (tr : St_trace X)
    (fi : St_fin X) (ca : St_carry X) : St_core X := by
  intro m hm u u' δ ϖ J χ g φ ζ su hδ hϖ Y φv h0 eq hζ sg
  have m0 : 0 < m := by omega
  obtain ⟨Z⟩ := fi m hm u u' δ ϖ J χ g φ su hϖ Y φv eq
  obtain ⟨δ', ϖ', hδ', hϖ', ty⟩ := ca.ty m u u' δ ϖ su hδ hϖ
  obtain ⟨C, C', hF, lF⟩ := Z.chr
  have A := adelicAnalysis_aux_three_holds k m
  have A' := adelicAnalysis_aux_three_holds K m
  have N := nu0 (k := k) m0
  have N' := nu0 (k := K) m0
  have := N.locallyCompactBorelGroups.1
  have := N'.locallyCompactBorelGroups.1
  have := (everyPlace_unim_holds k m).1
  obtain ⟨j, hj⟩ := exists_j (k := k) m0
  obtain ⟨j', hj'⟩ := exists_j (k := K) m0
  have := (hj.disc N).countable
  have := (hj'.disc N').countable
  obtain ⟨D, ex, eD⟩ := hj.dom m0 N
  obtain ⟨D', ex', eD'⟩ := hj'.dom m0 N'
  borelize (GL (Fin m) (EE k)) (GL (Fin m) (EE K))
  have q : ∀ w : G k m → ℂ, (∀ x ∈ J, ∀ t, w (t * finitePlaceEmbedding u x) = χ x * w t) → Eqv u δ ϖ w := fun w h a x t hx => by rw [h x ((Y.mem x).2 ⟨a, hx⟩), Y.val a x hx]
  have q' : ∀ w : G K m → ℂ, (∀ x ∈ J, ∀ t, w (t * finitePlaceEmbedding u'.1 (X.lo u' x)) = χ x * w t) → Eqv u'.1 δ' ϖ' w := fun w h a x t hx => by
    obtain ⟨b, y, hy, rfl, e⟩ := ty a x hx
    rw [e, h y ((Y.mem y).2 ⟨b, hy⟩), Y.val b y hy]
  obtain ⟨𝒪, h𝒪, CE, a, ce, ar⟩ := ar m
  obtain ⟨ν, hν, I⟩ := T.haar m _ _ C
  obtain ⟨ν', hν', I'⟩ := T'.haar m _ _ C'
  obtain ⟨g₀, hg⟩ : ∃ g, φ g ≠ 0 := Function.ne_iff.1 h0
  have cg : Continuous fun y => φ (g₀ * y) := φv.1.comp (continuous_const_mul g₀)
  obtain ⟨β, f, hβ, hf, sf, nz, ef⟩ := bu m ν hν 𝒪 h𝒪 (fun x => φ (g₀ * jE x)) (cg.comp A.cont.2.1) (by simpa using hg)
  obtain ⟨f', hf', mE⟩ := ar f hf sf
  obtain ⟨L, hL, dm⟩ := dm m ν' hν'
  obtain ⟨n₁, s₁⟩ := sd' m hm j' D' u'.1 δ' ϖ' Z.c' L hj' ex' eD' hδ' hϖ' C'.fn (q' _ fun x hx t => by rw [((C'.mul _ (Z.ty x hx).2.2.1).2 t).2, (Z.ty x hx).2.2.2.1]) hL
  obtain ⟨n, h, l, hl, ef'⟩ := dm n₁ f' hf'
  have s₂ := fun i => let ⟨_, s⟩ := sd' m hm j' D' u'.1 δ' ϖ' Z.F' _ hj' ex' eD' hδ' hϖ' hF (q' _ fun x hx => (Z.ty x hx).2.2.2.2) (hl i).2.2.1
    s _ (hl i).2.2.le (subset_tsupport _)
  replace s₁ := fun i => s₁ _ (hl i).1 (hl i).2.1
  obtain ⟨_, s₀⟩ := sd m hm j D u δ ϖ Z.c _ hj ex eD hδ hϖ C.fn (q _ fun x hx t => by rw [((C.mul _ (Z.ty x hx).1).2 t).2, (Z.ty x hx).2.1]) hβ.1
  replace s₀ := s₀ β hβ.le (subset_tsupport _)
  have c₀ := T.cont m _ _ _ hβ C.fn.conj
  have c₁ := fun i => T'.cont m _ _ _ (hl i).1 C'.fn.conj
  have c₂ := fun i => T'.cont m _ _ _ (hl i).2.2 hF.conj
  obtain ⟨ce', ge⟩ := Z.geo CE a ce
  obtain ⟨c, hc, tr⟩ := tr m m0 _ _ ce'
  have lk : ∀ {G' : Type} [Group G'] (ι : Z.H →* G') w v (x : Ov K v) (ρ : AdicGeneralLinear v m →* G'), (∀ y, ∃ hy : finitePlaceEmbedding v y ∈ Z.H, ι ⟨_, hy⟩ = ρ y) →
      Like Z.H.subtype φ ι w → Like (finitePlaceEmbedding v) φ ρ w := fun ι w v x ρ e h => by
    have := like_pre h ((finitePlaceEmbedding v).codRestrict _ fun y => (e y).1)
    rwa [show ι.comp _ = ρ from MonoidHom.ext fun y => (e y).2] at this
  have key := sp _ _ _ _ j j' _ D Z.H Z.H.subtype Z.ι' (X.τ m) (finrank k K) n _ D' _ _ _ (finitePlaceEmbedding u g)⁻¹ (finitePlaceEmbedding u'.1 (X.lo u' g))⁻¹ φ ζ⁻¹ c
    Module.finrank_pos (MonoidHom.ext fun y => (mp_pow _ _ y).trans (by rw [X.pow]; ext; rfl)) (Units.continuous_map (continuous_id.matrix_map X.cs.1))
    (fun ⟨γ, b⟩ => ⟨(mp (X.σ : K →+* K) γ, b), by
      rw [hj', hj', map_mul]; exact congrArg₂ _ (Units.ext (Matrix.ext fun _ _ => X.cmp.1 _)) (X.twist_realCentral_eq m _)⟩)
    s₀ (fun i => ⟨s₁ i, s₂ i⟩) (fun y hy => Z.spl.1 y (ne_zero_of_average_testFunction_ne_zero C.fn hy))
    (fun i a ha => ⟨fun y hy => (Z.spl.2 a ha).1 y (ne_zero_of_average_testFunction_ne_zero C'.fn hy), fun y hy => (Z.spl.2 a ha).2 y (ne_zero_of_average_testFunction_ne_zero hF hy)⟩)
    (fun a ha y => (Z.commuteTwists a ha y).imp_left Commute.inv_left) (fun y => ?_) ⟨φv.1, φv.2.1, fun p x => ?_⟩ ⟨g₀, ?_⟩ (inv_ne_zero hζ) hc (fun w wa wt wl x => ?_) fun y => ?_
  · obtain ⟨w, w0, wa, ⟨i, wt⟩, wl⟩ := key
    obtain ⟨wv, wt⟩ := bounded_and_equivariant_of_hasKernelTypes hj' m0 C' (c₁ i) (s₁ i).cont.2 wa wt
    refine ⟨w, w0, wv, ⟨δ', ϖ', hδ', hϖ', q' w fun x hx t => ?_⟩, fun v n s x => ?_⟩
    · rw [wt _ (Z.ty x hx).2.2.1 (A'.jF _ _).1, (Z.ty x hx).2.2.2.1]
    · obtain ⟨a, ha, e⟩ := Z.loc v n s x
      exact lk _ w v x _ e (wl a ha)
  · refine integral_congr_ae (.of_forall fun t => ?_)
    have := Z.nor (y * realScalarOfLogDet k m t)
    rw [← mul_assoc, mul_assoc _ (realScalarOfLogDet k m t), ← mul_realCentral_comm, ← mul_assoc] at this
    simp [tf, this, (A.jF u g).1]
  · rw [hj p.1 p.2, mul_assoc, φv.2.2.1 _ _ fun a _ h => absurd a.2 h.not_gt]; exact φv.2.2.2.1 _ _
  · rw [(mean (m := Measure.haar) (w := fun _ => 1) volume (isCompact_Icc (a := 0) (b := 1)) (by simp) N.zz.2.2.1 continuous_const c₀.1 c₀.2 (by simp [av])).2.2.2 _ cg
      fun t y => by rw [← mul_assoc, mul_realCentral_comm, one_mul]; exact φv.2.2.2.1 _ _, I β _ hβ.cont cg fun κ hκ i x => by rw [← mul_assoc, Z.fix κ hκ i]]
    exact nz
  · obtain ⟨wv, wt⟩ := bounded_and_equivariant_of_hasKernelTypes hj m0 C c₀ s₀.cont.2 wa wt
    have := sg w wv (q w fun x hx t => by rw [wt _ (Z.ty x hx).1 (A.jF _ _).1, (Z.ty x hx).2.1]) (fun v n s => ?_) (x * (finitePlaceEmbedding u g)⁻¹)
    · rw [inv_mul_cancel_right] at this; rw [this, inv_mul_cancel_left₀ hζ]
    obtain ⟨x⟩ := (X.fib v).2
    obtain ⟨a, -, e⟩ := Z.loc v n s x
    exact lk _ w v x _ (fun y => ⟨(e y).1, rfl⟩) wl
  have k0 := T.kf m m0 j 1 _ _ (tf f Z.c) hj (fun _ => ⟨c₀.1, c₀.2, c₀⟩) fun t => by
    rw [Fin.sum_univ_one, conv I C.fn (fun κ hκ t => ((C.mul κ hκ).2 t).1) hβ.cont c₀.1, tf, ef]
  have k1 := T'.kf m m0 j' n _ _ (tf f' Z.F') hj' (fun i => ⟨(c₁ i).1, (c₁ i).2, c₂ i⟩) fun t => by
    rw [tf, ef', Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => (conv I' hF lF (hl i).1.cont (c₂ i).1 t).symm
  have sh : ∀ {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] (f) (c : G k m → ℂ) (p : G k m), glInfiniteComponent p = 1 → (tf f fun t => c (t * p)) = (fun t => tf f c (t * p)) ∧
      ∀ x x', K0 (tf f c) x (x' * p) = K0 (fun t => tf f c (t * p)) x x' := fun f c p hp =>
    ⟨funext fun t => by simp [tf, hp], fun x x' => by simp only [K0, mul_assoc, mul_realCentral_comm _ p]⟩
  obtain ⟨e0, e1⟩ := sh f Z.c ((finitePlaceEmbedding u g)⁻¹ * y.1) (by simp [(A.jF u g).1, (Z.inf y).1])
  obtain ⟨e2, e3⟩ := sh f' Z.F' ((finitePlaceEmbedding u'.1 (X.lo u' g))⁻¹ * Z.ι' y) (by simp [(A'.jF _ _).1, (Z.inf y).2])
  have cf := T.cont m _ _ _ hf C.fn
  simp only [Fin.sum_univ_one] at k0
  simp only [trc, k0, k1, e3, Subgroup.coe_subtype, e1, ← eD, ← eD']
  refine tr _ _ (cf.1.comp (continuous_mul_const _)) (cf.2.comp_homeomorph (.mulRight _)) ((T'.cont m _ _ _ hf' hF).1.comp (continuous_mul_const _))
    (fun t => ⟨fun γ x h => (Z.ell y).1 γ x fun e => h ?_, fun γ x h => (Z.ell y).2 γ x fun e => h ?_⟩) fun γ t hγ => ?_
  · exact mul_eq_zero_of_right _ ((C.fn.congr fun v => by simp [finiteComponent_realCentral_eq_one]).trans e)
  · exact mul_eq_zero_of_right _ ((hF.congr fun v => by simp [finiteComponent_realCentral_eq_one]).trans e)
  rw [← e0, ← e2]
  refine ge f f' y _ (fun v a b h => ?_) (mE _)
  rw [map_mul, finiteComponent_realCentral_eq_one, mul_one]
  exact (congrArg (fun x => pv v (algebraMap k (Ad k) x)) (hγ a b h)).trans (by split_ifs <;> simp)

end GeneralLinearForms.TwistedTrace
