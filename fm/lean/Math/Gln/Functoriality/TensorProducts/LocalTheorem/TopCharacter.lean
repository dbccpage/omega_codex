import Gln.Functoriality.TensorProducts.LocalTheorem.MellinTransforms
import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.GodementSections
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.ApproximateIdentity
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.Z.Q
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.GodementSections
open SymplecticTransfer (rt)
open UnitaryWhittaker.ArchimedeanZetaAssembly (IsEntireGluing)
variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ} {C : CF 𝕜} {Y : Type} [TopologicalSpace Y]
theorem differentiable_normalisingProduct (L : LF C) (M M' : Multiset (PP C)) : Differentiable ℂ (L.aa M M') := by
  have h1 : ∀ (p : PP C) (M' : Multiset (PP C)),
      Differentiable ℂ fun s => (M'.map fun q => L.iL (p.1 + q.1) (s + p.2 + q.2)).prod := fun p M' => by
    induction M' using Multiset.induction_on with
    | empty => simp
    | cons q M' ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      exact ((L.ent _).comp (by fun_prop)).mul ih
  induction M using Multiset.induction_on with
  | empty => have : L.aa 0 M' = fun _ => 1 := funext fun s => by simp [LF.aa]
             rw [this]; fun_prop
  | cons p M ih =>
    have : L.aa (p ::ₘ M) M' = fun s => (M'.map fun q => L.iL (p.1 + q.1) (s + p.2 + q.2)).prod * L.aa M M' s :=
      funext fun s => by simp [LF.aa]
    rw [this]; exact (h1 p M').mul ih
theorem differentiable_dualNormalisingProduct (L : LF C) (M M' : Multiset (PP C)) : Differentiable ℂ (L.bb M M') := (differentiable_normalisingProduct L _ _).comp (by fun_prop)
theorem ex_bd (M : Multiset (PP C)) : ∃ α : ℝ, 0 ≤ α ∧ ∀ p ∈ M, |p.2.re| ≤ α :=
  ⟨(M.map fun p => |p.2.re|).sum, Multiset.sum_nonneg fun x hx => by
    obtain ⟨p, -, rfl⟩ := Multiset.mem_map.1 hx; exact abs_nonneg _,
   fun p hp => Multiset.single_le_sum (fun x hx => by
    obtain ⟨p, -, rfl⟩ := Multiset.mem_map.1 hx; exact abs_nonneg _) _ (Multiset.mem_map_of_mem _ hp)⟩
theorem exists_normalisingProduct_ne_zero (L : LF C) (M M' : Multiset (PP C)) : ∃ z, L.aa M M' z ≠ 0 := by
  obtain ⟨α, a0, h⟩ := ex_bd M
  obtain ⟨α', a0', h'⟩ := ex_bd M'
  refine ⟨((α + α' + 1 : ℝ) : ℂ), Multiset.prod_ne_zero fun h0 => ?_⟩
  obtain ⟨p, hp, e⟩ := Multiset.mem_map.1 h0
  obtain ⟨q, hq, e'⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 e)
  refine L.nz _ _ ?_ e'
  have := abs_le.1 (h p hp)
  have := abs_le.1 (h' q hq)
  simp only [Complex.add_re, Complex.ofReal_re]; linarith
theorem ord_fin {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z : ℂ} (hz : f z ≠ 0) (s₀ : ℂ) : ∃ p : ℕ, analyticOrderAt f s₀ = p := by
  have : analyticOrderAt f s₀ ≠ ⊤ := fun h => hz (by
    have := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero s₀ (f := f) fun x => hf.analyticAt x).1 h
    simp [this])
  exact ⟨_, (Nat.cast_analyticOrderNatAt this).symm⟩
theorem exists_analyticOrderAt_aa_eq_nat (L : LF C) (M M' : Multiset (PP C)) (s₀ : ℂ) : ∃ p : ℕ, analyticOrderAt (L.aa M M') s₀ = p :=
  (exists_normalisingProduct_ne_zero L M M').elim fun z hz => ord_fin (differentiable_normalisingProduct L M M') hz s₀
def LocallyUniformExponentialType (a : Y → ℂ → ℂ) : Prop := ∀ S : Set Y, IsCompact S → ∀ R : ℝ, ∃ C : ℝ, ∀ y ∈ S, ∀ s : ℂ, |s.re| ≤ R → ‖a y s‖ ≤ C * Real.exp (C * |s.im|)
theorem IsExponentialTypeFamily.mul {a b : Y → ℂ → ℂ} (ha : IsExponentialTypeFamily a) (hb : IsExponentialTypeFamily b) : IsExponentialTypeFamily fun y s => a y s * b y s :=
  ⟨ha.cont.mul hb.cont, fun y => (ha.ent y).mul (hb.ent y), fun S hS R => by
    obtain ⟨A, hA⟩ := ha.gr S hS R
    obtain ⟨B, hB⟩ := hb.gr S hS R
    refine ⟨|A| * |B| + |A| + |B|, fun y hy s hs => ?_⟩
    have a1 := ex_mono (hA y hy s hs) (abs_nonneg _) le_rfl
    have a2 := ex_mono (hB y hy s hs) (abs_nonneg _) le_rfl
    have p1 := abs_nonneg A
    have p2 := abs_nonneg B
    have p3 := abs_nonneg s.im
    have p4 := mul_nonneg p1 p2
    rw [norm_mul]
    calc _ ≤ (|A| * Real.exp (|A| * |s.im|)) * (|B| * Real.exp (|B| * |s.im|)) := by gcongr
      _ = |A| * |B| * Real.exp ((|A| + |B|) * |s.im|) := by rw [add_mul, Real.exp_add]; ring
      _ ≤ _ := by gcongr <;> linarith⟩
theorem IsExponentialTypeFamily.const (c : ℂ) : IsExponentialTypeFamily fun (_ : Y) (_ : ℂ) => c := ⟨continuous_const, fun _ => differentiable_const _, fun S hS R =>
  ⟨‖c‖, fun y _ s _ => le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity))⟩⟩
theorem GF_iL_sign_mul_add (L : LF C) (i : C.I) (e : ℂ) (he : e = 1 ∨ e = -1) {u : Y → ℂ} (hu : Continuous u) : IsExponentialTypeFamily fun y s => L.iL i (e * s + u y) :=
  ⟨(L.ent i).continuous.comp ((continuous_const.mul continuous_snd).add (hu.comp continuous_fst)),
   fun y => (L.ent i).comp (by fun_prop), fun S hS R => by
    obtain ⟨U, hU⟩ := hS.exists_bound_of_continuousOn hu.continuousOn
    obtain ⟨B, hB⟩ := L.gr i (R + |U|)
    refine ⟨|B| * Real.exp (|B| * |U|) + |B|, fun y hy s hs => ?_⟩
    have u1 := (Complex.abs_re_le_norm (u y)).trans ((hU y hy).trans (le_abs_self U))
    have u2 := (Complex.abs_im_le_norm (u y)).trans ((hU y hy).trans (le_abs_self U))
    have r1 : |(e * s + u y).re| ≤ R + |U| := by
      have : |(e * s).re| = |s.re| := by rcases he with rfl | rfl <;> simp
      rw [Complex.add_re]; exact (abs_add_le _ _).trans (by linarith)
    have r2 : |(e * s + u y).im| ≤ |s.im| + |U| := by
      have : |(e * s).im| = |s.im| := by rcases he with rfl | rfl <;> simp
      rw [Complex.add_im]; exact (abs_add_le _ _).trans (by linarith)
    have a1 := ex_mono (hB _ r1) (abs_nonneg _) le_rfl
    have p1 := abs_nonneg B
    have p3 := abs_nonneg s.im
    have p4 := Real.exp_pos (|B| * |U|)
    have p5 := mul_nonneg p1 p4.le
    calc _ ≤ |B| * Real.exp (|B| * (|s.im| + |U|)) := a1.trans (by gcongr)
      _ = |B| * Real.exp (|B| * |U|) * Real.exp (|B| * |s.im|) := by rw [mul_add, Real.exp_add]; ring
      _ ≤ _ := by gcongr <;> linarith⟩
theorem IsExponentialTypeFamily.mprod {ι : Type} (M : Multiset ι) {a : ι → Y → ℂ → ℂ} (h : ∀ i, IsExponentialTypeFamily (a i)) : IsExponentialTypeFamily fun y s => (M.map fun i => a i y s).prod := by
  induction M using Multiset.induction_on with
  | empty => simpa using IsExponentialTypeFamily.const (Y := Y) 1
  | cons i M ih => simpa using (h i).mul ih
theorem GF_aa_and_GF_bb (L : LF C) (M : Multiset (PP C)) {ι : Type} (J : Multiset ι) (i : ι → C.I) {u : ι → Y → ℂ} (hu : ∀ j, Continuous (u j)) :
    IsExponentialTypeFamily (fun y => L.aa M (J.map fun j => (i j, u j y))) ∧ IsExponentialTypeFamily fun y => L.bb M (J.map fun j => (i j, u j y)) := by
  constructor
  · have := IsExponentialTypeFamily.mprod M (a := fun p y s => (J.map fun j => L.iL (p.1 + i j) (1 * s + (p.2 + u j y))).prod) fun p =>
      IsExponentialTypeFamily.mprod J fun j => GF_iL_sign_mul_add L _ 1 (.inl rfl) (continuous_const.add (hu j))
    convert this using 3 with y s
    simp only [LF.aa, Multiset.map_map, Function.comp_def, one_mul, add_assoc]
  · have := IsExponentialTypeFamily.mprod M (a := fun p y s => (J.map fun j => L.iL (L.ng p.1 + L.ng (i j)) (-1 * s + (1 - p.2 - u j y))).prod) fun p =>
      IsExponentialTypeFamily.mprod J fun j => GF_iL_sign_mul_add L _ (-1) (.inr rfl) (continuous_const.sub (hu j))
    convert this using 3 with y s
    simp only [LF.bb, LF.aa, LF.du, Multiset.map_map, Function.comp_def]
    congr 2; funext p; congr 2; funext j; congr 1; ring
theorem isExponentialTypeFamily_normalisingProducts (L : LF C) (M M' : Multiset (PP C)) : IsExponentialTypeFamily (fun _ : Y => L.aa M M') ∧ IsExponentialTypeFamily fun _ : Y => L.bb M M' := by
  simpa using GF_aa_and_GF_bb (Y := Y) L M M' (fun p => p.1) (u := fun p _ => p.2) fun _ => continuous_const
theorem fam_const {b α} {W : Fn 𝕜 n} (h0 : 0 ≤ α) (h : WhittakerWithSharpGauge b α W) : Fam b fun _ : Y => W :=
  ⟨fun _ => h.ne, h.cont.comp continuous_snd, fun S _ => ⟨α + 1, by linarith, fun N => (h.bd 1 one_pos N).imp fun B hB y _ => hB⟩⟩
theorem exists_whittaker_of_tower (L : LF C) (hT : TowerClosure₂) {b M} {W : Fn 𝕜 n} (h : Tow C b n M W) : ∃ α, 0 ≤ α ∧ WhittakerWithSharpGauge b α W :=
  (ex_bd M).imp fun α hα => ⟨hα.1, (hT 𝕜 C L b n M W h).1 α hα.1 hα.2⟩
theorem pol_avg (h1 : EntireOrderProperties) (h2 : EntireFamilyProperties) {Z E lam : G 𝕜 m → ℂ → ℂ} {a : ℂ → ℂ} {s₀ : ℂ} {t : ℤ} {p : ℕ} (ha : Differentiable ℂ a)
    (hp : analyticOrderAt a s₀ = p) (Ec : Continuous (Function.uncurry E)) (Ed : ∀ y, Differentiable ℂ (E y))
    (Ee : ∀ S, IsCompact S → ∃ x : ℝ, ∀ y ∈ S, ∀ s : ℂ, x < s.re → E y s = Z y s * a s)
    (lc : Continuous (Function.uncurry lam)) (ld : ∀ y, Differentiable ℂ (lam y)) (l1 : ∀ s, lam 1 s = 1) (hP : Pol s₀ t (Z 1)) :
    ∃ S ∈ 𝓝 (1 : G 𝕜 m), IsCompact S ∧ ∀ φ : G 𝕜 m → ℂ, Continuous φ → (∀ y, ∃ r : ℝ, 0 ≤ r ∧ φ y = r) → (∀ y, φ y ≠ 0 → y ∈ S) →
      φ 1 ≠ 0 → ∀ (Z' : ℂ → ℂ) (x : ℝ) (c : ℂ), c ≠ 0 → (∀ s : ℂ, x < s.re → Z' s = c * ∫ y, φ y * (lam y s * Z y s) ∂μG 𝕜 m) →
      Pol s₀ t Z' := by
  have : (μG 𝕜 m).IsHaarMeasure := by unfold μG; infer_instance
  obtain ⟨x₀, e₀⟩ := Ee {1} isCompact_singleton
  obtain ⟨q, hq, le⟩ := h1.2.2.1 s₀ t (Z 1) a (E 1) x₀ p hP ha (Ed 1) (e₀ 1 rfl) hp
  have Hc : Continuous (Function.uncurry fun y s => lam y s * E y s) := lc.mul Ec
  have Hd : ∀ y, Differentiable ℂ fun s => lam y s * E y s := fun y => (ld y).mul (Ed y)
  obtain ⟨cc, ci⟩ := h2.1 _ _ Hc Hd
  have n1 : co q s₀ (fun s => lam 1 s * E 1 s) ≠ 0 := by
    simp only [l1, one_mul]; exact (h1.1 _ s₀ q (Ed 1)).2 hq
  obtain ⟨U, hU, H⟩ := h2.2.2 _ (μG 𝕜 m) _ 1 (cc q s₀) n1
  obtain ⟨S, hS, sU, cS⟩ := local_compact_nhds hU
  refine ⟨S, hS, cS, fun φ φc φr φs φ1 Z' x c c0 hZ => ?_⟩
  have hk : HasCompactSupport φ := HasCompactSupport.intro cS fun y hy => by_contra fun h => hy (φs y h)
  obtain ⟨d, e⟩ := ci (μG 𝕜 m) φ φc hk
  obtain ⟨q', l', o'⟩ := (h1.1 _ s₀ q d).1 (by rw [e]; exact H φ φc hk φr (fun y hy => sU (φs y hy)) φ1)
  obtain ⟨x₁, e₁⟩ := Ee S cS
  refine h1.2.2.2 s₀ t (fun s => ∫ y, φ y * (lam y s * Z y s) ∂μG 𝕜 m) Z' x c c0 hZ
    ⟨x₁, a, _, p, q', ha, d, fun s hs => ?_, hp, o', by omega⟩
  rw [← integral_mul_const]
  refine integral_congr_ae (.of_forall fun y => ?_)
  by_cases h0 : φ y = 0
  · simp [h0]
  · simp only [e₁ y (φs y h0) s hs]; ring
theorem character_add_exponent (i : C.I) (u s : ℂ) {x : 𝕜} (hx : x ≠ 0) : C.ch i (u + s) x = C.ch i u x * ab x s := SchwartzFiniteDifferences.characterFamily_add C i u s hx
theorem norm_character_eq_rpow (i : C.I) (u : ℂ) (x : 𝕜) (hx : x ≠ 0) : ‖C.ch i u x‖ = ‖x‖ ^ (dk 𝕜 * u.re) := (GaugeTorusIntegral.XC_ch_re C i u).nm x hx
theorem det_one_eq_one : dt (1 : G 𝕜 m) = 1 := by simp [dt]
theorem multiplier_differentiable_and_eq_one (i : C.I) (u e : ℂ) : Continuous (Function.uncurry fun (y : G 𝕜 m) (s : ℂ) => C.ch i u (dt y) * ab (dt y) (s + e)) ∧
    (∀ y : G 𝕜 m, Differentiable ℂ fun s => C.ch i u (dt y) * ab (dt y) (s + e)) ∧
    ∀ s, C.ch i u (dt (1 : G 𝕜 m)) * ab (dt (1 : G 𝕜 m)) (s + e) = 1 :=
  ⟨((GaugeTorusIntegral.XC_ch_re C i u).dt.comp continuous_fst).mul (ab_c2.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))),
   fun y => (differentiable_const _).mul ((ab_d y).comp (by fun_prop)), fun s => by
    rw [det_one_eq_one, (C.qc i u).one, SchwartzFiniteDifferences.ab_one, one_mul]⟩
theorem exists_matrix_nhds_one_subset {S : Set (G 𝕜 m)} (hS : S ∈ 𝓝 (1 : G 𝕜 m)) : ∃ O ∈ 𝓝 (EuclideanFourierIntegrals.mv (1 : G 𝕜 m)), (∀ x : G 𝕜 m, EuclideanFourierIntegrals.mv x ∈ O → x ∈ S) := by
  refine ⟨_, GodementApproximateIdentity.im_mem hS, fun x ⟨y, hy, e⟩ => ?_⟩
  have : y = x := Units.ext e
  exact this ▸ hy
theorem half_lt_norm_det_mem_nhds : {X : Fin n → Fin n → 𝕜 | 1 / 2 < ‖(of X).det‖} ∈ 𝓝 (EuclideanFourierIntegrals.mv (1 : G 𝕜 n)) := by
  refine (isOpen_lt continuous_const (Continuous.norm (Continuous.matrix_det continuous_id))).mem_nhds ?_
  show 1 / 2 < ‖(1 : Matrix (Fin n) (Fin n) 𝕜).det‖
  simp; norm_num
theorem ex_bump {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : Set V} {x0 : V} (h : W ∈ 𝓝 x0) :
    ∃ Φ : SchwartzMap V ℂ, (∀ x, ∃ r : ℝ, 0 ≤ r ∧ Φ x = r) ∧ (∀ x, Φ x ≠ 0 → x ∈ W) ∧ Φ x0 = 1 := by
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 h
  let b : ContDiffBump x0 := ⟨r / 2, r, by positivity, by linarith⟩
  have hc : HasCompactSupport (Complex.ofRealCLM ∘ b) := b.hasCompactSupport.comp_left rfl
  refine ⟨hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff), fun x => ⟨b x, b.nonneg, rfl⟩, fun x hx => ?_, ?_⟩
  · have : x ∈ Function.support b := fun e => hx (by change ((b x : ℝ) : ℂ) = 0; rw [e]; rfl)
    rw [b.support_eq] at this
    exact hb this
  · change ((b x0 : ℝ) : ℂ) = 1
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))]; rfl
def DropLastColumn (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : (Fin n → Fin (n + 1) → 𝕜) →L[ℝ] (Fin n → Fin n → 𝕜) := LinearMap.toContinuousLinearMap
  { toFun := fun X a c => X a c.castSucc, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
def LastColumn₂ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : (Fin n → Fin (n + 1) → 𝕜) →L[ℝ] (Fin n → 𝕜) := LinearMap.toContinuousLinearMap
  { toFun := fun X a => X a (Fin.last n), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
theorem alternatingSignChange_apply (X : Fin n → Fin (n + 1) → 𝕜) : DropLastColumn 𝕜 n X = fun a c => X a c.castSucc := rfl
theorem lastColumn_apply (X : Fin n → Fin (n + 1) → 𝕜) : LastColumn₂ 𝕜 n X = fun a => X a (Fin.last n) := rfl
theorem LR_le (X : Fin n → Fin (n + 1) → 𝕜) : ‖X‖ ≤ (1 + ‖DropLastColumn 𝕜 n X‖) * (1 + ‖LastColumn₂ 𝕜 n X‖) := by
  have p1 := norm_nonneg (DropLastColumn 𝕜 n X)
  have p2 := norm_nonneg (LastColumn₂ 𝕜 n X)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => ?_
  refine Fin.lastCases ?_ (fun c => ?_) c
  · have := norm_le_pi_norm (LastColumn₂ 𝕜 n X) a
    rw [lastColumn_apply] at this
    rw [lastColumn_apply] at p2 ⊢
    nlinarith
  · have := (norm_le_pi_norm (DropLastColumn 𝕜 n X a) c).trans (norm_le_pi_norm (DropLastColumn 𝕜 n X) a)
    rw [alternatingSignChange_apply] at this
    rw [alternatingSignChange_apply] at p1 ⊢
    nlinarith
theorem exists_schwartz_eq_mul (b : Bool) (φ : SchwartzMatrixSpace 𝕜 n n) (Θ : SchwartzMap (Fin n → 𝕜) ℂ) : ∃ Φ : SchwartzMatrixSpace 𝕜 n (n + 1),
    (∀ X, Φ X ≠ 0 → φ (fun a c => X a c.castSucc) ≠ 0) ∧ ∀ x η, EuclideanFourierIntegrals.pY b Φ x η = φ x * Θ η := by
  obtain ⟨Φ, hΦ⟩ := SchwartzFiniteDifferences₂.tens_ex φ (((dk 𝕜 : ℂ) ^ n) • SchwartzFourierTransform.ftS (!b) Θ) (DropLastColumn 𝕜 n) (LastColumn₂ 𝕜 n) LR_le
  refine ⟨Φ, fun X h => ?_, fun x η => ?_⟩
  · rw [hΦ] at h; exact left_ne_zero_of_mul h
  · have e1 : ∀ y, DropLastColumn 𝕜 n (EuclideanFourierIntegrals.snc x y) = x := fun y => by rw [alternatingSignChange_apply]; funext a c; simp [EuclideanFourierIntegrals.snc]
    have e2 : ∀ y, LastColumn₂ 𝕜 n (EuclideanFourierIntegrals.snc x y) = y := fun y => by rw [lastColumn_apply]; funext a; simp [EuclideanFourierIntegrals.snc]
    have e3 : ft b (SchwartzFourierTransform.ftS (!b) Θ) = Θ := by
      have := SchwartzFourierTransform.schwartz_fourier_inversion (!b) Θ
      rw [Bool.not_not] at this
      rw [← SchwartzFourierTransform.coe_schwartzFourierTransform, this]
    simp only [EuclideanFourierIntegrals.pY, hΦ, e1, e2, _root_.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
    rw [EuclideanFourierIntegrals.integral_mul_ps_eq_inv_mul_ft, e3, ← mul_assoc ((dk 𝕜 : ℂ) ^ n), mul_inv_cancel₀ EuclideanFourierIntegrals.d1, one_mul]
end FontaineMazurTheory.Z.Q
