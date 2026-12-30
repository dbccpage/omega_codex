import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Assembly.Statements
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Kuznetsov.Lemmas

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.KuznetsovSpectralSide
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.Steinberg (AdicGeneralLinear)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.Arcs (Bump zInf FarRight)
variable {n r d : ℕ}

theorem q_two (v : Pl ℚ) : 2 ≤ q v := (numberFieldPlaces_residueCard_holds ℚ).1 v
theorem q_one (v : Pl ℚ) : 1 < q v := one_lt_two.trans_le (q_two v)
theorem ultra (v : Pl ℚ) : IsUltrametricDist (v.adicCompletion ℚ) := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
  fun x y => (((adelic_analysis_basis_statement ℚ).nrm v x).2.2 y).2

theorem lift {f : Fn n} (h : Bc f) : ∃ b : AdelicBoundedContinuous ℚ n, ⇑b = f := ⟨.ofNormedAddCommGroup f h.cont _ h.bdd.choose_spec, rfl⟩
theorem fourierCoeff_smul (a : ℂ) (f : Fn n) : ∀ j, coF (1 : ℚ) (a • f) j = a • coF (1 : ℚ) f j
  | 0 => rfl
  | j + 1 => funext fun g => by
    simp only [coF, fourierCoeff_smul a f j, RankinSelbergDefinitions.step, avg, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
theorem whittakerFunction_smul₂ (a : ℂ) (f : Fn n) : whittakerFunction (a • f) = a • whittakerFunction f := fourierCoeff_smul a f _
theorem norm_fourierCoeff_le_on_compact : ∀ (j : ℕ) (Ω : Set (G ℚ n)), IsCompact Ω → ∃ Ω', IsCompact Ω' ∧ ∀ (f : Fn n) (A : ℝ), (∀ g ∈ Ω', ‖f g‖ ≤ A) → ∀ g ∈ Ω, ‖coF (1 : ℚ) f j g‖ ≤ A
  | 0, Ω, h => ⟨Ω, h, fun _ _ e => e⟩
  | j + 1, Ω, h => by
    obtain ⟨-, mD, ⟨R, hR⟩, -⟩ := adelic_analysis_strong_approximation ℚ
    have c : Continuous fun p : (Fin (n - 1 - j) → Ad ℚ) × G ℚ n => (RankinSelbergDefinitions.col (n - 1 - j) p.1 : G ℚ n) * p.2 :=
      ((Proofs₂.FourierCoefficientOneStep.cont_col _).comp continuous_fst).mul continuous_snd
    obtain ⟨Ω', c', h'⟩ := norm_fourierCoeff_le_on_compact j _ (((isCompact_univ_pi fun _ => adelic_analysis_box_statement ℚ R).prod h).image c)
    refine ⟨Ω', c', fun f A e g hg => ?_⟩
    have := (adelicAnalysis_average_holds ℚ (Fin (n - 1 - j))).prob
    refine (norm_integral_le_of_norm_le_const (C := A) ?_).trans (by rw [probReal_univ, mul_one])
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => mD)] with x hx
    rw [norm_mul, RCLike.norm_conj, (adelic_analysis_additive_character ℚ).2.1, mul_one]
    exact h' f A e _ ⟨(x, g), ⟨fun i hi => hR (hx i hi), hg⟩, rfl⟩
theorem exists_compact_norm_whittaker_le {Ω : Set (G ℚ n)} (h : IsCompact Ω) : ∃ Ω', IsCompact Ω' ∧ ∀ (f : Fn n) (A : ℝ), (∀ g ∈ Ω', ‖f g‖ ≤ A) → ∀ g ∈ Ω, ‖whittakerFunction f g‖ ≤ A :=
  norm_fourierCoeff_le_on_compact _ Ω h

section
variable {S : Finset (Pl ℚ)} {K : Cut r} {c : Coef} {s : ℂ}
theorem zetaIntegral_smul (a : ℂ) (f : Fn (r + 1)) : zI S K c (a • f) s = a * zI S K c f s := by
  simp only [zI, zeta, whittakerFunction_smul₂, Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun h => by ring)
theorem norm_zetaIntegral_le {k : G ℚ r → ℝ} (hk : Integrable k Measure.haar) (e : ∀ h, ‖ker S K c h * cexp ((s - 1 + r / 2) * lnd h)‖ ≤ k h) {f : Fn (r + 1)} {A : ℝ} (A0 : 0 ≤ A)
    (hf : ∀ h, ker S K c h ≠ 0 → ‖whittakerFunction f (up r.le_succ h)‖ ≤ A) : ‖zI S K c f s‖ ≤ (∫ h, k h ∂Measure.haar) * A := by
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hk.mul_const A) (.of_forall fun h => ?_)
  have k0 := (norm_nonneg _).trans (e h)
  by_cases z : ker S K c h = 0
  · simpa [z] using mul_nonneg k0 A0
  · rw [norm_mul]; exact mul_le_mul (e h) (hf h z) (norm_nonneg _) k0
theorem exists_continuousLinearMap_eq_zI (hk : Integrable (fun h => ker S K c h * cexp ((s - 1 + r / 2) * lnd h)) Measure.haar) :
    ∃ L : AdelicBoundedContinuous ℚ (r + 1) →L[ℂ] ℂ, ∀ b, L b = zI S K c b s := by
  obtain ⟨W, W1, hW⟩ := (s_Rw_St_co1 ℚ (r + 1) 1).clm 0
  have hW' (b : AdelicBoundedContinuous ℚ (r + 1)) : whittakerFunction b = W b := (hW b).symm
  have i (b : AdelicBoundedContinuous ℚ (r + 1)) : Integrable (fun h => ker S K c h * cexp ((s - 1 + r / 2) * lnd h) * b (up r.le_succ h)) Measure.haar :=
    hk.mul_bdd (b.continuous.comp (Proofs₂.LastRowFamilies.cont_up _)).aestronglyMeasurable (.of_forall fun h => b.norm_coe_le_norm _)
  refine ⟨LinearMap.mkContinuous ⟨⟨fun b => zI S K c b s, fun b b' => ?_⟩, fun a b => zetaIntegral_smul a b⟩ _ fun b =>
    norm_zetaIntegral_le hk.norm (fun _ => le_rfl) (norm_nonneg b) fun h _ => ?_, fun _ => rfl⟩
  · simp only [zI, zeta, hW', map_add, BoundedContinuousFunction.add_apply, mul_add]
    exact integral_add (i _) (i _)
  · rw [hW']
    exact ((W b).norm_coe_le_norm _).trans ((W.le_opNorm b).trans (mul_le_of_le_one_left (norm_nonneg _) W1))
theorem zI_finset_sum_smul (hk : Integrable (fun h => ker S K c h * cexp ((s - 1 + r / 2) * lnd h)) Measure.haar) {ι : Type} (F : Finset ι) (a : ι → ℂ)
    {f : ι → Fn (r + 1)} (hf : ∀ i, Bc (f i)) : zI S K c (∑ i ∈ F, a i • f i) s = ∑ i ∈ F, a i * zI S K c (f i) s := by
  obtain ⟨L, hL⟩ := exists_continuousLinearMap_eq_zI hk
  choose b hb using fun i => lift (hf i)
  have : ∑ i ∈ F, a i • f i = ⇑(∑ i ∈ F, a i • b i) := by
    rw [BoundedContinuousFunction.coe_sum]; exact Finset.sum_congr rfl fun i _ => by rw [← hb]; rfl
  rw [this, ← hL, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hL, hb, smul_eq_mul]
theorem hasSum_zI_of_Dec (hk : Integrable (fun h => ker S K c h * cexp ((s - 1 + r / 2) * lnd h)) Measure.haar) {Φ : Fn (r + 1)} {φ} (h : Dec Φ φ) (hΦ : Bc Φ) :
    HasSum (fun σ => zI S K c (φ σ) s) (zI S K c Φ s) := by
  obtain ⟨L, hL⟩ := exists_continuousLinearMap_eq_zI hk
  choose b hb using fun σ => lift (h.1 σ).toFa.toAu.toBc
  obtain ⟨B, rfl⟩ := lift hΦ
  have : HasSum b B := by
    refine BoundedContinuousFunction.tendsto_iff_tendstoUniformly.2 ?_
    show TendstoUniformly (fun F : Finset (Class (r + 1)) => ⇑(∑ σ ∈ F, b σ)) B atTop
    simp only [BoundedContinuousFunction.coe_sum, hb]
    exact h.2
  simpa only [hL, hb] using this.mapL L
end

theorem Cont.smul {F J : ℂ → ℂ} (h : Cont F J) (a : ℂ) {F' : ℂ → ℂ} (e : ∀ s, F' s = a * F s) : Cont F' fun s => a * J s :=
  ⟨h.1.const_mul a, h.2.imp fun _ hx s hs => (congrArg (a * ·) (hx s hs)).trans (e s).symm⟩
theorem Cont.uniq {F J J' : ℂ → ℂ} (h : Cont F J) (h' : Cont F J') {s : ℂ} (hs : 1 < s.re) : J s = J' s := by
  obtain ⟨x, hx⟩ := h.2
  obtain ⟨y, hy⟩ := h'.2
  exact ident h.1 h'.1 (x := max x y) (fun s e => (hx s ((le_max_left _ _).trans_lt e)).trans (hy s ((le_max_right _ _).trans_lt e)).symm) hs

theorem smoothing_smul₃ (β : BumpFunctionData n) (a : ℂ) (f : Fn n) : sm β (a • f) = a • sm β f := funext fun g => by
  simp only [sm, zInf, Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun h => by ring)
theorem act_smul (μ : G ℚ n →₀ ℂ) (a : ℂ) (f : Fn n) : act μ (a • f) = a • act μ f := funext fun g => by
  simp only [act, Finsupp.sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem ex_act {ι : Type} (s : Finset ι) (y : ι → G ℚ n) (a : ι → ℂ) : ∃ μ : G ℚ n →₀ ℂ, (∀ z ∈ μ.support, ∃ i ∈ s, z = y i) ∧
    ∀ f g, act μ f g = ∑ i ∈ s, a i * f (g * y i) := by
  refine ⟨∑ i ∈ s, Finsupp.single (y i) (a i), fun z hz => ?_, fun f g => ?_⟩
  · obtain ⟨i, hi, e⟩ := Finsupp.mem_support_finsetSum z hz
    exact ⟨i, hi, Finset.mem_singleton.1 (Finsupp.support_single_subset e)⟩
  · rw [act, ← Finsupp.sum_finsetSum_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]
    exact Finset.sum_congr rfl fun i _ => Finsupp.sum_single_index (zero_mul _)
theorem supp_map {X Y : Type} {j : X → Y} {μ : X →₀ ℂ} {y : Y} (h : y ∈ (μ.mapDomain j).support) : ∃ x ∈ μ.support, j x = y :=
  Finset.mem_image.1 (Finsupp.mapDomain_support h)
theorem mass_map {X Y : Type} {j : X → Y} (hj : Function.Injective j) (μ : X →₀ ℂ) : mass (μ.mapDomain j) = mass μ :=
  Finsupp.sum_mapDomain_index_inj hj
theorem mass_nonneg {X : Type} (μ : X →₀ ℂ) : 0 ≤ mass μ := Finset.sum_nonneg fun _ _ => norm_nonneg _
theorem jFin_inj (v : Pl ℚ) : Function.Injective (finitePlaceEmbedding v : AdicGeneralLinear v n → G ℚ n) :=
  Function.LeftInverse.injective (g := gv v) fun x => ((adelicAnalysis_aux_three_holds ℚ n).jF v x).2.1
theorem up_val {R : Type} [CommRing R] (x : GL (Fin r) R) : (up r.le_succ x).val - 1 = inc R (r + 1) r * (x.val - 1) * (inc R (r + 1) r)ᵀ :=
  add_sub_cancel_left _ _
theorem up_inj {R : Type} [CommRing R] : Function.Injective (up r.le_succ : GL (Fin r) R → _) := fun x y e => by
  have k (x : GL (Fin r) R) : (inc R (r + 1) r)ᵀ * ((up r.le_succ x).val - 1) * inc R (r + 1) r = x.val - 1 := by
    rw [up_val]; simp only [Matrix.mul_assoc]
    rw [inc_mul r.le_succ, Matrix.mul_one, ← Matrix.mul_assoc, inc_mul r.le_succ, Matrix.one_mul]
  exact Units.ext (sub_left_injective ((k x).symm.trans (e ▸ k y)))
theorem comm_jFin {v : Pl ℚ} {g : G ℚ n} (h : gv v g = 1) (x : AdicGeneralLinear v n) : Commute g (finitePlaceEmbedding v x) := by
  have J := (adelicAnalysis_aux_three_holds ℚ n).jF v x
  refine (adelicAnalysis_aux_three_holds ℚ n).ext _ _ (by simp [J.1]) fun w => ?_
  by_cases e : w = v
  · subst e; simp [h]
  · simp [J.2.2 w e]
theorem fixedAt_act {v : Pl ℚ} {U U' : Set (AdicGeneralLinear v n)} {μ : G ℚ n →₀ ℂ} {f : Fn n} (h : ∀ y ∈ μ.support, ∀ k ∈ U', ∃ k' ∈ U, finitePlaceEmbedding v k * y = y * finitePlaceEmbedding v k')
    (hf : IsFixedByLocalSet v U f) : IsFixedByLocalSet v U' (act μ f) := fun k hk g => Finset.sum_congr rfl fun y hy => by
  obtain ⟨k', hk', e⟩ := h y hy k hk
  beta_reduce
  rw [mul_assoc g, e, ← mul_assoc g, hf k' hk']
theorem fixedAt_actAt_of_ne {v w : Pl ℚ} (e : v ≠ w) {U : Set (AdicGeneralLinear v n)} (μ : AdicGeneralLinear w n →₀ ℂ) {f : Fn n} (hf : IsFixedByLocalSet v U f) : IsFixedByLocalSet v U (actAt w μ f) := by
  refine fixedAt_act (fun y hy k hk => ⟨k, hk, ?_⟩) hf
  obtain ⟨x, -, rfl⟩ := supp_map hy
  exact (comm_jFin (((adelicAnalysis_aux_three_holds ℚ n).jF w x).2.2 v e) k).symm
theorem fixedAt_smul {v : Pl ℚ} {U : Set (AdicGeneralLinear v n)} (a : ℂ) {f : Fn n} (hf : IsFixedByLocalSet v U f) : IsFixedByLocalSet v U (a • f) := fun k hk g => congrArg (a * ·) (hf k hk g)
theorem fixedAt_sum {v : Pl ℚ} {U : Set (AdicGeneralLinear v n)} {ι : Type} (F : Finset ι) {f : ι → Fn n} (hf : ∀ i, IsFixedByLocalSet v U (f i)) : IsFixedByLocalSet v U (∑ i ∈ F, f i) := fun k hk g => by
  simp only [Finset.sum_apply]; exact Finset.sum_congr rfl fun i _ => hf i k hk g
theorem Fx_of_Dec {v : Pl ℚ} {U : Set (AdicGeneralLinear v n)} {Φ : Fn n} {φ} (h : Dec Φ φ) (hf : ∀ σ, IsFixedByLocalSet v U (φ σ)) : IsFixedByLocalSet v U Φ := fun k hk g =>
  tendsto_nhds_unique (h.2.tendsto_at _) ((h.2.tendsto_at g).congr fun F => (fixedAt_sum F hf k hk g).symm)
theorem exists_isAdmissibleOperator_smoothing (H : HilbertSpaceProperties n) {β : BumpFunctionData n} (hβ : Bump β) : ∃ Ω L, (∀ x ∈ Ω, ∀ v, gv v x = 1) ∧ OperatorProperties Ω L (sm β) := by
  obtain ⟨L, hL⟩ := H.opInf β hβ |((1 - n : ℂ) / 2).re|
  exact ⟨_, L, fun x hx v => hx.1 v (Set.notMem_empty v), H.op _ _ _ (hL β _ hβ (fun _ => le_rfl) le_rfl)⟩
theorem fixedAt_smoothing (H : HilbertSpaceProperties n) {β : BumpFunctionData n} (hβ : Bump β) {v : Pl ℚ} {U : Set (AdicGeneralLinear v n)} {f : Fn n} (hf : IsFixedByLocalSet v U f) : IsFixedByLocalSet v U (sm β f) := fun k hk g => by
  obtain ⟨Ω, L, h, O⟩ := exists_isAdmissibleOperator_smoothing H hβ
  rw [O.right _ fun x hx => comm_jFin (h x hx v) k, funext (hf k hk)]
theorem sm_actAt_comm (H : HilbertSpaceProperties n) {β : BumpFunctionData n} (hβ : Bump β) {v : Pl ℚ} (μ : AdicGeneralLinear v n →₀ ℂ) {f : Fn n} (hf : Bc f) : sm β (actAt v μ f) = actAt v μ (sm β f) := by
  obtain ⟨Ω, L, h, O⟩ := exists_isAdmissibleOperator_smoothing H hβ
  refine O.comm _ _ _ (H.opAct _) (fun x hx y hy => ?_) f hf
  obtain ⟨k, -, rfl⟩ := supp_map hy
  exact comm_jFin (h x hx v) k

theorem princ_mono {v : Pl ℚ} {m m' : ℕ} (h : m ≤ m') : princ v n m' ⊆ princ v n m := fun _ hx => ⟨hx.1, fun i j =>
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (q_one v).le h) (norm_nonneg _)).trans (hx.2 i j)⟩
theorem level_map {S : Finset (Pl ℚ)} {m₀ m m' : ℕ} {w : Pl ℚ} (hw : w ∉ S) {f f' : Fn n} (h : Level S m₀ w m f)
    (e : ∀ v ≠ w, ∀ U, IsFixedByLocalSet v U f → IsFixedByLocalSet v U f') (e' : IsFixedByLocalSet w (princ w n m') f') : Level S m₀ w m' f' :=
  ⟨fun v hv => e v (fun c => hw (c ▸ hv)) _ (h.1 v hv), e', fun v hv => e v (fun c => hv (c ▸ Finset.mem_insert_self _ _)) _ (h.2.2 v hv)⟩
theorem level_map' {S : Finset (Pl ℚ)} {m₀ m : ℕ} {w : Pl ℚ} {f f' : Fn n} (h : Level S m₀ w m f) (e : ∀ v U, IsFixedByLocalSet v U f → IsFixedByLocalSet v U f') : Level S m₀ w m f' :=
  ⟨fun v hv => e v _ (h.1 v hv), e w _ h.2.1, fun v hv => e v _ (h.2.2 v hv)⟩
theorem level_mono {S : Finset (Pl ℚ)} {m₀ m m₀' m' : ℕ} {w : Pl ℚ} {f : Fn n} (h : Level S m₀ w m f) (e₀ : m₀ ≤ m₀') (e : m ≤ m') : Level S m₀' w m' f :=
  ⟨fun v hv k hk => h.1 v hv k (princ_mono e₀ hk), fun k hk => h.2.1 k (princ_mono e hk), h.2.2⟩
theorem level_dec {S : Finset (Pl ℚ)} {m₀ m : ℕ} {w : Pl ℚ} {Φ : Fn n} {φ} (h : Dec Φ φ) (e : ∀ σ, Level S m₀ w m (φ σ)) : Level S m₀ w m Φ :=
  ⟨fun v hv => Fx_of_Dec h fun σ => (e σ).1 v hv, Fx_of_Dec h fun σ => (e σ).2.1, fun v hv => Fx_of_Dec h fun σ => (e σ).2.2 v hv⟩
theorem mem_maximalCompact_iff_le_one {v : Pl ℚ} {x : AdicGeneralLinear v n} : x ∈ KO v n ↔ EntriesNormLe₁₃ x.val 1 ∧ EntriesNormLe₁₃ x⁻¹.val 1 :=
  ((adelicAnalysis_aux_three_holds ℚ n).ko v x).trans ⟨fun h => ⟨fun a b => (h a b).1, fun a b => (h a b).2⟩, fun h a b => ⟨h.1 a b, h.2 a b⟩⟩
theorem up_le {v : Pl ℚ} {x : AdicGeneralLinear v r} {e : ℝ} (e1 : 1 ≤ e) (h : EntriesNormLe₁₃ x.val e) : EntriesNormLe₁₃ (up r.le_succ x).val e := by
  have := ultra v
  have i : EntriesNormLe₁₃ (inc (v.adicCompletion ℚ) (r + 1) r) 1 := fun a b => by rw [inc, of_apply]; split_ifs <;> simp
  have e0 := zero_le_one.trans e1
  refine le_of_sub e1 ?_
  rw [up_val]
  simpa using (i.mul (h.sub (le_one e1)) zero_le_one e0).mul (B := (inc _ (r + 1) r)ᵀ) (fun a b => i b a) (by simpa using e0) zero_le_one
theorem up_row {v : Pl ℚ} {x : AdicGeneralLinear v r} (h : x ∈ KO v r) (m : ℕ) : up r.le_succ x ∈ lastRowCongruence v (r + 1) m := by
  rw [mem_maximalCompact_iff_le_one] at h
  refine ⟨mem_maximalCompact_iff_le_one.2 ⟨up_le le_rfl h.1, by rw [← map_inv]; exact up_le le_rfl h.2⟩, fun i j e => ?_⟩
  have z (b : Fin r) : inc (v.adicCompletion ℚ) (r + 1) r i b = 0 := if_neg (by have := b.2; omega)
  rw [up_val, Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_zero fun b _ => by rw [z, zero_mul]]
  simp
theorem princ_conj {v : Pl ℚ} {x k : AdicGeneralLinear v n} {m e : ℕ} (hi : EntriesNormLe₁₃ x⁻¹.val 1) (hx : EntriesNormLe₁₃ x.val (q v ^ e)) (hk : k ∈ princ v n (m + e)) :
    x⁻¹ * k * x ∈ princ v n m := by
  have := ultra v
  have q0 : 0 < q v := zero_lt_one.trans (q_one v)
  have k1 : EntriesNormLe₁₃ (k.val - 1) (q v ^ (m + e))⁻¹ := fun a b => by
    rw [← one_div, le_div_iff₀ (by positivity)]; exact hk.2 a b
  have k2 := inv_le (by positivity) (mem_maximalCompact_iff_le_one.1 hk.1).2 k1
  have E : (q v ^ (m + e))⁻¹ * q v ^ e = (q v ^ m)⁻¹ := by rw [pow_add]; field_simp
  have l : (q v ^ m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (q_one v).le)
  have a1 := conj_le (by positivity) (by positivity) hi hx k1
  have a2 := conj_le (by positivity) (by positivity) hi hx k2
  rw [E] at a1 a2
  refine ⟨mem_maximalCompact_iff_le_one.2 ⟨le_of_sub le_rfl (a1.mono l), ?_⟩, fun a b => ?_⟩
  · rw [show (x⁻¹ * k * x)⁻¹ = x⁻¹ * k⁻¹ * x by group]
    exact le_of_sub le_rfl (a2.mono l)
  · rw [← le_div_iff₀ (by positivity), one_div]; exact a1 a b
theorem norm_det {v : Pl ℚ} (x : AdicGeneralLinear v n) : ‖x.val.det‖ = q v ^ (-ordDet x) := by
  have hx : x.val.det ≠ 0 := (GeneralLinearGroup.det x).ne_zero
  refine (((adelic_analysis_basis_statement ℚ).nrm v _).2.1 _).1 ?_
  rw [ordDet, Arcs.ordAt, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff Valued.v).2 hx)]
theorem fixedAt_principalCongruence_shift {w : Pl ℚ} {j : ℕ} {T : AdicGeneralLinear w r →₀ ℂ} (hT : Shift j T) {f : Fn (r + 1)} (hf : IsFixedByLocalSet w (princ w (r + 1) (2 * j)) f) :
    IsFixedByLocalSet w (princ w (r + 1) (4 * j)) (blockAction w T f) := by
  have := ultra w
  refine fixedAt_act (fun y hy k hk => ?_) hf
  obtain ⟨x', hx', rfl⟩ := supp_map hy
  obtain ⟨x, hx, rfl⟩ := supp_map hx'
  obtain ⟨i, -, o⟩ := hT x hx
  have a : EntriesNormLe₁₃ x.val (q w ^ (2 * j)) := by
    have := EntriesNormLe₁₃.inv (y := x⁻¹) i
    rw [inv_inv, norm_det, _root_.zpow_neg, inv_inv] at this
    refine this.mono ?_
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ (q_one w).le (by push_cast; exact o)
  refine ⟨_, princ_conj (x := up r.le_succ x) (k := k) (by rw [← map_inv]; exact up_le le_rfl i) (up_le (one_le_pow₀ (q_one w).le) a)
    (princ_mono (by omega) hk), ?_⟩
  rw [← map_mul, ← map_mul]; congr 1; group

theorem hecke_one (v : Pl ℚ) : ∃ μ : G ℚ (r + 1) →₀ ℂ, (∀ y ∈ μ.support, ∃ x, y = finitePlaceEmbedding v x) ∧
    ∀ (σ : Class (r + 1)) φ, σ.Has φ → Sph v φ → act μ φ = σ.tr v • φ := by
  obtain ⟨ϖ, hϖ⟩ := GeneralLinearForms.Proofs₂.UniformiserExistence.unif_ex v
  have hf := GeneralLinearForms.Proofs₂.FourierCoefficientFifthPart.orb_fin symmetric_functions_aux_one ℚ v (r + 1) 1 ϖ hϖ (by omega)
  obtain ⟨μ, h1, h2⟩ := ex_act hf.toFinset (fun h => finitePlaceEmbedding v h.out) fun _ => ((√(q v) : ℂ) ^ (1 * (r + 1 - 1)))⁻¹
  refine ⟨μ, fun y hy => (h1 y hy).elim fun _ e => ⟨_, e.2⟩, fun σ φ hφ hs => funext fun g => ?_⟩
  by_cases z : φ = 0
  · simp [h2, z]
  have e := (σ.sph v φ z hφ hs).2.2 ϖ hϖ 1 (by omega) g
  rw [hecke, finsum_mem_eq_finite_toFinset_sum _ hf] at e
  have q0 : ((√(q v) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (zero_lt_one.trans (q_one v))).ne'
  have t : (σ.sat v).esymm 1 = σ.tr v := by simp [Multiset.esymm, Multiset.powersetCard_one, Class.tr]
  rw [h2, ← Finset.mul_sum, e, t, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ q0)]; rfl
theorem hecke_list (T : Finset (Pl ℚ)) : ∀ V : List (Pl ℚ), (∀ v ∈ V, v ∉ T) → ∃ μ : G ℚ (r + 1) →₀ ℂ, (∀ y ∈ μ.support, glInfiniteComponent y = 1 ∧ ∀ v ∈ T, gv v y = 1) ∧
    ∀ (σ : Class (r + 1)) φ, σ.Has φ → SphOff T φ → act μ φ = (V.map σ.tr).prod • φ
  | [], _ => by
    obtain ⟨μ, h1, h2⟩ := ex_act (n := r + 1) {()} (fun _ => 1) fun _ => 1
    refine ⟨μ, fun y hy => ?_, fun σ φ _ _ => funext fun g => by simp [h2]⟩
    obtain ⟨_, -, rfl⟩ := h1 y hy
    simp
  | v :: V, h => by
    obtain ⟨ν, n1, n2⟩ := hecke_list T V fun u hu => h u (List.mem_cons_of_mem _ hu)
    obtain ⟨κ, k1, k2⟩ := hecke_one (r := r) v
    have hv := h v List.mem_cons_self
    obtain ⟨μ, h1, h2⟩ := ex_act (κ.support ×ˢ ν.support) (fun p => p.1 * p.2) fun p => κ p.1 * ν p.2
    refine ⟨μ, fun y hy => ?_, fun σ φ hφ hs => ?_⟩
    · obtain ⟨p, hp, rfl⟩ := h1 y hy
      rw [Finset.mem_product] at hp
      obtain ⟨x, e⟩ := k1 _ hp.1
      have J := (adelicAnalysis_aux_three_holds ℚ (r + 1)).jF v x
      exact ⟨by rw [map_mul, e, J.1, (n1 _ hp.2).1, mul_one], fun u hu => by rw [map_mul, e, J.2.2 u fun c => hv (c ▸ hu), (n1 _ hp.2).2 u hu, mul_one]⟩
    · have : act μ φ = act κ (act ν φ) := funext fun g => by
        rw [h2, Finset.sum_product]
        simp only [act, Finsupp.sum, Finset.mul_sum, mul_assoc]
      rw [this, n2 σ φ hφ hs, act_smul, k2 σ φ hφ (hs v hv), smul_smul, List.map_cons, List.prod_cons, mul_comm]
theorem capelli_list {z : Class n → Fin d → ℂ} (hz : Capelli z) {β : BumpFunctionData n} (hβ : Bump β) : ∀ I : List (Fin d), ∃ β', Bump β' ∧ tsupport β' ⊆ tsupport β ∧
    ∀ σ φ, σ.Has φ → sm β' φ = (I.map (z σ)).prod • sm β φ
  | [] => ⟨β, hβ, subset_rfl, by simp⟩
  | i :: I => by
    obtain ⟨β', b1, b2, b3⟩ := capelli_list hz hβ I
    obtain ⟨β'', c1, c2, c3⟩ := hz β' i b1
    exact ⟨β'', c1, c2.trans b2, fun σ φ h => by rw [c3 σ φ h, b3 σ φ h, smul_smul, List.map_cons, List.prod_cons]⟩

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.KuznetsovSpectralSide
