import Gln.ForMathlib.Field.PrimeFieldClosure
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.ParabolicBundle.HarderNarasimhan.Defs

open Polynomial Filter Topology RankModule MetricLattice CatZeroCone EuclideanCone
  EuclideanCone.Ultralimit RealFiltration
open scoped NNReal RealInnerProductSpace

open OnePoint in
theorem OnePoint.sum_eq_apply_infty_add_sum {ι A : Type*} [Fintype ι] [AddCommMonoid A]
    (f : OnePoint ι → A) :
    ∑ v, f v = f ∞ + ∑ a : ι, f a :=
  Fintype.sum_option f

theorem OnePoint.card_eq {ι : Type*} [Fintype ι] : Fintype.card (OnePoint ι) = Fintype.card ι + 1 :=
  Fintype.card_option

theorem OnePoint.apply_elim {ι A B : Type*} (f : A → B) (w : A) (x : ι → A) (v : OnePoint ι) :
    f (v.elim w x) = v.elim (f w) (f <| x ·) :=
  v.rec rfl fun _ => rfl

theorem RealFiltration.isClosed_setOf_le_step {L : Type*} [CompleteMetricLattice L] (V : L)
    (a : ℝ) : IsClosed {x : RealFiltration L | V ≤ x.step a} := by
  let u := (indicator V).translate (a - 1)
  have iff (x) : V ≤ step x a ↔ u ≤ x ⊔ const (a - 1) := by
    simp only [le_def, u, step_sup, step_translate, step_indicator, step_const]
    refine ⟨fun le c => ?_, fun le => by simpa [zero_lt_one.not_ge] using le a⟩
    have high (hc : c ≤ a) : V ≤ x.step c := le.trans (x.antitone_step hc)
    grind [le_sup_of_le_left, sup_top_eq, bot_le]
  simpa only [iff] using isClosed_le continuous_const (by fun_prop)

namespace ParabolicBundle

open LimitBundleFiltration WeightCone IsPrimeFieldClosure

variable {K : Type} [Field K] {p : ℕ} {M N : RankModule K} {ι : Type}

theorem tendsto_pow_factorial [Fact p.Prime] :
    Tendsto (fun k : ℕ => (p ^ k.factorial : ℝ≥0)) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (mod_cast (Fact.out : p.Prime).one_lt)).comp
    factorial_tendsto_atTop

noncomputable instance [IsPrimeFieldClosure K p] [Fact p.Prime] :
    WeightCone K M M.Filtration where
  scale k := p ^ k.factorial
  scale_pos _ := NeZero.pos _
  tendsto_scale :=
    (NNReal.tendsto_coe_atTop.2 tendsto_pow_factorial).mono_left Nat.hyperfilter_le_atTop
  toUltralimit := ofConst _
  isConeEmbedding_toUltralimit := isConeEmbedding_ofConst

variable [IsPrimeFieldClosure K p] [Fact p.Prime]

local notation "q" k:max => (p : ℝ≥0) ^ Nat.factorial k

theorem represents_toUltralimit_iff_tendsto {x : ℕ → M.Filtration} {y : M.Filtration} :
    Represents x (toUltralimit y) ↔ Tendsto x (hyperfilter ℕ) (𝓝 y) := by
  have constant : Represents (fun _ => y) (toUltralimit y) := .const y
  rw [tendsto_iff_dist_tendsto_zero]
  exact ⟨fun h => by simpa using h.tendsto_dist constant, fun h => constant.congr_dist (by simpa [dist_comm y])⟩

variable [Fintype ι] (ν : ι ↪ OnePoint K) (z z' : ι → M.Filtration) (s : OnePoint K)

theorem eventually_harderNarasimhanFibre_inv_smul : ∀ᶠ k in atTop, ∀ z : ι → M.Filtration,
    harderNarasimhanFibre ν ((q k)⁻¹ • z ·) s = (q k)⁻¹ • harderNarasimhanFibre ν z s := by
  filter_upwards [eventually_all.2 (eventually_map_pow_factorial_eq_self <| ν ·),
    eventually_map_pow_factorial_eq_self s] with k nodes fixed z
  simpa [eq_inv_smul_iff₀, RationalMap.pow_apply, fixed, NeZero.ne p] using
    (harderNarasimhanFibre_pullback ((q k)⁻¹ • z ·) s (RationalMap.hasFibres_pow_char nodes)).symm

@[elab_as_elim]
theorem induction_on_hasIntegerJumps {motive : (ι → M.Filtration) → Prop} (z : ι → M.Filtration)
    (integer : ∀ w (R : ℕ), (∀ v, (w v).HasIntegerJumps R) → motive w)
    (scale : ∀ᶠ k in atTop, ∀ w, motive w → motive ((q k)⁻¹ • w ·))
    (closed : IsClosed {z | motive z}) : motive z := by
  choose x R limit jumps using fun v => exists_hasIntegerJumps (z v)
  refine closed.mem_of_tendsto
    (tendsto_pi_nhds.2 fun v => represents_toUltralimit_iff_tendsto.1 (limit v)) ?_
  filter_upwards [Nat.hyperfilter_le_atTop scale] with k divide
  have rounded : motive (q k • x · k) :=
    integer _ (⨆ v, R v k) fun v => (jumps v k).mono (Finite.le_ciSup (R · k) v)
  simpa [NeZero.ne p] using divide _ rounded

theorem harderNarasimhanFibre_eq_harderNarasimhanAt (D : ParabolicStructure M ι) :
    harderNarasimhanFibre D.markedPoint D.weightedFlag s = D.harderNarasimhanAt s := by
  let E (k : ℕ) := D.comap (.id _) id (fun _ => p ^ k.factorial) D.markedPoint
  have weights (k v) : (E k).weightedFlag v = q k • D.weightedFlag v := by
    rw [← Nat.cast_pow]
    rfl
  have model : IsIntegralApproximation D.markedPoint D.weightedFlag E :=
    ⟨fun _ => rfl, fun v => represents_toUltralimit_iff_tendsto.2
      (by simp [weights, scale, NeZero.ne p])⟩
  have constant : ∀ᶠ k in atTop, (q k)⁻¹ • (E k).harderNarasimhanAt s = D.harderNarasimhanAt s := by
    filter_upwards [eventually_all.2 (eventually_map_pow_factorial_eq_self <| D.markedPoint ·),
      eventually_map_pow_factorial_eq_self s] with k nodes fixed
    rw [D.harderNarasimhanAt_comap _ (RationalMap.hasFibres_pow_char nodes), RationalMap.pow_apply,
      fixed, RationalMap.pow_degree, Nat.cast_pow, inv_smul_smul₀ (NeZero.ne _)]
    rfl
  have limit : Represents (fun k => (q k)⁻¹ • (E k).harderNarasimhanAt s)
      (toUltralimit (D.harderNarasimhanAt s)) :=
    represents_toUltralimit_iff_tendsto.2
      (tendsto_nhds_of_eventually_eq (Nat.hyperfilter_le_atTop constant))
  have same : (harderNarasimhanFiltration₂ D.markedPoint D.weightedFlag).limitFibre s =
      toUltralimit (D.harderNarasimhanAt s) :=
    (model.represents_limitFibre s).unique limit fun _ => rfl
  exact fibre_eq_of_limitFibre_eq same

variable {z} in
theorem hasIntegerJumps_harderNarasimhanFibre {R : ι → ℕ} (hz : ∀ v, (z v).HasIntegerJumps (R v)) :
    (harderNarasimhanFibre ν z s).HasIntegerJumps (∑ v, R v) :=
  let D : ParabolicStructure M ι := ⟨ν, z, R, hz⟩
  harderNarasimhanFibre_eq_harderNarasimhanAt s D ▸ D.hasIntegerJumps_harderNarasimhanAt s

theorem limitFibre_harderNarasimhanFiltration₂ :
    (harderNarasimhanFiltration₂ ν z).limitFibre s = toUltralimit (harderNarasimhanFibre ν z s) := by
  obtain ⟨D, model⟩ := exists_isIntegralApproximation ν z
  let w (k v) := (q k)⁻¹ • (D k).weightedFlag v
  have weights : Tendsto w (hyperfilter ℕ) (𝓝 z) :=
    tendsto_pi_nhds.2 fun v => represents_toUltralimit_iff_tendsto.1 (model.represents v)
  have fibres : ∀ᶠ k in atTop,
      harderNarasimhanFibre ν (w k) s = (q k)⁻¹ • (D k).harderNarasimhanAt s := by
    filter_upwards [eventually_harderNarasimhanFibre_inv_smul (M := M) ν s] with k scaled
    rw [← harderNarasimhanFibre_eq_harderNarasimhanAt, model.markedPoint_eq, scaled]
  refine (model.represents_limitFibre s).unique
    (represents_toUltralimit_iff_tendsto.2 ?_) fun _ => rfl
  exact (((continuous_harderNarasimhanFibre ν s).tendsto z).comp weights).congr'
    (Nat.hyperfilter_le_atTop fibres)

theorem norm_harderNarasimhanFibre : ‖harderNarasimhanFibre ν z s‖ = ‖harderNarasimhanFiltration₂ ν z‖ := by
  rw [← (isConeEmbedding_toUltralimit _).norm_map, ← limitFibre_harderNarasimhanFiltration₂, limitFibre,
    MetricLatticeHom.norm_mapUltralimit]

theorem inner_harderNarasimhanFiltration₂_le_inner_fibre_harderNarasimhanFibre
    (ξ : LimitBundleFiltration M.Filtration) :
    ⟪ξ, harderNarasimhanFiltration₂ ν z⟫ ≤ ⟪ξ.fibre s, harderNarasimhanFibre ν z s⟫ :=
  ξ.inner_le_inner_fibre (limitFibre_harderNarasimhanFiltration₂ ν z s)

local notation "h" z:max => harderNarasimhanFibre ν z s

theorem harderNarasimhanFibre_mapFiltration (f : M.Hom N) :
    (h fun v => f.mapFiltration (z v)) = f.mapFiltration (h z) := by
  let F : FiltrationUltralimit M → _ := (f.toMetricLatticeHom Unit).mapUltralimit
  have constant (y : M.Filtration) : toUltralimit (f.mapFiltration y) = F (toUltralimit y) :=
    (Represents.const _).unique (MetricLatticeHom.represents_mapUltralimit _ (.const y))
      fun _ => rfl
  apply fibre_eq_of_limitFibre_eq
  calc _ = F ((harderNarasimhanFiltration₂ ν z).limitFibre s) :=
        limitFibre_harderNarasimhanFiltration₂_eq_map ν z s f rfl fun _ => constant _
    _ = toUltralimit (f.mapFiltration (h z)) := by rw [limitFibre_harderNarasimhanFiltration₂, constant]

variable {z z'} in
theorem harderNarasimhanFibre_mono (le : ∀ v, z v ≤ z' v) : h z ≤ h z' := by
  suffices meet : ∀ w : ι ⊕ ι → M.Filtration,
      (h fun v => w (.inl v) ⊓ w (.inr v)) ≤ h fun v => w (.inr v) by
    simpa [inf_eq_left.2 (le _)] using meet (Sum.elim z z')
  intro w
  induction w using induction_on_hasIntegerJumps with
  | integer w R jumps =>
    let D : ParabolicStructure M ι := ⟨ν, _, _, fun v => (jumps (.inl v)).inf (jumps (.inr v))⟩
    let D' : ParabolicStructure M ι := ⟨ν, _, _, fun v => jumps (.inr v)⟩
    have sections (e) : D.sections e ≤ D'.sections e :=
      iInf_mono fun v => parabolicSectionsAt_mono fun _ => inf_le_right
    rw [harderNarasimhanFibre_eq_harderNarasimhanAt s D, harderNarasimhanFibre_eq_harderNarasimhanAt s D']
    exact fun _ => (Subbundle.fibre s).mono (Subbundle.span_mono (sections _))
  | scale =>
    filter_upwards [eventually_harderNarasimhanFibre_inv_smul (M := M) ν s] with k scaled w le
    simpa only [← RealFiltration.smul_inf, scaled] using smul_le_smul_of_le _ le
  | closed => exact isClosed_le (by fun_prop) (by fun_prop)

theorem map_parabolicSections_le_step_harderNarasimhanFibre (r : ι → ℝ) (e : ℕ) :
    (parabolicSections ν z r (e + 1)).map (evalMatrix s (e + 1)) ≤ (h z).step (∑ v, r v - e) := by
  have fibres : Tendsto (fun R : ℕ => h fun v => (z v).truncate R) atTop (𝓝 (h z)) :=
    ((continuous_harderNarasimhanFibre ..).tendsto z).comp <| tendsto_pi_nhds.2 fun v =>
      (z v).tendsto_truncate.comp tendsto_natCast_atTop_atTop
  refine (isClosed_setOf_le_step _ _).mem_of_tendsto fibres ?_
  filter_upwards [eventually_all.2 fun v => tendsto_natCast_atTop_atTop.eventually_ge_atTop (r v)]
    with R large
  have bounded (v) : (((z v).translate (R - r v)).truncate R).IsBounded R := isBounded_truncate _ _
  let w (v) := (bounded v).roundDown
  let D : ParabolicStructure M ι := ⟨ν, w, _, fun v => (bounded v).hasIntegerJumps_roundAt _⟩
  have step_le (v) (j : ℕ) : (z v).step (r v - j) ≤ (w v).step (R - j) := by
    simp only [w, IsBounded.step_roundAt, step_truncate, step_translate]
    split_ifs <;> simp_all
  have weight_le (v) : w v ≤ ((z v).truncate R).translate (R - r v) := fun a => by
    grw [IsBounded.step_roundAt, antitone_step _ (Int.le_ceil a)]
    simp only [step_truncate, step_translate]
    grind [le_top, bot_le, NNReal.coe_natCast]
  calc _ ≤ (D.sections (e + 1)).map (evalMatrix s (e + 1)) :=
        ValuedModule.Sub.map_mono _ (iInf_mono fun v => parabolicSectionsAt_mono (step_le v))
    _ ≤ (D.harderNarasimhanAt s).step (D.totalJumpBound - e) :=
        D.map_evalMatrix_le_step_harderNarasimhanAt s le_rfl
    _ ≤ (h fun v => ((z v).truncate R).translate (R - r v)).step (D.totalJumpBound - e) :=
        harderNarasimhanFibre_eq_harderNarasimhanAt s D ▸ harderNarasimhanFibre_mono ν s weight_le _
    _ = (h fun v => (z v).truncate R).step (∑ v, r v - e) := by
        simp [harderNarasimhanFibre_translate, step_translate, D, ParabolicStructure.totalJumpBound]

open MvPolynomial (polar) in
variable {ν z s} in
theorem jet_mem_step_harderNarasimhanFibre (off : s ∉ Set.range ν) {I : Finset ι}
    (finite : ∀ v ∉ I, ν v = .infty) {r : ι → ℝ} {e j k : ℕ} {x}
    (hx : x ∈ parabolicSections ν z r (e + k + j + 1)) (vanish : ∀ i < j, moduleJet s x i = 0) :
    moduleJet s x (k + j) ∈ ((h z).step (∑ v, r v - k * I.card - e)).toSubmodule := by
  classical
  let A := parabolicSections ν z r (e + k + 1)
  obtain ⟨y, hy, shift⟩ : ∃ y ∈ A, ∀ i, moduleJet s x (i + j) = moduleJet s y i :=
    (isSaturatedAt_parabolicSections off).exists_moduleJet_add_eq hx vanish
  let T := formMatrix (polar (frame s · 0) k) (e + k + 1) (e + 1)
  have value : evalMatrix s (e + 1) * T = jetRow s (e + k + 1) k :=
    (formRows_mul_formMatrix _ fun _ => .polar).trans (Matrix.ext fun _ _ => valueAt_polar)
  let loss (v) := if v ∈ I then k else 0
  have order (v) (i : ℕ) (F) : localParameter (ν v) ^ (i - loss v) ∣
      polar (frame s · 0) k (localParameter (ν v) ^ i * F) := by
    by_cases mem : v ∈ I
    · simpa [loss, mem] using MvPolynomial.pow_sub_dvd_polar i
    ·
      have ne : s ≠ .infty := fun eq => off ⟨v, (finite v mem).trans eq.symm⟩
      simp [loss, mem, finite v mem, polar_localParameter_infty_pow_mul ne]
  let B := parabolicSections ν z (fun v => r v - loss v) (e + 1)
  have node (v) : (parabolicSectionsAt (ν v) (z v) (r v) (e + k + 1)).map T ≤
      parabolicSectionsAt (ν v) (z v) (r v - loss v) (e + 1) := by
    have steps (i : ℕ) : (z v).step (r v - i) ≤ (z v).step (r v - loss v - (i - loss v : ℕ)) :=
      antitone_step _ (by grw [sub_sub, ← Nat.cast_add, ← le_add_tsub])
    refine map_formMatrix_parabolicSectionsAt_le (fun _ => .polar) (fun i F => ?_) steps
    simpa using map_dvd (localExpansion (ν v)) (order v i F)
  have lowers : A.map T ≤ B :=
    le_iInf fun v => (ValuedModule.Sub.map_mono _ (iInf_le _ v)).trans (node v)
  have jets := calc A.map (jetRow s (e + k + 1) k)
    _ = (A.map T).map (evalMatrix s (e + 1)) := by rw [ValuedModule.Sub.map_map, value]
    _ ≤ B.map (evalMatrix s (e + 1)) := ValuedModule.Sub.map_mono _ lowers
    _ ≤ (h z).step (∑ v, (r v - loss v) - e) := map_parabolicSections_le_step_harderNarasimhanFibre ..
    _ = (h z).step (∑ v, r v - k * I.card - e) := by simp [loss, mul_comm]
  rw [shift k]
  exact ValuedModule.Sub.map_le_iff_forall_onTuples_mem.1 jets y hy

end ParabolicBundle
