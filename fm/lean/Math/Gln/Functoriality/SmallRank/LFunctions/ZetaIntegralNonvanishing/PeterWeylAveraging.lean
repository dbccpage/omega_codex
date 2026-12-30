import Gln.Functoriality.SmallRank.AutomorphicForms.ThetaSeries.HeightFunction
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.E5
open AdelicSymplecticBasics AdelicThetaCover
section
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
def IsLeftFinite (α : K → ℂ) : Prop :=
  FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k0 : K => fun k => α (k0 * k)))
def LeftTranslationMap₄ (j : K) : C(K, ℂ) →ₗ[ℂ] C(K, ℂ) where
  toFun y := y.comp ⟨(j * ·), continuous_const_mul j⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem Lt_norm (j : K) (y : C(K, ℂ)) : ‖LeftTranslationMap₄ j y‖ ≤ ‖y‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun k => y.norm_coe_le_norm (j * k)
theorem Lt_cont : Continuous fun p : C(K, ℂ) × K => LeftTranslationMap₄ p.2 p.1 :=
  continuous_prod_of_continuous_lipschitzWith (fun p : C(K, ℂ) × K => LeftTranslationMap₄ p.2 p.1) 1
    (fun y => (ContinuousMap.curry ⟨fun p : K × K => y (p.1 * p.2), by fun_prop⟩).continuous)
    fun g => LipschitzWith.of_dist_le_mul fun a b => by
      simpa [dist_eq_norm, ← map_sub] using Lt_norm g (a - b)
theorem op_nhd {K E : Type} [One K] [TopologicalSpace K] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : K → E →ₗ[ℂ] E)
    (hc : Continuous fun p : E × K => T p.2 p.1) (h1 : ∀ y, T 1 y = y) (V : Submodule ℂ E)
    (hV : FiniteDimensional ℂ V) : ∀ᶠ g in 𝓝 (1 : K), ∀ y ∈ V, ‖T g y - y‖ ≤ ‖y‖ / 2 := by
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  have hK : IsCompact (Metric.sphere (0 : V) 1) := isCompact_sphere _ _
  have c : Continuous fun p : K × V => ‖T p.1 p.2.1 - p.2.1‖ :=
    ((hc.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)).sub
      (continuous_subtype_val.comp continuous_snd)).norm
  have := hK.eventually_forall_of_forall_eventually (x₀ := (1 : K))
    (P := fun g y => ‖T g y.1 - y.1‖ < 1 / 2) fun y _ =>
      (isOpen_lt c continuous_const).mem_nhds (by simp [h1])
  filter_upwards [this] with g hg y hy
  rcases eq_or_ne y 0 with rfl | h0
  · simp
  have hn : 0 < ‖y‖ := norm_pos_iff.2 h0
  have h1 := hg ⟨((‖y‖⁻¹ : ℝ) : ℂ) • y, V.smul_mem _ hy⟩ (by
    simp [norm_smul, hn.ne'])
  simp only [map_smul, ← smul_sub, norm_smul, Complex.norm_real, norm_inv, norm_norm] at h1
  rw [inv_mul_lt_iff₀ hn] at h1
  linarith
theorem Lt_one (y : C(K, ℂ)) : LeftTranslationMap₄ 1 y = y := ContinuousMap.ext fun k => congrArg y (one_mul k)
theorem Lt_nhd (V : Submodule ℂ C(K, ℂ)) [hV : FiniteDimensional ℂ V] :
    ∀ᶠ g in 𝓝 (1 : K), ∀ y ∈ V, ‖LeftTranslationMap₄ g y - y‖ ≤ ‖y‖ / 2 :=
  op_nhd (E := C(K, ℂ)) LeftTranslationMap₄ Lt_cont Lt_one V hV
theorem Lt_fix {j : K} {u : C(K, ℂ)}
    (h : ∀ k : ℕ, ‖LeftTranslationMap₄ (j ^ k) (LeftTranslationMap₄ j u - u) - (LeftTranslationMap₄ j u - u)‖ ≤ ‖LeftTranslationMap₄ j u - u‖ / 2) : LeftTranslationMap₄ j u = u := by
  set y := LeftTranslationMap₄ j u - u with hy
  have k1 : ∀ N : ℕ, ‖LeftTranslationMap₄ (j ^ N) u - u - (N : ℂ) • y‖ ≤ N * (‖y‖ / 2) := by
    intro N
    induction N with
    | zero =>
      have : LeftTranslationMap₄ (1 : K) u = u := by ext k; simp [LeftTranslationMap₄]
      simp [this]
    | succ N ih =>
      have e0 : LeftTranslationMap₄ (j ^ (N + 1)) u = LeftTranslationMap₄ (j ^ N) (LeftTranslationMap₄ j u) := by ext k; simp [LeftTranslationMap₄, pow_succ', mul_assoc]
      have e : LeftTranslationMap₄ (j ^ (N + 1)) u - u - ((N + 1 : ℕ) : ℂ) • y =
          (LeftTranslationMap₄ (j ^ N) u - u - (N : ℂ) • y) + (LeftTranslationMap₄ (j ^ N) y - y) := by
        rw [e0, hy, map_sub]; push_cast; rw [add_smul, one_smul]; abel
      rw [e]; refine (norm_add_le _ _).trans ?_
      have := h N; push_cast; linarith
  have k2 : ∀ N : ℕ, N * (‖y‖ / 2) ≤ 2 * ‖u‖ := fun N => by
    have a1 := k1 N
    have a2 : ‖LeftTranslationMap₄ (j ^ N) u - u‖ ≤ 2 * ‖u‖ :=
      (norm_sub_le _ _).trans (by have := Lt_norm (j ^ N) u; linarith)
    have a3 := norm_sub_norm_le ((N : ℂ) • y) (LeftTranslationMap₄ (j ^ N) u - u)
    rw [norm_sub_rev ((N : ℂ) • y), norm_smul, Complex.norm_natCast] at a3
    linarith
  by_contra hne
  have hp : 0 < ‖y‖ / 2 := by have := norm_pos_iff.2 (sub_ne_zero.2 hne); positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖u‖ / (‖y‖ / 2))
  rw [div_lt_iff₀ hp] at hN
  exact absurd (k2 N) (not_le.2 hN)
def continuousMapCoeLinear : C(K, ℂ) →ₗ[ℂ] (K → ℂ) := ⟨⟨fun y => y, fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem fin_cm {α : C(K, ℂ)} (h : IsLeftFinite α) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k0 => LeftTranslationMap₄ k0 α)) := by
  have e : (Submodule.span ℂ (Set.range fun k0 => LeftTranslationMap₄ k0 α)).map continuousMapCoeLinear =
      Submodule.span ℂ (Set.range fun k0 : K => fun k => α (k0 * k)) := by
    rw [Submodule.map_span, ← Set.range_comp]; rfl
  have hi : Function.Injective (continuousMapCoeLinear (K := K)) := fun a b e => DFunLike.coe_injective e
  have : FiniteDimensional ℂ ((Submodule.span ℂ (Set.range fun k0 => LeftTranslationMap₄ k0 α)).map continuousMapCoeLinear) := e ▸ h
  exact (Submodule.equivMapOfInjective _ hi _).symm.finiteDimensional
theorem nss {α : K → ℂ} (hc : Continuous α) (h : IsLeftFinite α) :
    ∃ U ∈ 𝓝 (1 : K), ∀ j, (∀ i : ℕ, j ^ i ∈ U) → ∀ k, α (j * k) = α k := by
  let a : C(K, ℂ) := ⟨α, hc⟩
  have := fin_cm (α := a) h
  refine ⟨_, Lt_nhd (Submodule.span ℂ (Set.range fun k0 => LeftTranslationMap₄ k0 a)), fun j hj k => ?_⟩
  have h1 : LeftTranslationMap₄ 1 a = a := by ext k; simp [LeftTranslationMap₄]
  have := Lt_fix (j := j) (u := a) fun i => hj i _ (sub_mem (Submodule.subset_span ⟨j, rfl⟩)
    (Submodule.subset_span ⟨1, h1⟩))
  exact DFunLike.congr_fun this k
variable [T2Space K] [MeasurableSpace K] [BorelSpace K]
theorem int_cont {f : K → ℂ} (hf : Continuous f) : Integrable f (normalizedHaar K Set.univ) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
theorem cont_int {X : Type} [TopologicalSpace X] {f : X × K → ℂ} (hf : Continuous f) :
    Continuous fun x => ∫ k, f (x, k) ∂normalizedHaar K Set.univ := by
  have l : LipschitzWith 1 fun y : C(K, ℂ) => ∫ k, y k ∂normalizedHaar K Set.univ :=
    LipschitzWith.of_dist_le_mul fun a b => by
      rw [dist_eq_norm, ← integral_sub (int_cont a.continuous) (int_cont b.continuous), NNReal.coe_one, one_mul]
      simpa using norm_integral_le_of_norm_le_const (μ := normalizedHaar K Set.univ) (f := fun k => a k - b k)
        (C := dist a b) (ae_of_all _ fun k => by rw [← dist_eq_norm]; exact a.dist_apply_le_dist k)
  exact l.continuous.comp (ContinuousMap.curry ⟨f, hf⟩).continuous
theorem exists_leftFinite_peterWeyl_integral_ne_zero (h : PeterWeylDensity) {T : K → ℂ} (hT : Continuous T) (h0 : T ≠ 0) : ∃ α : K → ℂ, Continuous α ∧ IsLeftFinite α ∧
    (∃ U ∈ 𝓝 (1 : K), ∀ j, (∀ i : ℕ, j ^ i ∈ U) → ∀ k, α (j * k) = α k) ∧
    ∫ k, α k * T k ∂normalizedHaar K Set.univ ≠ 0 := by
  set μ := normalizedHaar K Set.univ
  have p2 : 0 < ∫ k, ‖T k‖ ^ 2 ∂μ := by
    obtain ⟨k0, hk⟩ := Function.ne_iff.1 h0
    exact (hT.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) (fun _ => by positivity) (x := k0) (by simpa using hk)
  set B := ∫ k, ‖T k‖ ∂μ
  have B0 : 0 ≤ B := integral_nonneg fun _ => norm_nonneg _
  set e := (∫ k, ‖T k‖ ^ 2 ∂μ) / (B + 1) with he
  obtain ⟨α, ac, ae, af⟩ := h K (fun k => starRingEnd ℂ (T k)) (Complex.continuous_conj.comp hT) e (by positivity)
  have lf : IsLeftFinite α := Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ
    (Set.range fun p : K × K => fun k => α (p.1 * k * p.2))) (Submodule.span_mono (by
      rintro _ ⟨k0, rfl⟩; exact ⟨(k0, 1), by simp⟩))
  refine ⟨α, ac, lf, nss ac lf, fun hz => ?_⟩
  have c1 : Continuous fun k => starRingEnd ℂ (T k) := Complex.continuous_conj.comp hT
  have e1 : ∫ k, (starRingEnd ℂ (T k) - α k) * T k ∂μ = ((∫ k, ‖T k‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    simp_rw [sub_mul]
    rw [integral_sub (int_cont (f := fun k => starRingEnd ℂ (T k) * T k) (c1.mul hT))
      (int_cont (f := fun k => α k * T k) (ac.mul hT)), hz, sub_zero, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    simp only [Complex.conj_mul', Complex.ofReal_pow]
  have e2 : ‖∫ k, (starRingEnd ℂ (T k) - α k) * T k ∂μ‖ ≤ e * B := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le ((int_cont hT).norm.const_mul e) (ae_of_all _ fun k => ?_)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (ae k).le (norm_nonneg _)
  rw [e1, Complex.norm_real, Real.norm_of_nonneg p2.le, he, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at e2
  nlinarith
variable {H : Type} [Group H] (j : K →* H) {f : H → ℂ} {α : K → ℂ}
theorem rightTranslate_average (f : H → ℂ) (α : K → ℂ) (k0 : K) : (rt (j k0) fun x => ∫ k, α k * f (x * j k) ∂normalizedHaar K Set.univ) =
    fun x => ∫ k, α (k0⁻¹ * k) * f (x * j k) ∂normalizedHaar K Set.univ := by
  funext x
  rw [← integral_mul_left_eq_self (fun k => α (k0⁻¹ * k) * f (x * j k)) k0]
  simp [rt, mul_assoc]
theorem avg_fin (hf : ∀ x, Continuous fun k => f (x * j k)) (hα : Continuous α) (hl : IsLeftFinite α) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k0 =>
      rt (j k0) fun x => ∫ k, α k * f (x * j k) ∂normalizedHaar K Set.univ)) := by
  let a : C(K, ℂ) := ⟨α, hα⟩
  have := fin_cm (α := a) hl
  let A : C(K, ℂ) →ₗ[ℂ] (H → ℂ) :=
    { toFun := fun y x => ∫ k, y k * f (x * j k) ∂normalizedHaar K Set.univ
      map_add' := fun y y' => funext fun x => by
        simp only [ContinuousMap.add_apply, add_mul, Pi.add_apply]
        exact integral_add (int_cont (y.continuous.mul (hf x))) (int_cont (y'.continuous.mul (hf x)))
      map_smul' := fun c y => funext fun x => by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, Pi.smul_apply, RingHom.id_apply]
        exact integral_const_mul _ _ }
  refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ (Set.range fun k0 => LeftTranslationMap₄ k0 a)).map A)
    (Submodule.span_le.2 ?_)
  rintro _ ⟨k0, rfl⟩
  exact ⟨LeftTranslationMap₄ k0⁻¹ a, Submodule.subset_span ⟨_, rfl⟩, (rightTranslate_average j f α k0).symm⟩
theorem avg_lev {k0 : K} (h : ∀ k, α (k0⁻¹ * k) = α k) :
    (rt (j k0) fun x => ∫ k, α k * f (x * j k) ∂normalizedHaar K Set.univ) =
      fun x => ∫ k, α k * f (x * j k) ∂normalizedHaar K Set.univ := by
  rw [rightTranslate_average]; simp only [h]
end
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
def SemilocalMaximalCompact₂ (S0 : Finset (Pl F)) (n : ℕ) : Subgroup (SAdicSymplecticGroup F S0 n) where
  carrier := {g | ((g, 1) : GA F S0 n) ∈ AdelicMaximalCompactSp S0 n}
  one_mem' := one_mem_KA
  mul_mem' := fun a b => by simpa using mul_mem_KA a b
  inv_mem' := fun a => by simpa using inv_mem_KA a
theorem mem_semilocalMaximalCompact_iff {g : SAdicSymplecticGroup F S0 n} : g ∈ SemilocalMaximalCompact₂ S0 n ↔ (∀ w, g.1 w ∈ Kre n) ∧ ∀ v : S0, g.2 v ∈ Kv n v.1 :=
  ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, one_mem _⟩⟩
theorem isCompact_semilocalMaximalCompact : IsCompact (SemilocalMaximalCompact₂ S0 n : Set (SAdicSymplecticGroup F S0 n)) := by
  have := (isCompact_univ_pi fun _ : InfinitePlace F => Kre_compact (n := n)).prod
    (isCompact_univ_pi fun v : S0 => isCompact_integralSp (n := n) (v := v.1))
  convert this using 1
  ext g; simp [mem_semilocalMaximalCompact_iff, Set.mem_pi]
instance compactSpace_semilocalMaximalCompact : CompactSpace (SemilocalMaximalCompact₂ (F := F) S0 n) := isCompact_iff_compactSpace.1 isCompact_semilocalMaximalCompact
theorem exists_congruenceLevel_subset_nhds_GS {U : Set (GS F S0 n)} (hU : U ∈ 𝓝 1) : ∃ m : ℕ, ∀ k : GS F S0 n,
    (∀ v, k v ∈ Kvc n v.1 m) → k ∈ U := by
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨I, t, ht, hs⟩ := hU
  choose m hm using fun v => exists_Kvc (ht v)
  exact ⟨Finset.univ.sup m, fun k hk => hs fun v _ =>
    hm v _ (Kvc_anti (Finset.le_sup (f := m) (Finset.mem_univ v)) (hk v))⟩
theorem exists_level_of_mem_nhds_KR : ∀ U ∈ 𝓝 (1 : SemilocalMaximalCompact₂ (F := F) S0 n), ∃ m : ℕ, ∀ k : SemilocalMaximalCompact₂ S0 n, k.1.1 = 1 →
    (∀ v, k.1.2 v ∈ Kvc n v.1 m) → k ∈ U := by
  intro U hU
  obtain ⟨V, hV, hs⟩ := (mem_nhds_induced _ _ _).1 hU
  have : (fun k : GS F S0 n => ((1, k) : SAdicSymplecticGroup F S0 n)) ⁻¹' V ∈ 𝓝 1 :=
    (Continuous.prodMk_right _).continuousAt.preimage_mem_nhds hV
  obtain ⟨m, hm⟩ := exists_congruenceLevel_subset_nhds_GS this
  refine ⟨m, fun k h1 h2 => hs ?_⟩
  have := hm _ h2
  rwa [Set.mem_preimage, ← h1] at this
end SymplecticTransfer.E5
