import Mathlib
noncomputable section
open Filter Topology MeasureTheory Submodule
open scoped Pointwise
set_option linter.unusedSectionVars false
namespace ArtinSoluble.X.A12.DefiniteUnitaryTraceFormula
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {φ h : G → ℂ}

def rt : Representation ℂ G (G → ℂ) where
  toFun u := .funLeft ℂ ℂ (· * u)
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_assoc]
@[simp] theorem rightTranslate_apply (u g : G) : rt u φ g = φ (g * u) := rfl

variable (G) in
def fins : Subalgebra ℂ (G → ℂ) where
  carrier := {φ | Continuous φ ∧ ∃ W : Submodule ℂ (G → ℂ), W.FG ∧ ∀ᶠ u in 𝓝 1, rt u φ ∈ W}
  algebraMap_mem' c := ⟨continuous_const (y := c), _, fg_span_singleton fun _ => c, .of_forall fun _ => subset_span rfl⟩
  add_mem' := fun ⟨c, _, f, e⟩ ⟨c', _, f', e'⟩ => ⟨c.add c', _, f.sup f', (e.and e').mono fun _ h => add_mem_sup h.1 h.2⟩
  mul_mem' := fun ⟨c, _, f, e⟩ ⟨c', _, f', e'⟩ => ⟨c.mul c', _, f.mul f', (e.and e').mono fun _ h => Submodule.mul_mem_mul h.1 h.2⟩

theorem exists_fg_eventually_rt_mem (h : φ ∈ fins G) (g) : ∃ W : Submodule ℂ (G → ℂ), W.FG ∧ ∀ᶠ u in 𝓝 g, rt u φ ∈ W :=
  let ⟨_, W, f, e⟩ := h
  ⟨_, f.map (rt g), (((continuous_const_mul g⁻¹).tendsto' g 1 (by simp)).eventually e).mono fun u m => ⟨_, m, by simp⟩⟩

theorem rt_mem_fins (h : φ ∈ fins G) (g) : rt g φ ∈ fins G := let ⟨W, f, e⟩ := exists_fg_eventually_rt_mem h g
  ⟨h.1.comp (continuous_mul_const g), W, f, by simpa using ((continuous_mul_const g).tendsto' 1 g (by simp)).eventually e⟩

theorem fg_span_rt_of_isCompact (h : φ ∈ fins G) {C : Set G} (c : IsCompact C) : (span ℂ (.range fun u : C => rt u.1 φ)).FG := by
  choose W f e using exists_fg_eventually_rt_mem h
  obtain ⟨t, -, ht⟩ := c.elim_nhds_subcover _ fun g _ => e g
  refine (fg_finset_sup t W fun g _ => f g).of_le (span_le.2 (Set.range_subset_iff.2 fun u => ?_))
  obtain ⟨g, a, b⟩ := Set.mem_iUnion₂.1 (ht u.2)
  exact Finset.le_sup (f := W) a b

theorem matrixCoeff_mem_fins {A : Type} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] (ρ : G →* A) (l : A →ₗ[ℝ] ℝ) (c : Continuous fun g => l (ρ g)) :
    (fun g => (l (ρ g) : ℂ)) ∈ fins G := by
  let b := Module.finBasis ℝ A
  refine ⟨Complex.continuous_ofReal.comp c, _, fg_span (Set.finite_range fun i g => (l (ρ g * b i) : ℂ)), .of_forall fun u =>
    (mem_span_range_iff_exists_fun ℂ).2 ⟨fun i => b.repr (ρ u) i, funext fun g => ?_⟩⟩
  conv_rhs => rw [rightTranslate_apply, map_mul, ← b.sum_repr (ρ u), Finset.mul_sum]
  simp

variable (Γ : Subgroup G)
def conts : Subalgebra ℂ (G → ℂ) where
  carrier := {φ | Continuous φ ∧ ∀ (γ : Γ) g, φ (γ * g) = φ g}
  algebraMap_mem' c := ⟨continuous_const (y := c), fun _ _ => rfl⟩
  add_mem' h k := ⟨h.1.add k.1, fun _ _ => congrArg₂ (· + ·) (h.2 ..) (k.2 ..)⟩
  mul_mem' h k := ⟨h.1.mul k.1, fun _ _ => congrArg₂ (· * ·) (h.2 ..) (k.2 ..)⟩

def aut : Submodule ℂ (G → ℂ) := (conts Γ ⊓ fins G).toSubmodule

def po (h : G → ℂ) (x : G) : ℂ := ∑' γ : Γ, h (γ * x)

structure Good (K : Subgroup G) : Prop where
  isOpen : IsOpen (K : Set G)
  compact : IsCompact (K : Set G)
  finite : ∀ C : Set G, IsCompact C → {γ : Γ | γ.1 ∈ C}.Finite
  cocompact : ∃ C : Set G, IsCompact C ∧ ∀ g, ∃ γ : Γ, γ.1 * g ∈ C

variable (G) in
def Separates : Prop := ∀ x y : G, x ≠ y → ∃ a : G → ℝ, (fun g => (a g : ℂ)) ∈ fins G ∧ a x ≠ a y

variable [T2Space G]
theorem indicator_mem_fins {S : Set G} (c : IsCompact S) (o : IsOpen S) : S.indicator 1 ∈ fins G := by
  obtain ⟨V, m, le⟩ := compact_open_separated_mul_right c o le_rfl
  refine ⟨IsClopen.continuous_indicator ⟨c.isClosed, o⟩ continuous_one, _, fg_span_singleton (S.indicator 1), ?_⟩
  filter_upwards [m, inv_mem_nhds_one G m] with u a b
  exact subset_span (funext fun g => Set.indicator_eq_indicator ⟨fun k => le ⟨_, k, u⁻¹, b, by simp⟩, fun k => le ⟨g, k, u, a, rfl⟩⟩ rfl)

variable {Γ} {K : Subgroup G} [LocallyCompactSpace G]

theorem Good.poincareSeries_locally_finite (H : Good Γ K) (s : HasCompactSupport h) (x) : ∃ t : Finset Γ, ∀ᶠ y in 𝓝 x, HasSum (fun γ : Γ => h (γ * y)) (∑ γ ∈ t, h (γ * y)) :=
  let ⟨_, c, m⟩ := exists_compact_mem_nhds x
  ⟨(H.finite _ (s.isCompact.mul c.inv)).toFinset, eventually_of_mem m fun y k => hasSum_sum_of_ne_finset_zero fun γ n =>
    image_eq_zero_of_notMem_tsupport fun l => n ((Set.Finite.mem_toFinset _).2 ⟨_, l, y⁻¹, by simpa, by simp⟩)⟩

theorem Good.poincareSeries_mem_conts (H : Good Γ K) (c : Continuous h) (s : HasCompactSupport h) : po Γ h ∈ conts Γ := by
  refine ⟨continuous_iff_continuousAt.2 fun x => ?_, fun γ g => by simpa [po, mul_assoc] using (Equiv.mulRight γ).tsum_eq fun δ => h (δ * g)⟩
  obtain ⟨t, e⟩ := H.poincareSeries_locally_finite s x
  exact (show Continuous fun y => ∑ γ ∈ t, h (γ * y) by fun_prop).continuousAt.congr (e.mono fun _ h => h.tsum_eq.symm)

theorem Good.poincareSeries_mem_aut (H : Good Γ K) (c : h ∈ fins G) (s : HasCompactSupport h) : po Γ h ∈ aut Γ := by
  let S : Submodule ℂ (G → ℂ) := ⟨⟨⟨{h | ∀ x, Summable fun γ : Γ => h (γ * x)}, fun a b x => (a x).add (b x)⟩, fun _ => summable_zero⟩, fun c _ a x => (a x).mul_left c⟩
  obtain ⟨L, hL⟩ := LinearMap.exists_extend (p := S) (V' := G → ℂ) ⟨⟨fun h => po Γ h, fun a b => funext fun x => (a.2 x).tsum_add (b.2 x)⟩,
    fun c a => funext fun x => (a.2 x).tsum_mul_left c⟩
  obtain ⟨c, W, f, e⟩ := c
  refine ⟨H.poincareSeries_mem_conts c s, (H.poincareSeries_mem_conts c s).1, _, f.map L, e.mono fun u m => ⟨_, m, (LinearMap.congr_fun hL ⟨rt u h, fun x => ?_⟩).trans ?_⟩⟩
  · simpa [mul_assoc] using (H.poincareSeries_locally_finite s (x * u)).choose_spec.self_of_nhds.summable
  · ext; simp [po, mul_assoc]

variable [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure] {D : Set G}

theorem Separates.eq_zero (sep : Separates G) (c : Continuous h) (s : HasCompactSupport h) (z : ∀ a ∈ fins G, ∫ g, a g * h g ∂μ = 0) (x) : h x = 0 := by
  let A : Subalgebra ℝ C(G, ℝ) := ((fins G).restrictScalars ℝ).comap ((Complex.ofRealAm.compLeft G).comp (ContinuousMap.coeFnAlgHom ℝ))
  have hA : A.SeparatesPoints := fun x y n => let ⟨a, m, n⟩ := sep x y n; ⟨a, ⟨⟨a, Complex.continuous_re.comp m.1⟩, m, rfl⟩, n⟩
  have I (b : C(G, ℝ)) : Integrable (fun g => b g • h g) μ := (b.2.smul c).integrable_of_hasCompactSupport (s.smul_left (f := b))
  have all (b : C(G, ℝ)) : ∫ g, b g • h g ∂μ = 0 := eq_of_forall_dist_le fun ε e => by
    obtain ⟨δ, δ0, l⟩ := exists_pos_mul_lt e (∫ g, ‖h g‖ ∂μ)
    obtain ⟨a, m, n⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints hA b s δ0
    rw [← show ∫ g, a g • h g ∂μ = 0 from z _ m, dist_eq_norm', ← integral_sub (I a) (I b)]
    rw [← integral_mul_const] at l
    refine (norm_integral_le_of_norm_le ((c.integrable_of_hasCompactSupport s).norm.mul_const δ) (.of_forall fun g => ?_)).trans l.le
    rw [← sub_smul, norm_smul, mul_comm]
    rcases eq_or_ne (h g) 0 with k | k
    exacts [by simp [k], mul_le_mul_of_nonneg_left (n g (subset_closure k)).le (norm_nonneg _)]
  have (l : ℂ →L[ℝ] ℝ) : l (h x) = 0 := by_contra fun n => by
    have e := l.integral_comp_comm (I ⟨l ∘ h, l.2.comp c⟩)
    simp only [all, map_zero, map_smul] at e
    exact (((l.continuous.comp c).mul (l.continuous.comp c)).integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := μ) (s.comp_left (map_zero l)).mul_left
      (fun _ => mul_self_nonneg _) (mul_ne_zero n n)).ne' e
  exact Complex.ext (this Complex.reCLM) (this Complex.imCLM)

variable [Countable Γ] (H : Good Γ K) (hD : IsFundamentalDomain Γ D μ)
include hD

theorem unfold_poincareSeries (c : Continuous h) (s : HasCompactSupport h) (m : φ ∈ conts Γ) : ∫ g in D, po Γ h g * φ g ∂μ = ∫ g, h g * φ g ∂μ := by
  have c' : Continuous fun g => h g * φ g := c.mul m.1
  have I := c'.integrable_of_hasCompactSupport (μ := μ) s.mul_right
  rw [hD.integral_eq_tsum'' _ I, ← integral_tsum]
  · simp only [Subgroup.smul_def, smul_eq_mul, m.2, tsum_mul_right, po]
  · exact fun γ => (c'.comp (continuous_const_mul γ.1)).aestronglyMeasurable
  · exact (hD.lintegral_eq_tsum'' fun g => ‖h g * φ g‖ₑ).symm.trans_ne I.2.ne

include H
theorem Good.volume : μ D ≠ ⊤ := by
  obtain ⟨C, c, h⟩ := H.cocompact
  refine ne_top_of_le_ne_top (c.measure_ne_top (μ := μ)) ?_
  rw [hD.measure_eq_tsum C]
  refine le_trans (measure_mono fun g m => ?_) (measure_iUnion_le fun γ : Γ => γ • C ∩ D)
  obtain ⟨γ, k⟩ := h g
  exact Set.mem_iUnion.2 ⟨γ⁻¹, Set.mem_inv_smul_set_iff.2 k, m⟩

theorem Good.integrable (m : φ ∈ conts Γ) : IntegrableOn φ D μ :=
  let ⟨_, c, h⟩ := H.cocompact; let ⟨B, b⟩ := c.exists_bound_of_continuousOn m.1.continuousOn
  Measure.integrableOn_of_bounded (M := B) (H.volume hD) m.1.aestronglyMeasurable (.of_forall fun g => let ⟨γ, k⟩ := h g; m.2 γ g ▸ b _ k)

def Good.int : conts Γ →ₗ[ℂ] ℂ where
  toFun φ := ∫ g in D, φ.1 g ∂μ
  map_add' a b := integral_add (H.integrable hD a.2) (H.integrable hD b.2)
  map_smul' c a := integral_smul c a.1

theorem Good.eq_zero (sep : Separates G) (E : conts Γ) (z : ∀ φ : conts Γ, φ.1 ∈ fins G → H.int hD (E * φ) = 0) (x) : E.1 x = 0 := by
  have c := H.compact.smul x
  have m := indicator_mem_fins c (H.isOpen.smul x)
  have s : HasCompactSupport ((x • (K : Set G)).indicator (1 : G → ℂ)) := .intro c fun _ n => Set.indicator_of_notMem n _
  have := sep.eq_zero (μ := μ) (m.1.mul E.2.1) s.mul_right (fun a k => ?_) x
  · simpa [Set.mem_smul_set_iff_inv_smul_mem] using this
  have A := H.poincareSeries_mem_aut (mul_mem k m) s.mul_left
  have e := z ⟨_, A.1⟩ A.2
  rw [mul_comm E] at e
  simpa only [Pi.mul_apply, mul_assoc] using (unfold_poincareSeries hD (mul_mem k m).1 s.mul_left E.2).symm.trans e

theorem Good.trace (sep : Separates G) {f : G → ℂ} (c : Continuous f) (s : HasCompactSupport f) {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (j : V →ₗ[ℂ] G → ℂ) (inj : ∀ v, j v = 0 → v = 0) (le : ∀ v, j v ∈ aut Γ) (T : V →ₗ[ℂ] V)
    (ran : ∀ φ ∈ aut Γ, ∃ v, ∀ g, j v g = ∫ u, f u * φ (g * u) ∂μ) (hT : ∀ v g, j (T v) g = ∫ u, f u * j v (g * u) ∂μ) :
    T.trace ℂ V = ∫ g in D, ∑' γ : Γ, f (g⁻¹ * γ * g) ∂μ := by
  have c' (x : G) : Continuous fun y => f (x⁻¹ * y) := by fun_prop
  have s' (x : G) : HasCompactSupport fun y => f (x⁻¹ * y) := s.comp_homeomorph (.mulLeft x⁻¹)
  let Q (x) : conts Γ := ⟨_, H.poincareSeries_mem_conts (c' x) (s' x)⟩
  let J (v) : conts Γ := ⟨j v, (le v).1⟩
  have hQ (x) (φ : conts Γ) : H.int hD (Q x * φ) = ∫ u, f u * φ.1 (x * u) ∂μ :=
    (unfold_poincareSeries hD (c' x) (s' x) φ.2).trans (by rw [← integral_mul_left_eq_self _ x]; simp only [inv_mul_cancel_left])
  have (l : V →ₗ[ℂ] ℂ) : ∃ k : conts Γ, ∀ (φ : conts Γ) v, (∀ g, j v g = ∫ u, f u * φ.1 (g * u) ∂μ) → H.int hD (k * φ) = l v := by
    have m := eq_top_iff'.1 (span_eq_top_of_ne_zero (R := ℂ) (M := V) (s := .range fun x => (LinearMap.proj x).comp j)
      fun v n => Set.exists_range_iff.2 (not_forall.1 fun h => n (inj v (funext h)))) l
    induction m using span_induction with
    | mem _ m => obtain ⟨x, rfl⟩ := m; exact ⟨Q x, fun φ v e => (hQ x φ).trans (e x).symm⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ a b => obtain ⟨⟨k, a⟩, k', b⟩ := a, b; exact ⟨k + k', fun φ v e => by simp [add_mul, a φ v e, b φ v e]⟩
    | smul z _ _ a => obtain ⟨k, a⟩ := a; exact ⟨z • k, fun φ v e => by simp [a φ v e]⟩
  let b := Module.finBasis ℂ V
  choose k hk using fun i => this (b.coord i)
  have e (x) := H.eq_zero hD sep (Q x - ∑ i, j (b i) x • k i) (fun φ m => by
    obtain ⟨v, e⟩ := ran φ ⟨φ.2, m⟩
    simp only [sub_mul, Finset.sum_mul, smul_mul_assoc, map_sub, map_sum, map_smul, hk _ φ v e, hQ, ← e, sub_eq_zero]
    conv_lhs => rw [← b.sum_repr v, map_sum]
    simp [mul_comm]) x
  trans H.int hD (∑ i, k i * J (b i))
  · rw [map_sum, T.trace_eq_matrix_trace ℂ b]
    exact Finset.sum_congr rfl fun i _ => by simp [hk i (J (b i)) _ (hT _), LinearMap.toMatrix_apply]
  · exact integral_congr_ae (.of_forall fun x => Eq.symm (by simpa [Q, J, po, sub_eq_zero, mul_assoc, mul_comm (j _ x)] using e x))

end ArtinSoluble.X.A12.DefiniteUnitaryTraceFormula
