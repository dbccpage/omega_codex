import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.CommonKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.UniversalCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AnalyticCharacters.LinePoints

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Topology
section
variable {p : ℕ} [Fact p.Prime]
theorem continuous_coeff_of_continuous_values {T : Type} [TopologicalSpace T] {r : ℝ} (r0 : 0 < r) (k : ℕ) : ∀ (F : T → ℂ_[p]⟦X⟧) (M : ℝ), (∀ t, Bd r M (F t)) →
    (∀ z, z ≠ 0 → ‖z‖ < r → Continuous fun t => sv (F t) z) → Continuous fun t => coeff k (F t) := by
  have key : ∀ (f : ℂ_[p]⟦X⟧) (M : ℝ), Bd r M f → Bd r (M / r) (mk fun n => coeff (n + 1) f) ∧
      ∀ z, ‖z‖ < r → sv f z = coeff 0 f + z * sv (mk fun n => coeff (n + 1) f) z := fun f M b => by
    refine ⟨fun n => ?_, fun z hz => ?_⟩
    · rw [coeff_mk, le_div_iff₀ r0, mul_assoc, ← pow_succ]; exact b _
    · rw [sv, (mp_summable b hz).tsum_eq_zero_add, sv, ← tsum_mul_left]
      simp only [coeff_mk, pow_zero, mul_one]
      congr 1; exact tsum_congr fun n => by ring
  have h0 : ∀ (F : T → ℂ_[p]⟦X⟧) (M : ℝ), (∀ t, Bd r M (F t)) →
      (∀ z, z ≠ 0 → ‖z‖ < r → Continuous fun t => sv (F t) z) → Continuous fun t => coeff 0 (F t) := fun F M b c => by
    refine continuous_of_uniform_approx_of_continuous fun U hU => ?_
    obtain ⟨ε, e0, hε⟩ := Metric.mem_uniformity_dist.1 hU
    obtain ⟨z, z0, hz⟩ := NormedField.exists_norm_lt ℂ_[p] (r := min r (ε / (|M / r| + 1))) (by positivity)
    have z1 := hz.trans_le (min_le_left _ _)
    have z2 := (lt_div_iff₀ (by positivity)).1 (hz.trans_le (min_le_right _ _))
    refine ⟨_, c z (norm_pos_iff.1 z0) z1, fun t => hε ?_⟩
    rw [(key _ _ (b t)).2 z z1, dist_self_add_right, norm_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((mp_le (key _ _ (b t)).1 z1.le).trans ?_) z0.le) z2
    linarith [le_abs_self (M / r)]
  induction k with
  | zero => exact h0
  | succ k ih =>
    intro F M b c
    have := ih (fun t => mk fun n => coeff (n + 1) (F t)) _ (fun t => (key _ _ (b t)).1) fun z z0 hz =>
      (((c z z0 hz).sub (h0 F M b c)).div_const z).congr fun t => by rw [Pi.sub_apply, (key _ _ (b t)).2 z hz]; field_simp; ring
    simpa using this
variable {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {h : ℕ} (x : Ix h → Q) (ζ : CharacterSpace₂ p O)
variable (O) in
def generatorValueForms : Submodule ℂ_[p] ({l : Q → ℂ_[p] // IsBoundedHom O l} → ℂ_[p]) := Submodule.span _ (Set.range fun i l => l.1 (x i))
def germCoeffFormSubalgebra : Subalgebra ℂ_[p] (CharacterSpace₂ p O → ℂ_[p]) where
  carrier := {φ | ∃ F : {l : Q → ℂ_[p] // IsBoundedHom O l} → ℂ_[p]⟦X⟧, (∀ l, IsGermAt l.1 ζ φ (F l)) ∧ ∀ k, (fun l => coeff k (F l)) ∈ generatorValueForms O x ^ k}
  mul_mem' := by
    rintro φ φ' ⟨F, a, b⟩ ⟨F', a', b'⟩
    refine ⟨F * F', fun l => ?_, fun k => ?_⟩
    · obtain ⟨⟨M, b⟩, g⟩ := a l
      obtain ⟨⟨M', b'⟩, g'⟩ := a' l
      exact ⟨⟨_, series_bounded_mul (by positivity) b b'⟩, fun z ψ hz e => by rw [Pi.mul_apply, g z ψ hz e, g' z ψ hz e, Pi.mul_apply, mp_mul b b' hz]⟩
    · have : (fun l => coeff k ((F * F') l)) = ∑ c ∈ Finset.HasAntidiagonal.antidiagonal k, (fun l => coeff c.1 (F l)) * fun l => coeff c.2 (F' l) := by
        ext l; simp [coeff_mul]
      rw [this]
      refine sum_mem fun c hc => ?_
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hc, pow_add]
      exact Submodule.mul_mem_mul (b _) (b' _)
  add_mem' := by
    rintro φ φ' ⟨F, a, b⟩ ⟨F', a', b'⟩
    refine ⟨F + F', fun l => ?_, fun k => ?_⟩
    · obtain ⟨⟨M, b⟩, g⟩ := a l
      obtain ⟨⟨M', b'⟩, g'⟩ := a' l
      exact ⟨⟨_, series_bounded_add (by positivity) (series_bounded_mono b (by positivity) le_rfl (le_max_left _ _)) (series_bounded_mono b' (by positivity) le_rfl (le_max_right _ _))⟩,
        fun z ψ hz e => by rw [Pi.add_apply, g z ψ hz e, g' z ψ hz e, Pi.add_apply, mp_add b b' hz]⟩
    · convert add_mem (b k) (b' k) using 2 with l
      simp
  algebraMap_mem' := fun c => by
    refine ⟨fun _ => C c, fun l => ⟨(rw_C c).1, fun z ψ _ _ => by simp [mp_C]⟩, fun k => ?_⟩
    rcases k with _ | k
    · rw [pow_zero, Submodule.mem_one]; exact ⟨c, by ext; simp⟩
    · convert zero_mem (generatorValueForms (p := p) O x ^ (k + 1)) using 2; simp
theorem isClosed_generatorValueForms (k : ℕ) : IsClosed ((generatorValueForms (p := p) O x ^ k : Submodule ℂ_[p] _) : Set ({l : Q → ℂ_[p] // IsBoundedHom O l} → ℂ_[p])) := by
  have : FiniteDimensional ℂ_[p] (generatorValueForms (p := p) O x ^ k : Submodule ℂ_[p] _) :=
    Module.Finite.iff_fg.2 ((Submodule.fg_span (Set.finite_range _)).pow k)
  exact Submodule.closed_of_finiteDimensional _
theorem generatorForms_poly (k : ℕ) {φ} (H : φ ∈ generatorValueForms (p := p) O x ^ k) : ∃ g : MvPolynomial (Ix h) ℂ_[p], ∀ l, φ l = MvPolynomial.eval (l.1 ∘ x) g := by
  induction H using Submodule.pow_induction_on_left' with
  | algebraMap c => exact ⟨.C c, fun l => by simp⟩
  | add a b _ _ _ ia ib =>
    obtain ⟨g, e⟩ := ia; obtain ⟨g', e'⟩ := ib
    exact ⟨g + g', fun l => by simp [e, e']⟩
  | mem_mul m hm _ a _ ia =>
    obtain ⟨g, e⟩ := ia
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hm
    exact ⟨(∑ i, .C (c i) * .X i) * g, fun l => by simp [e]⟩
end
section
variable (qe : CharacterDiscOfFreeGroup) {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (S : NodalCurveWithGroup p Y.Q Y.g) {O : Subgroup Y.Q} {h : ℕ} {x : Ix h → Y.Q} (hx : Y.IsSurfaceSystemOf O x) (ch : SubgroupLayerCondition O)
include hx
theorem mem_of_isClosed_of_mem_closure_range {E : Type} [TopologicalSpace E] {V : Set E} (hV : IsClosed V) {F : O → E} (c : Continuous F)
    (H : ∀ w : O, w.1 ∈ Subgroup.closure (Set.range x) → F w ∈ V) (u : O) : F u ∈ V := by
  obtain ⟨o, z, e, s⟩ := hx
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen o).isCompact
  have le : Subgroup.closure (Set.range z) ≤ (Subgroup.closure (Set.range x)).comap O.subtype := (Subgroup.closure_le _).2 (by
    rintro _ ⟨i, rfl⟩; exact Subgroup.subset_closure ⟨i, e i⟩)
  exact (hV.preimage c).closure_subset_iff.2 (fun w hw => H w (le hw)) (dense_closure_of_isProPSurfaceGroup z (exists_index_eq_prime_pow_of_isOpen Y O o) s u)
theorem closure_range_generators_le : Subgroup.closure (Set.range x) ≤ O := (Subgroup.closure_le _).2 (by rintro _ ⟨i, rfl⟩; exact generator_mem_subgroup₄ hx i)
theorem eval_mem_germCoeffFormSubalgebra {ζ : CharacterSpace₂ p O} (o : ∀ u ∈ O, ζ.1 u = 1) {u} (hu : u ∈ O) : (fun ψ : CharacterSpace₂ p O => ψ.1 u) ∈ germCoeffFormSubalgebra x ζ := by
  have le := closure_range_generators_le hx
  have : (fun l => l.1 u) ∈ generatorValueForms (p := p) O x := by
    have c := isClosed_generatorValueForms (p := p) (O := O) x 1
    rw [pow_one] at c
    refine mem_of_isClosed_of_mem_closure_range hx c (F := fun u l => l.1 u.1) (continuous_pi fun l => l.2.1.2.1.domRestrict) ?_ ⟨u, hu⟩
    rintro ⟨w, m⟩ hw
    change (fun l => l.1 w) ∈ generatorValueForms (p := p) O x
    change w ∈ _ at hw
    clear m
    induction hw using Subgroup.closure_induction with
    | mem _ m => obtain ⟨d, rfl⟩ := m; exact Submodule.subset_span ⟨d, rfl⟩
    | one => convert zero_mem (generatorValueForms (p := p) O x) using 2 with l; exact twistedCocycle_one_eq_zero l.2.1
    | mul a b ha hb ia ib => convert add_mem ia ib using 2 with l; simpa using (l.2.1.2.2.2 a (le ha) b (le hb)).2
    | inv a ha ia => convert neg_mem ia using 2 with l; simpa using (cocycle_inv₂ l.2.1 (le ha)).2
  refine ⟨fun l => ex (l.1 u), fun l => ⟨⟨_, coeff_bound_exp_of_isBoundedHom l.2 hu⟩, fun z ψ _ e => (e u hu).trans (by rw [mp_ex, o u hu, one_mul])⟩, fun k => ?_⟩
  convert Submodule.smul_mem _ (algebraMap ℚ ℂ_[p] (1 / k.factorial)) (Submodule.pow_mem_pow _ this k) using 2 with l
  simp [ex, mul_comm]
include qe S ch
theorem kc_mem_germCoeffFormSubalgebra (qw : ProperRingLawsAndGerms) {ζ : CharacterSpace₂ p O} (o : ∀ u ∈ O, ζ.1 u = 1) (i j) {u} (hu : u ∈ O) : (fun ψ : CharacterSpace₂ p O => kc O x i ψ.1 j u) ∈ germCoeffFormSubalgebra x ζ := by
  have k := fun ψ : CharacterSpace₂ p O => kc_cocycle_and_comp_eq_kv qe S hx ch ψ.2.1 i j
  have le := closure_range_generators_le hx
  have q1 := fun u hu => eval_mem_germCoeffFormSubalgebra hx o (u := u) hu
  have w : ∀ w ∈ Subgroup.closure (Set.range x), (fun ψ : CharacterSpace₂ p O => kc O x i ψ.1 j w) ∈ germCoeffFormSubalgebra x ζ := fun w hw => by
    induction hw using Subgroup.closure_induction with
    | mem _ m =>
      obtain ⟨d, rfl⟩ := m
      convert sub_mem (SMulMemClass.smul_mem (standardSymplecticMatrix₃ j d : ℂ_[p]) (sub_mem (q1 _ (generator_mem_subgroup₄ hx i)) (one_mem _))) (SMulMemClass.smul_mem (standardSymplecticMatrix₃ i d : ℂ_[p]) (sub_mem (q1 _ (generator_mem_subgroup₄ hx j)) (one_mem _))) using 2 with ψ
      refine (congrFun (k ψ).2 d).trans ?_
      simp [kv, mul_comm]
    | one => convert zero_mem (germCoeffFormSubalgebra x ζ) using 2 with ψ; exact twistedCocycle_one_eq_zero (k ψ).1
    | mul a b ha hb ia ib => convert add_mem ia (mul_mem (q1 a (le ha)) ib) using 2 with ψ; exact ((k ψ).1.2.2.2 a (le ha) b (le hb)).2
    | inv a ha ia => convert neg_mem (mul_mem (q1 a⁻¹ (inv_mem (le ha))) ia) using 2 with ψ; exact (cocycle_inv₂ (k ψ).1 (le ha)).2
  have : ∀ (u : O) (l : {l // IsBoundedHom O l}), ∃ f, IsGermAt l.1 ζ (fun ψ : CharacterSpace₂ p O => kc O x i ψ.1 j u) f := fun u l => by
    obtain ⟨_, _, _, _, -, g⟩ := exists_isGermAt_sum_exp_mul l.2 (wt_zero_of_mem_la l.2 (kc_apply_mem_la qe S hx ch qw i j u.2)) (ζ := ζ) ⟨0, by simpa using o⟩ 0
    exact ⟨_, g⟩
  choose F hF using this
  obtain ⟨r, r0, hr⟩ := NormedField.exists_norm_lt ℂ_[p] (r := (p : ℝ)⁻¹) (inv_pos.2 (one_pos.trans rw_p1))
  refine ⟨F ⟨u, hu⟩, hF _, fun n => mem_of_isClosed_of_mem_closure_range hx (isClosed_generatorValueForms x n) (F := fun u l => coeff n (F u l)) (continuous_pi fun l => ?_) (fun v hv => ?_) ⟨u, hu⟩⟩
  · refine continuous_coeff_of_continuous_values r0 n (F · l) 1 (fun t => mp_max (hF t l).1.choose_spec hr fun z hz => ?_) fun z _ hz => ?_
    · obtain ⟨ψ, e⟩ := exists_character_eq_mul_exp l.2 ζ (hz.trans_lt hr)
      rw [← (hF t l).2 z ψ (hz.trans_lt hr) fun u _ => e u]
      exact norm_kc_le_one qe S hx ch ψ i j t.2
    · obtain ⟨ψ, e⟩ := exists_character_eq_mul_exp l.2 ζ (hz.trans hr)
      exact (k ψ).1.2.1.domRestrict.congr fun t => (hF t l).2 z ψ (hz.trans hr) fun u _ => e u
  · obtain ⟨G, a, b⟩ := w v hv
    rw [show F v = G from funext fun l => gj_unique l.2 (hF v l) (a l)]
    exact b n
end
theorem coefficientsAtOnePolynomial_of_kernelValuesFinrank (hY : ProPGrothendieck.HyperbolicCurves.CharacterDiscOfFreeGroup ∧ ProPGrothendieck.HyperbolicCurves.ProperRingLawsAndGerms ∧ ProPGrothendieck.HyperbolicCurves.ProperSmallGrowthVanishing ∧ ProPGrothendieck.HyperbolicCurves.AnalyticAlgebraDomainProperties ∧ ProPGrothendieck.HyperbolicCurves.TT ∧ ProPGrothendieck.HyperbolicCurves.SL ∧ ProPGrothendieck.HyperbolicCurves.GaloisActionAndLayers ∧ ProPGrothendieck.HyperbolicCurves.WeightsZeroAndOne₂ ∧ ProPGrothendieck.HyperbolicCurves.KoszulCocycleRows ∧ ProPGrothendieck.HyperbolicCurves.KernelValuesFinrank) : ProPGrothendieck.HyperbolicCurves.CoefficientsAtOnePolynomial := by
  intro p _ Y S O h x hx ch φ hφ k
  by_cases e : ∃ ζ : CharacterSpace₂ p O, ∀ u ∈ O, ζ.1 u = 1
  swap
  · exact ⟨0, fun l ψ f _ o => (e ⟨ψ, o⟩).elim⟩
  obtain ⟨ζ, o⟩ := e
  have : L0 p O x ≤ germCoeffFormSubalgebra x ζ := Algebra.adjoin_le (by
    rintro _ ⟨i, j, u, hu, rfl | rfl⟩
    exacts [kc_mem_germCoeffFormSubalgebra hY.1 S hx ch hY.2.1 o i j hu, eval_mem_germCoeffFormSubalgebra hx o hu])
  obtain ⟨F, a, b⟩ := this hφ
  obtain ⟨g, e⟩ := generatorForms_poly x k (b k)
  refine ⟨g, fun l ψ f hl o' G => ?_⟩
  rw [gj_unique (ζ := ζ) hl ⟨G.1, fun z ξ hz t => G.2 z ξ hz fun u hu => by rw [t u hu, o u hu, o' u hu]⟩ (a ⟨l, hl⟩)]
  exact e ⟨l, hl⟩
end ProPGrothendieck.HyperbolicCurves
