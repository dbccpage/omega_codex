import Gln.GaussianModel.ArthurParameters.BaseChange.Cusp.ExtremeCell

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace ArthurParameters.Change.Cusp
open NumberField Matrix MeasureTheory Filter Topology Chevalley Cartan Arithmetic
open _root_.ArthurParameters.Spectrum.Induce hiding cut cell act dot conv sum
open GaussianFoundations.Ideles (Place arch cube Idele)
open scoped AdeleRing Pointwise MatrixGroups ENNReal
variable {ι ι' n R S E : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] [Field E]
  [NumberField E] {C : Cartan ι} {C' : Cartan ι'} (G : Chevalley C n)
variable {A H : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A] [SecondCountableTopology A] [T2Space A] [MeasurableSpace A]
  [BorelSpace A] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H] [T2Space H] [MeasurableSpace H]
  [BorelSpace H] {Λ P : Subgroup A} {Δ : Subgroup H} [DiscreteTopology Λ] [DiscreteTopology Δ] [MeasurableSpace (H ⧸ Δ)] [BorelSpace (H ⧸ Δ)]
  (m : Measure (H ⧸ Δ)) [IsProbabilityMeasure m] [SMulInvariantMeasure H _ m] {μ : Measure A} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {pr : P →* H}
  (split : IsSplit (Λ.subgroupOf P) Δ pr) (closed : IsClosed (P : Set A)) (normal : ∀ γ ∈ Λ, ∀ ρ ∈ P, γ * ρ * γ⁻¹ ∈ P) {V : Set A} (hV : IsOpen V)
  {Y : Set (A ⧸ Λ)} (mY : MeasurableSet Y) (reps : ∀ x ∈ Y, ∃ g ∈ V, ∃ ρ : P, ↑(g * ρ.1) = x)

include split closed normal hV mY reps

theorem exists_vector {Ψ : A ⧸ Λ → ℂ} (mΨ : Measurable Ψ) (inv : ∀ (g : A) ρ, pr ρ = 1 → Ψ ↑(g * ρ.1) = Ψ g) {F} (mF : Measurable F) (le : ∀ x, ‖Ψ x‖ₑ ^ 2 ≤ F x) {N : ℕ}
    (lt : ∫⁻ x, F x ∂cover Λ μ < N * ∫⁻ x in Y, ‖Ψ x‖ₑ ^ 2 ∂cover Λ μ) :
    ∃ g ∈ V, ∃ φ : Lp ℂ 2 m, ‖φ‖ = 1 ∧ ∀ {J : Type} (O : Finset J) (h : J → P) (z : ℂ) a,
      (∀ ρ : P, a * ‖∑ y ∈ O, Ψ ↑(g * ((h y)⁻¹ * ρ).1) - z * Ψ ↑(g * ρ.1)‖ₑ ^ 2 ≤ F ↑(g * ρ.1)) → a * ‖∑ y ∈ O, regular H m (pr (h y)) φ - z • φ‖ₑ ^ 2 ≤ N := by
  have : LocallyCompactSpace P := closed.locallyCompactSpace
  have : SecondCountableTopology P := inferInstanceAs (SecondCountableTopology (P : Set A))
  have : DiscreteTopology (Λ.subgroupOf P) := .of_continuous_injective (f := fun δ : Λ.subgroupOf P => (⟨δ, δ.2⟩ : Λ)) (by fun_prop) fun _ _ e => by simpa using e
  obtain ⟨ν, _, _, int⟩ := split.exists_haar m
  have hw := isWeight (Λ.subgroupOf P)
  replace int := int _ hw
  have one : ∫⁻ ρ, weight (Λ.subgroupOf P) ρ ∂ν = 1 := by simpa using int 1 measurable_one
  have : ν.inv.IsOpenPosMeasure := by
    have : NeZero ν.inv := ⟨fun e => by simp [show ν = 0 by simpa [Measure.inv_def 0] using congrArg Measure.inv e] at one⟩
    infer_instance
  have : ν.IsOpenPosMeasure := ν.inv_inv ▸ inferInstance
  obtain ⟨g, hg, lt⟩ := exists_orbit μ normal ν hw one hV mF (((mΨ.enorm.pow_const 2).const_mul N).indicator mY) (fun x ne => reps x (Set.mem_of_indicator_ne_zero ne))
    (by rwa [lintegral_indicator mY, lintegral_const_mul' _ _ (by simp)])
  obtain ⟨f, mf, e⟩ : ∃ f : H ⧸ Δ → ℂ, Measurable f ∧ ∀ ρ, f (pr ρ) = Ψ ↑(g * ρ.1) := by
    obtain ⟨j, c, e, rat⟩ := split.split
    refine ⟨fun η => Ψ ↑(g * (j (sec Δ η)).1), mΨ.comp (QuotientGroup.measurable_coe.comp (by fun_prop)), fun ρ => ?_⟩
    refine .trans (congrArg Ψ (QuotientGroup.eq.2 ?_)) (inv _ (ρ⁻¹ * j (pr ρ)) (by simp [e]))
    simpa [mul_assoc, Subgroup.mem_subgroupOf] using rat _ (QuotientGroup.eq.1 (mk_sec (Λ := Δ) (pr ρ)))
  have below {θ} (mθ : Measurable θ) (le : ∀ ρ, θ ↑(pr ρ) ≤ F ↑(g * ρ.1)) : ∫⁻ η, θ η ∂m < N * ∫⁻ η, ‖f η‖ₑ ^ 2 ∂m := by
    rw [← lintegral_const_mul' _ _ (by simp), ← int θ mθ, ← int _ (by fun_prop)]
    exact (lintegral_mono fun ρ => by grw [le]).trans_lt (lt.trans_le (lintegral_mono fun ρ => by grw [Y.indicator_le_self _ _, e]))
  have self := below (mf.enorm.pow_const 2) fun ρ => e ρ ▸ le _
  obtain ⟨φ, ae⟩ := exists_lp mf self.lt_top
  rw [lintegral_norm_sq ae] at self below
  have ne : φ ≠ 0 := fun e => by simp [e] at self
  refine ⟨g, hg, (‖φ‖ : ℂ)⁻¹ • φ, norm_smul_inv_norm ne, fun O h z a le => ?_⟩
  have := below (θ := fun η => a * ‖∑ y ∈ O, f ((pr (h y))⁻¹ • η) - z * f η‖ₑ ^ 2) (by fun_prop) fun ρ => by simpa only [← e, map_mul, map_inv] using! le ρ
  rw [lintegral_const_mul _ (by fun_prop), lintegral_norm_sq (φ := ∑ y ∈ O, regular H m (pr (h y)) φ - z • φ)] at this
  · simp only [map_smul, ← Finset.smul_sum, smul_comm z, ← smul_sub]
    grw [enorm_smul, mul_pow, mul_left_comm, this, mul_left_comm, ← mul_pow, ← enorm_smul, ← ofReal_norm, show ‖(‖φ‖ : ℂ)⁻¹ • φ‖ = 1 from norm_smul_inv_norm ne]; simp
  refine (Lp.coeFn_sub _ _).trans (.sub ?_ ((Lp.coeFn_smul _ _).trans (ae.const_smul _)))
  exact (Lp.coeFn_finsetSum _ _).trans ((eventuallyEq_sum fun y _ =>
    (coe_regular _ _).trans ((measurePreserving_smul (pr (h y))⁻¹ m).quasiMeasurePreserving.ae_eq_comp ae)).trans (.of_eq (Finset.sum_fn ..)))

theorem exists_vectors {Ψ : ℕ → A ⧸ Λ → ℂ} {b : ℕ → A ⧸ Λ → ℝ≥0∞} (mΨ : ∀ k, Measurable (Ψ k)) (mb : ∀ k, Measurable (b k))
    (inv : ∀ k (g : A) ρ, pr ρ = 1 → Ψ k ↑(g * ρ.1) = Ψ k g) (le : ∀ k x, ‖Ψ k x‖ₑ ≤ b k x) (bounded : ∃ c ≠ ⊤, ∀ k, ∫⁻ x, b k x ^ 2 ∂cover Λ μ ≤ c)
    (smooth : ∀ ε > 0, ∀ᶠ p : A × ℕ in 𝓝 1 ×ˢ atTop, ∀ x, ‖Ψ p.2 (p.1 • x) - Ψ p.2 x‖ₑ ≤ ε * b p.2 x)
    (conj : ∀ U ∈ 𝓝 1, ∀ᶠ x in 𝓝 1, ∃ ρ, pr ρ = x ∧ ∀ g ∈ V, g * ρ.1 * g⁻¹ ∈ U) (mass : ¬Tendsto (fun k => ∫⁻ x in Y, ‖Ψ k x‖ₑ ^ 2 ∂cover Λ μ) atTop (𝓝 0))
    {I J : Type} [Countable I] (O : I → Finset J) (h : I → J → P) (z : I → ℂ)
    (rel : ∀ i, ∃ e, TendstoZeroL2 (cover Λ μ) e ∧ ∀ k, ∀ g ∈ V, ∀ ρ : P, ‖∑ y ∈ O i, Ψ k ↑(g * ((h i y)⁻¹ * ρ).1) - z i * Ψ k ↑(g * ρ.1)‖ₑ ≤ e k ↑(g * ρ.1)) :
    ∃ φ, IsSmooth (regular H m) φ ∧ (∀ t, ‖φ t‖ = 1) ∧ (∀ x : P, (∀ k, ∀ g ∈ V, ∀ ρ, Ψ k ↑(g * (x⁻¹ * ρ).1) = Ψ k ↑(g * ρ.1)) → ∀ t, regular H m (pr x) (φ t) = φ t) ∧
      ∀ i, Tendsto (fun t => ∑ y ∈ O i, regular H m (pr (h i y)) (φ t) - z i • φ t) atTop (𝓝 0) := by
  obtain ⟨c, fin, bound⟩ := bounded
  choose e fades rel using rel
  choose f ge mf lim using fades
  rw [ENNReal.tendsto_nhds_zero] at mass
  push Not at mass
  obtain ⟨δ, pos, mass⟩ := mass
  obtain ⟨N, lt⟩ := ENNReal.exists_nat_mul_gt pos.ne' (b := c + 1) (by finiteness)
  obtain ⟨s, ts⟩ := exists_seq_tendsto (atTop : Filter (Finset I))
  choose k hk big small using fun t : ℕ => frequently_atTop.1 (mass.and_eventually
    ((ENNReal.Tendsto.const_mul (a := t) (tendsto_finsetSum (s t) fun i _ => lim i) (by simp)).eventually_le_const (u := 1) (by simp))) t
  choose g hg φ unit key using fun t : ℕ => exists_vector m (μ := μ) split closed normal hV mY reps (mΨ (k t)) (inv _)
    (F := fun x => b (k t) x ^ 2 + t * ∑ i ∈ s t, f i (k t) x ^ 2) (by fun_prop) (fun x => le_add_right (by grw [le])) (N := N) <| by
      grw [lintegral_add_left (by fun_prop), lintegral_const_mul' _ _ (by simp), lintegral_finsetSum _ (by fun_prop), small t, bound]
      exact lt.trans_le (mul_le_mul_right (big t).le _)
  have large {ε : ℝ} (pos : 0 < ε) : ∃ M : ℕ, ∀ ψ : Lp ℂ 2 m, M * ‖ψ‖ₑ ^ 2 ≤ N → ‖ψ‖ < ε :=
    (ENNReal.exists_nat_mul_gt (a := .ofReal ε ^ 2) (b := N) (by simpa) (by simp)).imp fun M lt ψ le => lt_of_not_ge fun l => lt.not_ge (by grw [l, ofReal_norm, le])
  refine ⟨φ, fun ε pos => ?_, unit, fun x e t => ?_, fun i => NormedAddGroup.tendsto_nhds_zero.2 fun ε pos => ?_⟩
  · obtain ⟨M, large⟩ := large pos
    obtain ⟨U, hU, Q, ev, near⟩ := eventually_prod_iff.1 (smooth (M : ℝ≥0∞)⁻¹ (by simp))
    obtain ⟨T, late⟩ := eventually_atTop.1 ev
    filter_upwards [conj _ (inv_mem_nhds_one _ hU), (Set.finite_Iio T).eventually_all.2 fun t _ => isSmooth_const (regular H m) (φ t) ε pos] with x ⟨ρ, e, mem⟩ early t
    refine (lt_or_ge t T).elim (early t · 0) fun l => (large _ ?_).le
    have := key t {()} (fun _ => ρ) 1 (M ^ 2) fun τ => le_add_right <| by
      rw [← mul_pow]
      refine pow_le_pow_left' (ENNReal.mul_le_of_le_div' ?_) 2
      simpa [mul_assoc, ENNReal.div_eq_inv_mul] using near (mem _ (hg t)) (late _ (l.trans (hk t))) ↑(g t * τ.1)
    rw [Finset.sum_singleton, one_smul, e] at this
    exact le_trans (mul_le_mul_left (mod_cast Nat.le_self_pow two_ne_zero M) _) this
  · exact by_contra fun ne => by simpa [sub_ne_zero.2 ne] using key t {()} (fun _ => x) 1 ⊤ fun ρ => by rw [Finset.sum_singleton, e _ _ (hg t)]; simp
  obtain ⟨M, large⟩ := large pos
  filter_upwards [ts.eventually_ge_atTop {i}, eventually_ge_atTop M] with t mem l
  refine large _ (key t _ _ _ _ fun ρ => le_add_left ?_)
  grw [l, rel i _ _ (hg t), ge i _ _, ← Finset.single_le_sum_of_canonicallyOrdered (Finset.singleton_subset_iff.1 mem)]

end ArthurParameters.Change.Cusp
