import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.WhittakerType
import Gln.Functoriality.SmallRank.PadicGroups.BernsteinZelevinsky.WhittakerHeredity
set_option synthInstance.maxHeartbeats 80000
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.WhittakerTypeLFactors
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL SymplecticTransfer.E2
open MirabolicRankinSelberg hiding WhittakerFunctionalData convergent_f0 convergent_fE row_bd x_supp lowerUnipotentIntegral_eq_whittakerFunction lowerUnipotentIntegral_smul_add_smul lowerUnipotentIntegral_unipotent_equivariant lowerUnipotentIntegral_transvection₂ sgn_ne res_all res_top equalRank_integral_satisfies_relations core_eq le_eq whittakerFunctionOfVector_transvection lowerRank_integral_satisfies_relations core_lt le_lt exists_LE ext
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {ψ : AddChar (Fv F v) Circle}
  {V : Type} [AddCommGroup V] [Module ℂ V] {B : Set ℝ}
theorem laurent_eq_zero_of_infinite_zeros {e} (h : La v e) {T : Set ℝ} (hT : T.Infinite) (z : ∀ t ∈ T, e t = 0) : e = 0 := by
  obtain ⟨p, N, h⟩ := h
  have inj : Function.Injective fun t : ℝ => Xs v t := fun a b e => by
    have := congrArg norm e
    simpa [Xs, Complex.norm_cpow_eq_rpow_re_of_pos (residueCard_pos₃ v), Real.rpow_right_inj (residueCard_pos₃ v) (one_lt_residueCard₇ v).ne'] using this
  obtain rfl : p = 0 := eq_zero_of_infinite_isRoot _ ((hT.image inj.injOn).mono (by
    rintro _ ⟨t, a, rfl⟩; exact (h t).symm.trans (by simp [z t a])))
  exact funext fun s => (mul_eq_zero.1 ((h s).trans eval_zero)).resolve_right (pow_ne_zero _ (residueCardNegPow_ne_zero s))
def LaurentFunctionSubmodule (v : Pl F) : Submodule ℂ (ℂ → ℂ) where
  carrier := {e | La v e}
  zero_mem' := isLaurentPolynomialIn_const 0
  add_mem' := IsLaurentPolynomialIn₂.add
  smul_mem' c _ a := (isLaurentPolynomialIn_const c).mul a
def IsZeroOrRealOutside (B : Set ℝ) (u : ℂ) : Prop := u = 0 ∨ ∃ t : ℝ, t ∉ B ∧ u = t
def RationalRegularAtZero (v : Pl F) (B : Set ℝ) : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {φ | ∃ p r, La v p ∧ La v r ∧ r 0 ≠ 0 ∧ ∀ u, IsZeroOrRealOutside B u → r u * φ u = p u}
  add_mem' := fun ⟨p, r, a, b, c, d⟩ ⟨p', r', a', b', c', d'⟩ => ⟨_, _, (a.mul b').add (a'.mul b), b.mul b', mul_ne_zero c c',
    fun u h => by simp only [Pi.mul_apply, Pi.add_apply, ← d u h, ← d' u h]; ring⟩
  mul_mem' := fun ⟨p, r, a, b, c, d⟩ ⟨p', r', a', b', c', d'⟩ => ⟨_, _, a.mul a', b.mul b', mul_ne_zero c c',
    fun u h => by simp only [Pi.mul_apply, ← d u h, ← d' u h]; ring⟩
  algebraMap_mem' c := ⟨_, _, isLaurentPolynomialIn_const c, isLaurentPolynomialIn_const 1, one_ne_zero, fun u _ => one_mul _⟩
theorem mem_rationalRegularAtZero_of_laurent {e} (h : La v e) : e ∈ RationalRegularAtZero v B := ⟨_, _, h, isLaurentPolynomialIn_const 1, one_ne_zero, fun u _ => one_mul _⟩
theorem rationalRegularAtZero_mono {B'} (h : B ⊆ B') : RationalRegularAtZero v B ≤ RationalRegularAtZero v B' := fun _ ⟨p, r, a, b, c, d⟩ =>
  ⟨p, r, a, b, c, fun u g => d u (g.imp_right fun ⟨t, x, y⟩ => ⟨t, fun z => x (h z), y⟩)⟩
theorem rationalRegularAtZero_apply_zero_eq_zero {φ} (h : φ ∈ RationalRegularAtZero v B) {T : Set ℝ} (hT : T.Infinite) (z : ∀ t ∈ T, t ∉ B ∧ φ t = 0) : φ 0 = 0 := by
  obtain ⟨p, r, a, b, c, d⟩ := h
  obtain rfl := laurent_eq_zero_of_infinite_zeros a hT fun t h => by rw [← d _ (.inr ⟨t, (z t h).1, rfl⟩), (z t h).2, mul_zero]
  exact (mul_eq_zero.1 (d 0 (.inl rfl))).resolve_left c
theorem pigeon {ι : Type} [Countable ι] (hB : B.Countable) (p : ι → ℝ → Prop) (h : ∀ t ∉ B, ∃ k, p k t) :
    ∃ k, {t | t ∉ B ∧ p k t}.Infinite := by
  by_contra! c
  refine Set.not_countable_univ ((hB.union (Set.countable_iUnion fun k => (c k).countable)).mono fun t _ => ?_)
  by_cases e : t ∈ B
  · exact .inl e
  · exact .inr (Set.mem_iUnion.2 ((h t e).imp fun k a => ⟨e, a⟩))
theorem int_mem {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X]
    (M : Submodule ℂ (ℂ → ℂ)) {f : X → ℂ → ℂ} (lc : IsLocallyConstant f) (h : ∀ x, f x ∈ M) (ν : Measure X)
    [IsFiniteMeasureOnCompacts ν] : (fun u => ∫ x, f x u ∂ν) ∈ M := by
  obtain ⟨z, hz⟩ := ex_int' (φ := fun x => (⟨f x, h x⟩ : M)) (IsLocallyConstant.desc _ Subtype.val lc Subtype.val_injective)
    (.of_compactSpace _) ν
  exact (funext fun u => hz (LinearMap.proj u ∘ₗ M.subtype) : z.1 = _) ▸ z.2
structure IsFixedSpaceFamily (π : ℂ → Representation ℂ (GG n v) V) : Prop where
  K : ∀ u, ∀ k ∈ IntegralGLSubgroup v (Fin n), π u k = π 0 k
  s : Smooth (π 0)
  L : ∀ g y, ∃ (S : Finset ℤ) (c : ℤ → V), ∀ u, π u g y = ∑ j ∈ S, Xs v u ^ j • c j
variable {π : ℂ → Representation ℂ (GG n v) V}
theorem IsFixedSpaceFamily.ev (H : IsFixedSpaceFamily π) (y) : ∀ᶠ k in 𝓝 1, ∀ u, π u k y = y := by
  filter_upwards [integralGLSubgroup_open.mem_nhds (one_mem _), Jac.smooth_iff.1 H.s y] with k a b u
  rw [H.K u k a, b]
theorem IsFixedSpaceFamily.sm (H : IsFixedSpaceFamily π) (u) : Smooth (π u) := Jac.smooth_iff.2 fun y => (H.ev y).mono fun _ h => h u
theorem IsFixedSpaceFamily.lc (H : IsFixedSpaceFamily π) (y) : IsLocallyConstant fun g u => π u g y := (IsLocallyConstant.iff_eventually_eq _).2 fun g => by
  have : Tendsto (fun x => g⁻¹ * x) (𝓝 g) (𝓝 1) := (continuous_const_mul _).tendsto' _ _ (by simp)
  exact (this.eventually (H.ev y)).mono fun x h => funext fun u => by rw [← mul_inv_cancel_left g x, pi_mul, h]
theorem laurent_residueCardNegPow_zpow (f : ℤ) : La v fun s => Xs v s ^ f := by
  obtain ⟨N, rfl | rfl⟩ := f.eq_nat_or_neg
  · simpa using isLaurentPolynomialIn_eval (x := Xs v) (X ^ N)
  · convert La.pow (isLaurentInNegPow_residueCard_cpow (v := v)) N using 2 with s
    simp [Xs, Complex.cpow_neg]
theorem exists_J (hc : Continuous ψ) : ∃ J : ℕ → Subgroup (GG n v), (∀ k, J k ≤ WhittakerFunctionals.UpperUnipotentGroup n v ∧ IsCompact (J k : Set (GG n v))) ∧
    ∀ s : Finset (GG n v), (s : Set (GG n v)) ⊆ WhittakerFunctionals.UpperUnipotentGroup n v → ∃ k, (s : Set (GG n v)) ⊆ J k := by
  choose J a b using fun k => BernsteinZelevinskyTheory.bigN (n := n) (v := v) (compactCovering _ k ∩ WhittakerFunctionals.UpperUnipotentGroup n v)
    ((isCompact_compactCovering _ k).inter_right isClosed_unitriangularGroup) Set.inter_subset_right
  refine ⟨J, fun k => ⟨(a k).1, (a k).2.1⟩, fun s hs => ?_⟩
  choose k hk using fun g : GG n v => exists_mem_compactCovering g
  exact ⟨s.sup k, fun g h => b _ ⟨compactCovering_subset _ (Finset.le_sup h) (hk g), hs h⟩⟩
theorem lam_fam (hc : Continuous ψ) (H : IsFixedSpaceFamily π) (U : ∀ u l l', IsWhittakerFunctionalGL (π u) ψ l → IsWhittakerFunctionalGL (π u) ψ l' → l ≠ 0 → ∃ c : ℂ, l' = c • l)
    {Λ0} (w : IsWhittakerFunctionalGL (π 0) ψ Λ0) (n0 : Λ0 ≠ 0) : ∃ (Λ : ℂ → V →ₗ[ℂ] ℂ) (B : Set ℝ), B.Countable ∧ (∀ u, IsWhittakerFunctionalGL (π u) ψ (Λ u)) ∧
      Λ 0 = Λ0 ∧ ∀ g y, (fun u => Λ u (π u g y)) ∈ RationalRegularAtZero v B := by
  classical
  obtain ⟨y0, h0⟩ : ∃ y, Λ0 y = 1 := let ⟨y, hy⟩ := DFunLike.ne_iff.1 n0
    ⟨(Λ0 y)⁻¹ • y, by rw [map_smul]; exact inv_mul_cancel₀ hy⟩
  obtain ⟨J, hJ, eJ⟩ := exists_J (n := n) hc
  let κ : GG n v → ℂ := fun g => ψ⁻¹ (supA g.val)
  have hκ : GelfandKazhdan.Chr (WhittakerFunctionals.UpperUnipotentGroup n v) κ := GelfandKazhdan.chr_GL (cont_inv hc)
  have A : ∀ u k, GelfandKazhdan.AD (π u) (J k) κ := fun u k => ⟨H.sm u, (hJ k).2, hκ.mono (hJ k).1⟩
  have wa : ∀ u k l, IsWhittakerFunctionalGL (π u) ψ l → ∀ y, l (GelfandKazhdan.av (A u k) y) = l y := fun u k l hl y => GelfandKazhdan.map_average_eq_of_forall (A u k) l fun j hj => by
    rw [map_smul, hl j ((hJ k).1 hj), smul_eq_mul, ← mul_assoc, inv_mul_val, one_mul]
  have kill : ∀ u y, (∀ l, IsWhittakerFunctionalGL (π u) ψ l → l y = 0) → ∃ k, GelfandKazhdan.av (A u k) y = 0 := fun u y h => by
    let S : Set V := {w | ∃ a ∈ WhittakerFunctionals.UpperUnipotentGroup n v, ∃ η, w = κ a • π u a η - η}
    have : y ∈ Submodule.span ℂ S := by_contra fun c => by
      obtain ⟨l, a, b⟩ := Submodule.exists_dual_map_eq_bot_of_notMem c inferInstance
      refine a (h l fun a ha η => ?_)
      have : l (κ a • π u a η - η) ∈ (⊥ : Submodule ℂ ℂ) := b ▸ Submodule.mem_map_of_mem (Submodule.subset_span ⟨a, ha, η, rfl⟩)
      rw [Submodule.mem_bot, map_sub, map_smul, sub_eq_zero, smul_eq_mul] at this
      rw [← this, ← mul_assoc, mul_comm (ψ _ : ℂ), inv_mul_val, one_mul]
    obtain ⟨s, hs1, hs2⟩ := Submodule.mem_span_finite_of_mem_span this
    choose! a ha η hη using hs1
    obtain ⟨k, c⟩ := eJ (s.image a) (by rintro _ h; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h; exact ha hw)
    exact ⟨k, (Submodule.span_le (p := LinearMap.ker (GelfandKazhdan.av (A u k)))).2 (fun w hw => by
      rw [SetLike.mem_coe, LinearMap.mem_ker, hη hw, map_sub, GelfandKazhdan.average_smul_action _ (c (Finset.mem_image_of_mem a hw)), sub_self]) hs2⟩
  have la : ∀ k y (l : V →ₗ[ℂ] ℂ), La v fun u => l (GelfandKazhdan.av (A u k) y) := fun k y l => by
    have : CompactSpace (J k) := isCompact_iff_compactSpace.1 (hJ k).2
    simp only [GelfandKazhdan.linear_av_eq_integral]
    refine int_mem (LaurentFunctionSubmodule v) (f := fun j : J k => fun u => κ j * l (π u j y))
      (((hκ.lc.prodMk (H.lc y)).comp_continuous continuous_subtype_val).comp fun p u => p.1 * l (p.2 u)) (fun j => ?_) _
    obtain ⟨S, c, e⟩ := H.L j y
    simp only [e, map_sum, map_smul, smul_eq_mul]
    exact (LaurentFunctionSubmodule v).smul_mem _ (by
      convert (LaurentFunctionSubmodule v).sum_mem (t := S) fun i _ => IsLaurentPolynomialIn₂.mul (laurent_residueCardNegPow_zpow i) (isLaurentPolynomialIn_const (l (c i))) using 1; ext; simp)
  let Λ : ℂ → V →ₗ[ℂ] ℂ := fun u => if h : ∃ l, IsWhittakerFunctionalGL (π u) ψ l ∧ l y0 = 1 then h.choose else 0
  let B : Set ℝ := {t | ¬ ∃ l, IsWhittakerFunctionalGL (π t) ψ l ∧ l y0 = 1}
  have hΛ : ∀ u, IsZeroOrRealOutside B u → IsWhittakerFunctionalGL (π u) ψ (Λ u) ∧ Λ u y0 = 1 := fun u g => by
    have : ∃ l, IsWhittakerFunctionalGL (π u) ψ l ∧ l y0 = 1 := by
      rcases g with rfl | ⟨t, a, rfl⟩
      · exact ⟨Λ0, w, h0⟩
      · exact not_not.1 a
    simp only [Λ, dif_pos this]; exact this.choose_spec
  have r0 : ∀ k, Λ0 (GelfandKazhdan.av (A 0 k) y0) ≠ 0 := fun k => by rw [wa 0 k _ w, h0]; exact one_ne_zero
  have cB : B.Countable := (Set.countable_iUnion fun k => Set.Finite.countable (s := {t : ℝ | Λ0 (GelfandKazhdan.av (A t k) y0) = 0})
    (by_contra fun c => r0 k (congrFun (laurent_eq_zero_of_infinite_zeros (la k y0 Λ0) c fun _ => id) 0))).mono fun t h => by
      obtain ⟨k, e⟩ := kill t y0 fun l hl => by_contra fun z =>
        h ⟨(l y0)⁻¹ • l, fun a ha η => by simp [hl a ha, mul_left_comm], by simp [z]⟩
      exact Set.mem_iUnion.2 ⟨k, by simp [e]⟩
  have key : ∀ y, (fun u => Λ u y) ∈ RationalRegularAtZero v B := fun y => by
    obtain ⟨k, T⟩ := pigeon cB (fun k t => GelfandKazhdan.av (A t k) (y - Λ t y • y0) = 0) fun t ht => kill _ _ fun l hl => by
      obtain ⟨a, b⟩ := hΛ t (.inr ⟨t, ht, rfl⟩)
      obtain ⟨c, rfl⟩ := U _ _ _ a hl (by intro z; simp [z] at b)
      simp [b]
    refine ⟨_, _, la k y Λ0, la k y0 Λ0, r0 k, fun u g => ?_⟩
    have := congrFun (laurent_eq_zero_of_infinite_zeros (La.sub ((la k y0 Λ0).mul (la k y (Λ u))) ((la k y Λ0).mul (la k y0 (Λ u)))) T fun t h => by
      have := h.2
      rw [map_sub, map_smul, sub_eq_zero] at this
      simp [this]; ring) u
    simpa [wa u k _ (hΛ u g).1, (hΛ u g).2, sub_eq_zero] using this
  refine ⟨Λ, B, cB, fun u => ?_, ?_, fun g y => ?_⟩
  · simp only [Λ]; split_ifs with h
    · exact h.choose_spec.1
    · exact fun _ _ _ => by simp
  · obtain ⟨c, e⟩ := U 0 _ _ w (hΛ 0 (.inl rfl)).1 n0
    have := (hΛ 0 (.inl rfl)).2
    rw [e] at this ⊢; simp only [LinearMap.smul_apply, h0, smul_eq_mul, mul_one] at this; rw [this, one_smul]
  · obtain ⟨S, c, e⟩ := H.L g y
    simp only [e, map_sum, map_smul, smul_eq_mul]
    convert (RationalRegularAtZero v B).sum_mem (t := S) fun i _ => mul_mem (mem_rationalRegularAtZero_of_laurent (laurent_residueCardNegPow_zpow i)) (key (c i)) using 1; ext; simp
end LocalHarmonicAnalysis.WhittakerTypeLFactors
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.WhittakerTypeLFactors
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL SymplecticTransfer.E2
open MirabolicRankinSelberg hiding WhittakerFunctionalData convergent_f0 convergent_fE row_bd x_supp lowerUnipotentIntegral_eq_whittakerFunction lowerUnipotentIntegral_smul_add_smul lowerUnipotentIntegral_unipotent_equivariant lowerUnipotentIntegral_transvection₂ sgn_ne res_all res_top equalRank_integral_satisfies_relations core_eq le_eq whittakerFunctionOfVector_transvection lowerRank_integral_satisfies_relations core_lt le_lt exists_LE ext
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {k : ℕ} {B : Set ℝ} {f : GG k v → ℂ} {D : ℂ[X]}
theorem laurent_finset_sum₂ {I : Type} (s : Finset I) {e : I → ℂ → ℂ} (h : ∀ i, La v (e i)) : La v fun u => ∑ i ∈ s, e i u :=
  (funext fun u => Finset.sum_apply u s e : ∑ i ∈ s, e i = _) ▸ (LaurentFunctionSubmodule v).sum_mem fun i _ => h i
theorem ser_zero {b : ℤ → ℂ} {L : ℤ} (h : ∀ N < L, b N = 0) (s : ∀ᶠ s in lR, HasSum (fun N => b N * Xs v s ^ N) 0) : b = 0 := by
  by_contra c
  obtain ⟨N0, a, m⟩ := Int.exists_least_of_bdd (P := fun N => b N ≠ 0) ⟨L, fun N e => not_lt.1 fun l => e (h N l)⟩
    (Function.ne_iff.1 c)
  have s' : ∀ᶠ s in lR, HasSum (fun N => b N * Xs v s ^ (N - N0)) 0 := s.mono fun s e => by
    simpa [zpow_sub₀ (residueCardNegPow_ne_zero s), mul_div_assoc] using e.div_const (Xs v s ^ N0)
  obtain ⟨s0, h0⟩ := s'.exists
  have x := (tendsto_Xs_nhdsNE_zero (v := v)).mono_right nhdsWithin_le_nhds
  have := tendsto_tsum_of_dominated_convergence (𝓕 := lR) (f := fun s N => b N * Xs v s ^ (N - N0)) (g := Pi.single N0 (b N0))
    h0.summable.norm (fun N => ?_) ?_
  · rw [tsum_pi_single] at this
    exact a (tendsto_nhds_unique this (tendsto_const_nhds.congr' (s'.mono fun s e => e.tsum_eq.symm)))
  · rcases lt_trichotomy N N0 with l | rfl | l
    · simp [l.ne, not_not.1 fun e => (m N e).not_gt l]
    · simp
    · obtain ⟨j, e⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 l.le)
      have j0 : j ≠ 0 := by omega
      simpa [l.ne', e, j0] using (x.pow j).const_mul (b N)
  · filter_upwards [x.norm.eventually (ge_mem_nhds (by simpa using residueCardNegPow_ne_zero (v := v) s0 : ‖(0 : ℂ)‖ < ‖Xs v s0‖))] with s e N
    by_cases z : b N = 0
    · simp [z]
    · simp only [norm_mul, norm_zpow]
      exact mul_le_mul_of_nonneg_left (zpow_le_zpow_left₀ (sub_nonneg.2 (m N z)) (norm_nonneg _) e) (norm_nonneg _)
def aμ (f : GG k v → ℂ) (μ : Fin k → ℤ) : ℂ :=
  ((δnh v μ ^ 2)⁻¹ : ℝ) * ∫ κ : IntegralGLSubgroup v (Fin k), f (tμ k v μ * κ.1) ∂normalizedHaar _ Set.univ
def cN (f : GG k v → ℂ) (N : ℤ) : ℂ := ∑' μ : (fun μ : Fin k → ℤ => ∑ i, μ i) ⁻¹' {N}, aμ f μ
theorem eventually_hasSum_zetaIntegral (h : Cv f) : ∀ᶠ s in lR, HasSum (fun N => cN f N * Xs v s ^ N) (QuotientZetaIntegral 0 f s) := by
  filter_upwards [h.int 0, h.rt 0] with s i e
  have c : Continuous fun g => f g * nd (s - 0) g := h.1.mul (continuous_normDetPow (s - 0))
  have := (hasSum_integral_measure i).tsum_fiberwise fun μ => ∑ i, μ i
  rw [e]; refine (congrArg (HasSum · _) (funext fun N => ?_)).mp this
  symm
  rw [cN, ← tsum_mul_right]
  refine tsum_congr fun μ => ?_
  rw [integral_smul_nnreal_measure, integral_map (MirabolicRankinSelberg.mt _).aemeasurable c.aestronglyMeasurable, aμ, mul_assoc, ← integral_mul_const,
    NNReal.smul_def, Real.coe_toNNReal _ (by positivity), Complex.real_smul]
  congr 2; funext κ
  rw [normDetPow_mul, normDetPow_of_mem_integralGL _ κ.2, mul_one, nd, norm_det_tμ, sub_zero, show ∑ i, μ.1 i = N from μ.2, Xs, ← Complex.cpow_mul_int,
    ← Real.rpow_intCast, ← Complex.cpow_mul_ofReal_nonneg (residueCard_pos₃ v).le]
  congr 2; push_cast; ring
def Sp (L : ℕ) (f : GG k v → ℂ) : Prop := ∀ μ, ∀ κ ∈ IntegralGLSubgroup v (Fin k), f (tμ k v μ * κ) ≠ 0 → ∀ i, -(L : ℤ) ≤ μ i
theorem Sp.a {L} (h : Sp L f) {μ} (e : aμ f μ ≠ 0) (i) : -(L : ℤ) ≤ μ i := by_contra fun c => e (mul_eq_zero_of_right _
  (integral_eq_zero_of_ae (.of_forall fun κ => by_contra fun z => c (h μ κ κ.2 z i))))
theorem Sp.c {L} (h : Sp L f) (N : ℤ) (l : N < -(k * L : ℕ)) : cN f N = 0 := by
  rw [cN, tsum_congr (g := fun _ => 0) fun μ => by_contra fun e => ?_, tsum_zero]
  have := Finset.sum_le_sum (s := Finset.univ) fun i _ => h.a e i
  rw [show ∑ i, μ.1 i = N from μ.2] at this
  simp at this l; linarith
def dN (M : ℕ) (D : ℂ[X]) (f : GG k v → ℂ) (N : ℤ) : ℂ := ∑ i ∈ Finset.range M, D.coeff i * cN f (N - i)
theorem d_ser (h : Cv f) {M} (hM : D.natDegree < M) :
    ∀ᶠ s in lR, HasSum (fun N => dN M D f N * Xs v s ^ N) (QuotientZetaIntegral 0 f s * D.eval (Xs v s)) := (eventually_hasSum_zetaIntegral h).mono fun s e => by
  rw [eval_eq_sum_range' hM, Finset.mul_sum]
  simp only [dN, Finset.sum_mul]
  refine hasSum_sum fun i _ => ?_
  have := ((Equiv.subRight (i : ℤ)).hasSum_iff.2 e).mul_right (D.coeff i * Xs v s ^ i)
  refine (congrArg (HasSum · _) (funext fun N => ?_)).mp this
  have := residueCardNegPow_ne_zero (v := v) s
  simp only [Function.comp, Equiv.subRight_apply, zpow_sub₀ this, zpow_natCast]; field_simp
theorem d_low {L M} (h : Sp L f) (N : ℤ) (l : N < -(k * L : ℕ)) : dN M D f N = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [h.c _ (by omega), mul_zero]
theorem quot_iff_d (h : Cv f) {L M} (p : Sp L f) (hM : D.natDegree < M) :
    (∃ e, Quot v D (QuotientZetaIntegral 0 f) e) ↔ ∃ N0 : ℕ, ∀ N : ℤ, N0 < N → dN M D f N = 0 := by
  constructor
  · rintro ⟨e, q⟩
    obtain ⟨⟨P, m, a⟩, b⟩ := quot_iff.1 q
    let c : ℤ → ℂ := fun N => ∑ i ∈ Finset.range (P.natDegree + 1), if N = i - m then P.coeff i else 0
    have := ser_zero (v := v) (b := dN M D f - c) (L := -(k * L : ℕ) - m) (fun N l => by
      rw [Pi.sub_apply, d_low p N (by omega), zero_sub, neg_eq_zero]; exact Finset.sum_eq_zero fun i _ => if_neg (by omega)) (by
      filter_upwards [d_ser h hM, b] with s x y
      have : HasSum (fun N => c N * Xs v s ^ N) (e s) := by
        rw [(eq_div_iff (pow_ne_zero _ (residueCardNegPow_ne_zero s))).2 (a s), eval_eq_sum_range, Finset.sum_div]
        simp only [c, Finset.sum_mul]
        refine hasSum_sum fun i _ => ?_
        convert hasSum_ite_eq ((i : ℤ) - m) _ using 2 with N
        split_ifs with e
        · rw [e, zpow_sub₀ (residueCardNegPow_ne_zero s), mul_div_assoc, zpow_natCast, zpow_natCast]
        · exact zero_mul _
      simpa [sub_mul, y] using x.sub this)
    refine ⟨P.natDegree, fun N l => (sub_eq_zero.1 (congrFun this N)).trans (Finset.sum_eq_zero fun i hi => if_neg ?_)⟩
    have := Finset.mem_range.1 hi; omega
  · rintro ⟨N0, a⟩
    refine ⟨fun s => ∑ N ∈ Finset.Icc (-(k * L : ℕ) : ℤ) N0, dN M D f N * Xs v s ^ N, quot_iff.2 ⟨?_, (d_ser h hM).mono fun s e =>
      (hasSum_sum_of_ne_finset_zero fun N l => ?_).unique e⟩⟩
    · exact laurent_finset_sum₂ _ fun N => IsLaurentPolynomialIn₂.mul (isLaurentPolynomialIn_const (dN M D f N)) (laurent_residueCardNegPow_zpow N)
    · rw [Finset.mem_Icc, not_and_or, not_le, not_le] at l
      rw [l.elim (d_low p N) (a N), zero_mul]
theorem spec {f : ℂ → GG k v → ℂ} {D : ℂ → ℂ[X]} {L M} (hB : B.Countable) (cv : ∀ u, Cv (f u)) (sp : ∀ u, Sp L (f u))
    (lc : IsLocallyConstant fun g u => f u g) (rg : ∀ g, (fun u => f u g) ∈ RationalRegularAtZero v B) (hM : ∀ u, (D u).natDegree < M)
    (hD : ∀ i, La v fun u => (D u).coeff i) (h : ∀ t : ℝ, t ∉ B → ∃ e, Quot v (D t) (QuotientZetaIntegral 0 (f t)) e) :
    ∃ e, Quot v (D 0) (QuotientZetaIntegral 0 (f 0)) e := by
  have a : ∀ μ, (fun u => aμ (f u) μ) ∈ RationalRegularAtZero v B := fun μ => (RationalRegularAtZero v B).smul_mem (int_mem (RationalRegularAtZero v B).toSubmodule
    (f := fun κ : IntegralGLSubgroup v (Fin k) => fun u => f u (tμ k v μ * κ.1)) (lc.comp_continuous (by fun_prop)) (fun _ => rg _) _) _
  have c : ∀ N, (fun u => cN (f u) N) ∈ RationalRegularAtZero v B := fun N => by
    have fin : {μ : (fun μ : Fin k → ℤ => ∑ i, μ i) ⁻¹' {N} | ∀ i, -(L : ℤ) ≤ μ.1 i}.Finite := by
      refine ((Set.Finite.pi' fun _ : Fin k => Set.finite_Icc (-(L : ℤ)) (N + k * L)).preimage Subtype.val_injective.injOn).subset
        fun μ h i => ⟨h i, ?_⟩
      have := Finset.single_le_sum (f := fun i => μ.1 i + L) (fun j _ => by linarith [h j]) (Finset.mem_univ i)
      rw [Finset.sum_add_distrib, show ∑ i, μ.1 i = N from μ.2] at this
      simp at this; omega
    convert (RationalRegularAtZero v B).sum_mem (t := fin.toFinset) fun μ _ => a μ.1 using 1
    funext u
    rw [Finset.sum_apply]
    exact tsum_eq_sum fun μ e => by_contra fun z => e (fin.mem_toFinset.2 ((sp u).a z))
  obtain ⟨N0, T⟩ := pigeon hB (fun (N0 : ℕ) t => ∀ N : ℤ, N0 < N → dN M (D t) (f t) N = 0) fun t e =>
    (quot_iff_d (cv t) (sp t) (hM t)).1 (h t e)
  refine (quot_iff_d (cv 0) (sp 0) (hM 0)).2 ⟨N0, fun N l => rationalRegularAtZero_apply_zero_eq_zero (v := v) (B := B) (φ := fun u => dN M (D u) (f u) N) ?_ T
    fun t e => ⟨e.1, e.2 N l⟩⟩
  convert (RationalRegularAtZero v B).sum_mem (t := Finset.range M) fun i _ => mul_mem (mem_rationalRegularAtZero_of_laurent (hD i)) (c (N - i)) using 1
  ext; simp [dN]
end LocalHarmonicAnalysis.WhittakerTypeLFactors
end
end
