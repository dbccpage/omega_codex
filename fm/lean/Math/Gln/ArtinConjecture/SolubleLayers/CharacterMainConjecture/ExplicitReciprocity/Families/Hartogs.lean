import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Families.Values
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Symbols.TransformationLaw
open Filter Topology IsUltrametricDist
namespace ArtinSoluble.C.Rec
variable {p : ℕ} [Fact p.Prime] {𝒢 ι σ : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] {R : Subring ℂ_[p]}
  [IsRingOfIntegersOfClosed R] {f : Char p 𝒢 → ℂ_[p]}
open IwasawaFamilies

namespace IwasawaFamilies
open Iwasawa Polynomial

theorem exists_series {A : Type} [CommRing A] {γ : 𝒢} (π : 𝒢 →ₜ* Multiplicative ℤ_[p]) (hπ : π γ = .ofAdd 1) (J : Ideal A)
    [IsAdicComplete J A] (hp : (p : A) ∈ J) : ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B) (I : Ideal B)
    (_ : IsAdicComplete I B) (Φ : Iwasawa A 𝒢 ≃ₐ[A] PowerSeries B), (∀ a, algebraMap A B a ∈ I ↔ a ∈ J) ∧
      Φ (of A γ) = 1 + .X ∧ ∀ g, π g = 1 → ∃ b, Φ (of A g) = algebraMap B _ b := by
  have := PComplete.of_mem J hp
  let q : 𝒢 →ₜ* Multiplicative (Unit → ℤ_[p]) :=
    ⟨.mk' (fun g => .ofAdd fun _ => (π g).toAdd) fun _ _ => by rw [map_mul]; rfl, continuous_pi fun _ => π.continuous⟩
  obtain ⟨s, hs⟩ := IsFiniteZpModule.exists_lift fun _ : Unit => γ
  have h1 : q.comp s = .id _ := IsFiniteZpModule.pi_ext fun i => (congrArg q (hs i)).trans (funext fun _ => hπ)
  obtain ⟨N, _, hN⟩ : ∃ N : Subgroup 𝒢, IsFiniteZpModule p N ∧ ∀ g, g ∈ N ↔ q g = 1 := ⟨q.ker, .subgroup q.ker
    ((isClosed_singleton (x := (0 : Unit → ℤ_[p]))).preimage (continuous_toAdd.comp q.continuous)), fun _ => .rfl⟩
  obtain ⟨e, he⟩ := IsFiniteZpModule.exists_split q s (DFunLike.congr_fun h1) N hN
  refine ⟨Iwasawa A N, _, _, _, isAdicComplete _ J hp, (pushEquiv A e).trans ((prodEquiv _ _ _).trans
    ((coords (Iwasawa A N) (.refl (Multiplicative (Unit → ℤ_[p])))).restrictScalars A)),
    fun a => by simp [mem_adicIdeal], ?_, fun g hg => ?_⟩
  · have : e γ = (1, .ofAdd (Pi.single () 1)) := e.symm.injective (by rw [e.symm_apply_apply]; simp [he, hs])
    simp [this]
    exact coords_of_basis (.refl _) ()
  · lift g to N using (hN g).2 (funext fun _ => hg)
    have : e g = (g, 1) := e.symm.injective (by rw [e.symm_apply_apply]; simp [he])
    exact ⟨of A g, by simp [this]⟩

theorem exists_div {γ : 𝒢} (π : 𝒢 →ₜ* Multiplicative ℤ_[p]) (hπ : π γ = .ofAdd 1) {P : R[X]} (hP : P.Monic) :
    ∃ q : Iwasawa R 𝒢 → Iwasawa R 𝒢, (∀ x, q (aeval (of R γ) P * x) = x) ∧
      ∀ g, π g = 1 → ∀ (Q : R[X]) x, q (aeval (of R g) Q * x) = aeval (of R g) Q * q x := by
  obtain ⟨J, _, hp, h1, h2⟩ := exists_ideal (P.comp (X + Polynomial.C 1)).coeffs
  obtain ⟨B, _, _, I, _, Φ, hI, e1, e2⟩ := exists_series π hπ J hp
  have h3 : ∀ n, (Φ (aeval (of R γ) P)).coeff n = algebraMap R B ((P.comp (X + Polynomial.C 1)).coeff n) := fun n => by
    rw [← aeval_algHom_apply, e1, show (1 + .X : PowerSeries B) = aeval .X (X + Polynomial.C 1 : R[X]) by simp [add_comm],
      ← aeval_comp, ← aeval_map_algebraMap B, ← Polynomial.coeff_map, ← coeff_coe, ← eval₂_C_X_eq_coe]
    rfl
  have H : (Φ (aeval (of R γ) P)).IsWeierstrassDivisorAt I := by
    have h4 := PowerSeries.coeff_order (φ := (Φ (aeval (of R γ) P)).map (Ideal.Quotient.mk I)) fun e => by
      replace e := congr(($e).coeff (P.comp (X + Polynomial.C 1)).natDegree)
      rw [PowerSeries.coeff_map, map_zero, Ideal.Quotient.eq_zero_iff_mem, h3, hI, (hP.comp_X_add_C 1).coeff_natDegree] at e
      simpa using h1 _ e
    rw [PowerSeries.coeff_map, Ne, Ideal.Quotient.eq_zero_iff_mem, h3, hI] at h4
    rw [PowerSeries.IsWeierstrassDivisorAt, h3]
    exact (IwasawaFamilies.isUnit_iff.2 (not_lt.1 (mt (h2 _ (coeff_mem_coeffs fun e => h4 (by rw [e]; exact J.zero_mem))) h4))).map _
  refine ⟨fun x => Φ.symm (H.div (Φ x)), fun x => Φ.symm_apply_eq.2 ?_, fun g hg Q x => Φ.injective ?_⟩
  · have k := H.isWeierstrassDivisionAt_div_mod (f := Φ (aeval (of R γ) P * x))
    exact (H.eq_of_mul_add_eq_mul_add (r' := 0) k.1 (by simp) (k.2.symm.trans (by simp))).1
  · obtain ⟨b, hb⟩ := e2 g hg
    have : Φ (aeval (of R g) Q) = algebraMap B _ (aeval b Q) := by rw [← aeval_algHom_apply, hb, aeval_algebraMap_apply]
    simp only [map_mul, AlgEquiv.apply_symm_apply, this, ← Algebra.smul_def, H.div_smul]

theorem val_aeval (χ : Char p 𝒢) (g) (P : R[X]) : χ.val (aeval (of R g) P) = aeval (χ.toC g) P := by
  rw [← χ.val_of (R := R)]
  exact (aeval_algHom_apply (⟨χ.val, χ.val_algebraMap⟩ : Iwasawa R 𝒢 →ₐ[R] ℂ_[p]) _ _).symm

theorem exists_near {γ : ι → 𝒢} (hγ : IsFreeFamily p γ) (i) {P : R[X]} (hP : P.Monic) (χ : Char p 𝒢) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : Char p 𝒢, aeval (η.toC (γ i)) P ≠ 0 ∧ ∀ f ∈ iwasawaFunctionRing₂ 𝒢 R, ‖f η - f χ‖ ≤ ε := by
  obtain ⟨η, hη⟩ : ∃ η : Char p 𝒢, η.toC (γ i) = (p + 1 : ℕ) := by
    obtain ⟨π, hπ, -⟩ := hγ i
    have h0 := tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((PadicInt.norm_lt_one_iff_dvd (p : ℤ_[p])).2 dvd_rfl)
    let φ : 𝒢 →* PadicAlgCl p := ((algebraMap ℚ_[p] _).comp PadicInt.Coe.ringHom).toMonoidHom.comp
      ((PadicInt.addChar_of_value_at_one _ h0).toMonoidHom.comp π.toMonoidHom)
    have hφ : Continuous φ := ((continuous_algebraMap ℚ_[p] (PadicAlgCl p)).comp continuous_subtype_val).comp
      ((PadicInt.continuous_addChar_of_value_at_one h0).comp (continuous_toAdd.comp π.continuous))
    refine ⟨⟨φ.toHomUnits, Units.continuous_iff.2 ⟨hφ, hφ.comp continuous_inv⟩⟩, ?_⟩
    rw [← map_natCast (algebraMap (PadicAlgCl p) ℂ_[p]), ← show φ (γ i) = (p + 1 : ℕ) by simp [φ, hπ, add_comm]]
    rfl
  obtain ⟨U, hU⟩ := exists_open η hε
  obtain ⟨n, hn⟩ := IsFiniteZpModule.exists_pow_mem U
  have inj : Function.Injective fun k : ℕ => (χ * η ^ ((k * p ^ n : ℕ) : ℤ)).toC (γ i) := fun a b e => by
    simp only [toC_mul, toC_zpow] at e
    simp only [zpow_natCast, map_pow, hη, mul_right_inj' ((Group.isUnit _).map χ.toC).ne_zero,
      ← Nat.cast_pow, Nat.cast_inj] at e
    exact mul_right_cancel₀ (NeZero.ne _) (Nat.pow_right_injective (Nat.succ_le_succ (NeZero.pos p)) e)
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := (Set.infinite_range_of_injective inj).exists_notMem_finite
    (finite_setOf_isRoot (hP.map (algebraMap R ℂ_[p])).ne_zero)
  refine ⟨_, fun e => hk ((eval_map_algebraMap _ _).trans e), fun f hf => iwasawaFunctionRing₂.norm_sub_le hf fun g => ?_⟩
  rw [toC_mul, toC_zpow, zpow_natCast, pow_mul, ← mul_sub_one]
  exact norm_mul_le_of (χ.norm_toC g).le (hU _ (hn _)).le

theorem cancel {γ : ι → 𝒢} (hγ : IsFreeFamily p γ) (i) {P : R[X]} (hP : P.Monic) (hf : f ∈ iwasawaFunctionRing₂ 𝒢 R)
    (h : ∀ χ, aeval (χ.toC (γ i)) P * f χ = 0) : f = 0 := funext fun χ => eq_of_forall_dist_le fun ε hε => by
  obtain ⟨η, h1, h2⟩ := exists_near hγ i hP χ hε
  simpa [(mul_eq_zero.1 (h η)).resolve_left h1] using h2 f hf

end IwasawaFamilies

theorem iwasawaFunctionRing₂.hartogs {γ : Fin 2 → 𝒢} (hγ : IsFreeFamily p γ) {P : Fin 2 → Polynomial R} (hP : ∀ i, (P i).Monic)
    {f : Fin 2 → Char p 𝒢 → ℂ_[p]} (hf : ∀ i, f i ∈ iwasawaFunctionRing₂ 𝒢 R)
    (h : ∀ χ, (P 0).aeval (χ.toC (γ 0)) * f 1 χ = (P 1).aeval (χ.toC (γ 1)) * f 0 χ) :
    ∃ g ∈ iwasawaFunctionRing₂ 𝒢 R, ∀ i χ, f i χ = (P i).aeval (χ.toC (γ i)) * g χ := by
  choose θ hθ using hf
  obtain rfl : (fun i (χ : Char p 𝒢) => χ.val (θ i)) = f := funext hθ
  choose π h1 h2 using hγ
  choose q q1 q2 using fun i => exists_div (π i) (h1 i) (hP i)
  have e : (P 0).aeval (Iwasawa.of R (γ 0)) * θ 1 = (P 1).aeval (Iwasawa.of R (γ 1)) * θ 0 :=
    sub_eq_zero.1 (Char.val_injective fun χ => by simpa only [map_sub, map_mul, val_aeval, sub_eq_zero] using h χ)
  have e1 := congrArg (q 0) e
  rw [q1, q2 0 _ (h2 0 1 (by decide))] at e1
  rw [e1, mul_left_comm] at e
  have e0 := congrArg (q 1) e.symm
  rw [q1, q1] at e0
  refine ⟨fun χ => χ.val (q 0 (θ 0)), ⟨_, rfl⟩, ?_⟩
  simp only [← val_aeval, ← map_mul, Fin.forall_fin_two, ← e0, ← e1, implies_true, and_self]

variable {α : Char p 𝒢 → M p ι}

theorem IsFam.tendsto (hα : IsFam R α) {l : Filter σ} {χ : σ → Char p 𝒢} {η : Char p 𝒢}
    (h : ∀ g, Tendsto (fun s => (χ s).toC g) l (𝓝 (η.toC g))) : Tendsto (fun s => α (χ s)) l (𝓝 (α η)) :=
  Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun _ hε =>
    (uniform h hε).mono fun _ k => mem_closedBall_iff_norm.2 (M.norm_le_iff.2 fun a => iwasawaFunctionRing₂.norm_sub_le (hα a) k)

theorem IsFam.hartogs {γ : Fin 2 → 𝒢} (hγ : IsFreeFamily p γ) {P : Fin 2 → Polynomial R} (hP : ∀ i, (P i).Monic)
    {α : Fin 2 → Char p 𝒢 → M p ι} (hα : ∀ i, IsFam R (α i))
    (h : ∀ χ, (P 0).aeval (χ.toC (γ 0)) • α 1 χ = (P 1).aeval (χ.toC (γ 1)) • α 0 χ) :
    ∃ β, IsFam R β ∧ ∀ i χ, α i χ = (P i).aeval (χ.toC (γ i)) • β χ := by
  choose g hg e using fun a => iwasawaFunctionRing₂.hartogs hγ hP (fun i => hα i a) fun χ => DFunLike.congr_fun (h χ) a
  have h1 : ∀ χ, ⇑(M.ofFun (g · χ)) = (g · χ) := fun χ =>
    M.ofFun_apply (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε => by
      obtain ⟨η, h1, h2⟩ := IwasawaFamilies.exists_near hγ 0 (hP 0) χ hε
      have : Tendsto (g · η) cofinite (𝓝 0) := by
        simpa [e, h1] using (M.tendsto (α 0 η)).const_mul ((P 0).aeval (η.toC (γ 0)))⁻¹
      exact (this.eventually_mem (Metric.closedBall_mem_nhds _ hε)).mono fun a ha =>
        (_root_.dist_triangle_max _ _ _).trans (max_le ((dist_eq_norm' _ _).trans_le (h2 _ (hg a))) ha))
  exact ⟨fun χ => M.ofFun (g · χ), fun a => by simpa only [h1] using hg a, fun i χ => by ext a; simp [h1, e]⟩

namespace IwasawaFamilies

noncomputable def coef (a : Pole p ι) : M p ι →L[ℂ_[p]] ℂ_[p] :=
  LinearMap.mkContinuous ⟨⟨fun α => α a, fun _ _ => rfl⟩, fun _ _ => rfl⟩ 1 fun _ => M.norm_le_iff.1 (one_mul _).ge a

theorem hasSum_mem {g : σ → Char p 𝒢 → ℂ_[p]} (hg : ∀ s, g s ∈ iwasawaFunctionRing₂ 𝒢 R) (h : ∀ χ, HasSum (g · χ) (f χ)) : f ∈ iwasawaFunctionRing₂ 𝒢 R :=
  iwasawaFunctionRing₂.isClosed.mem_of_tendsto (Pi.hasSum.2 h) (.of_forall fun _ => sum_mem fun s _ => hg s)

theorem isFam_map {L : M p ι →L[ℂ_[p]] M p σ} (hL : M.IsOver R L) (hα : IsFam R α) : IsFam R fun χ => L (α χ) := fun b =>
  hasSum_mem (fun a => mul_mem (hα a) (iwasawaFunctionRing₂.const_mem (hL a b))) fun χ => by
    have := (coef b ∘L L).hasSum (M.hasSum_single (α χ))
    simp only [map_smul] at this
    exact this

open Finsupp IsLocalRing in
theorem exists_residual_inverse {A : Type} [CommRing A] [IsLocalRing A] (t : ι → ι →₀ A)
    (h : ∀ v, (∀ b, residue A (linearCombination A t v b) = 0) → ∀ a, residue A (v a) = 0) :
    ∃ l : ι → ι →₀ A, ∀ a b, residue A ((single a 1 - linearCombination A l (t a) : ι →₀ A) b) = 0 := by
  let r : (ι →₀ A) → ι →₀ ResidueField A := mapRange (residue A) (map_zero _)
  have sj : Function.Surjective r := mapRange_surjective _ _ residue_surjective
  have hr : ∀ (t : ι → ι →₀ A) v b, residue A (linearCombination A t v b) = linearCombination _ (fun a => r (t a)) (r v) b :=
    fun t v b => by simp [r, linearCombination_apply, sum_mapRange_index, map_finsuppSum]
  obtain ⟨L, hL⟩ := (linearCombination (ResidueField A) fun a => r (t a)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 (sj.forall.2 fun v e => Finsupp.ext (h v fun b => by rw [hr, e]; rfl)))
  choose l hl using fun a => sj (L (single a 1))
  refine ⟨l, fun a b => ?_⟩
  have h1 : L (r (t a)) = r (single a 1) := by simpa [r] using congr($hL (single a 1))
  rw [Finsupp.sub_apply, map_sub, hr, show linearCombination _ (fun a => r (l a)) = L by ext : 2; simp [hl], h1]
  exact sub_self _

theorem exists_left [IsDiscreteValuationRing R] {T : M p ι →L[ℂ_[p]] M p ι} (hT : M.IsOver R T) (h : ∀ α, ‖T α‖ = ‖α‖) :
    ∃ L : M p ι →L[ℂ_[p]] M p ι, M.IsOver R L ∧ (∀ α, ‖L α‖ ≤ ‖α‖) ∧ ∃ ρ < 1, ∀ α, ‖α - L (T α)‖ ≤ ρ * ‖α‖ := by
  classical
  obtain ⟨ρ, h0, h1, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ x : R, IsLocalRing.residue R x = 0 ↔ ‖x.1‖ ≤ ρ := by
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
    exact ⟨‖π.1‖, by simpa using hπ.ne_zero, not_le.1 (mt IwasawaFamilies.isUnit_iff.2 hπ.1), fun x => by
      rw [IsLocalRing.residue_eq_zero_iff, hπ.maximalIdeal_eq, Ideal.mem_span_singleton, IwasawaFamilies.dvd_iff]⟩
  obtain ⟨j, hj⟩ : ∃ j : (Pole p ι →₀ R) → M p ι, ∀ v, j v = ∑ a ∈ v.support, (v a).1 • M.single a := ⟨_, fun _ => rfl⟩
  have ap : ∀ (s : Finset (Pole p ι)) (x : _ → M p ι) b, (∑ a ∈ s, x a) b = ∑ a ∈ s, x a b := fun s x b => map_sum (coef b) x s
  have j1 : ∀ v b, j v b = v b := fun v b => by simp +contextual [hj, ap, M.single_apply]
  have j2 : ∀ v, (∀ b, IsLocalRing.residue R (v b) = 0) ↔ ‖j v‖ ≤ ρ := fun v => by simp only [M.norm_le_iff, hρ, j1]
  have j3 : ∀ (L : M p ι →L[ℂ_[p]] M p ι) t v, j (Finsupp.linearCombination R t v) - L (j v) =
      ∑ a ∈ v.support, (v a).1 • (j (t a) - L (M.single a)) := fun L t v => by
    ext b; simp [hj v, j1, ap, Finsupp.linearCombination_apply, Finsupp.sum, mul_sub]
  have ex : ∀ a, ∃ t, ‖j t - T (M.single a)‖ ≤ ρ := fun a => by
    refine ⟨.ofSupportFinite (fun b => if ‖T (M.single a) b‖ ≤ ρ then 0 else ⟨_, hT a b⟩)
      ((eventually_cofinite.1 ((M.tendsto (T (M.single a))).eventually_mem (Metric.closedBall_mem_nhds _ h0))).subset
        fun b hb k => hb (if_pos (by simpa using k))), M.norm_le_iff.2 fun b => ?_⟩
    by_cases k : ‖T (M.single a) b‖ ≤ ρ <;> simp [j1, Finsupp.ofSupportFinite_coe, k, h0.le]
  choose t ht using ex
  obtain ⟨l, hl⟩ := exists_residual_inverse t fun v hv => by
    rw [j2] at hv ⊢
    rw [← h, ← sub_sub_cancel (j (Finsupp.linearCombination R t v)) (T _), j3, sub_eq_add_neg]
    exact (norm_add_le_max _ _).trans (max_le hv ((norm_neg _).trans_le (norm_sum_le_of_forall_le_of_nonneg h0.le
      fun a _ => (norm_smul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (IwasawaFamilies.norm_coe _)).trans (ht a)))))
  obtain ⟨L, L1, L2⟩ := M.exists_clm (fun a => j (l a)) fun a => M.norm_le_iff.2 fun b => j1 _ _ ▸ IwasawaFamilies.norm_coe (l a b)
  simp only [one_mul] at L2
  have key : ∀ a, ‖M.single a - L (T (M.single a))‖ ≤ ρ := fun a => by
    refine le_trans (congrArg _ ?_).le ((norm_add_le_max _ _).trans (max_le ((j2 _).1 (hl a)) ((L2 _).trans (ht a))))
    rw [map_sub, ← sub_eq_zero.1 ((j3 L l (t a)).trans (by simp [L1]))]
    ext b; by_cases e : b = a <;> simp [j1, M.single_apply, e, sub_eq_add_neg, add_assoc]
  refine ⟨L, fun a b => by rw [L1, j1]; exact Subtype.prop _, L2, ρ, h1, fun α => ?_⟩
  rw [← ((M.hasSum_single α).sub (L.hasSum (T.hasSum (M.hasSum_single α)))).tsum_eq]
  refine norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun a => ?_
  rw [map_smul, map_smul, ← smul_sub, norm_smul, mul_comm]
  gcongr
  exacts [key a, M.norm_le_iff.1 le_rfl a]

theorem neumann {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ_[p] E] [CompleteSpace E] (N : E →L[ℂ_[p]] E) {ρ : ℝ}
    (h0 : 0 ≤ ρ) (h1 : ρ < 1) (h : ∀ x, ‖N x‖ ≤ ρ * ‖x‖) :
    ∃ V : E →L[ℂ_[p]] E, (∀ x, V (x - N x) = x) ∧ ∀ x, HasSum (fun n => (N ^ n) x) (V x) :=
  have k := (N.opNorm_le_bound h0 h).trans_lt h1
  ⟨∑' n, N ^ n, fun x => congr($(geom_series_mul_neg N k) x),
    fun x => (ContinuousLinearMap.apply ℂ_[p] E x).hasSum (summable_geometric_of_norm_lt_one k).hasSum⟩

end IwasawaFamilies

theorem exists_projector [IsDiscreteValuationRing R] {S : M p ι →L[ℂ_[p]] M p ι} (hS : M.IsOver R S)
    (h : ∀ α, ‖S α - α‖ = ‖α‖) (g : 𝒢) : ∃ Q : Char p 𝒢 → M p ι →L[ℂ_[p]] M p ι,
      (∀ α, IsFam R α → IsFam R fun χ => Q χ (α χ)) ∧ ∀ χ α, Q χ (Q χ α) = Q χ α ∧
        (Q χ α = 0 ↔ α ∈ LinearMap.range (χ.toC g • S.toLinearMap - 1)) := by
  obtain ⟨L, L1, L2, ρ, h1, h2⟩ := exists_left (R := R) (T := S - 1)
    (fun a b => sub_mem (hS a b) (show M.single a b ∈ R by rw [M.single_apply]; split_ifs <;> simp))
    fun α => by rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, h]
  obtain ⟨T, hT⟩ : ∃ T : Char p 𝒢 → M p ι →L[ℂ_[p]] M p ι, ∀ χ α, T χ α = χ.toC g • S α - α :=
    ⟨fun χ => χ.toC g • S - 1, fun _ _ => rfl⟩
  have T1 : ∀ {α}, IsFam R α → IsFam R fun χ => T χ (α χ) := fun hα a => by
    simp only [hT]; exact sub_mem (mul_mem (iwasawaFunctionRing₂.toC_mem_iwasawa g) (isFam_map hS hα a)) (hα a)
  choose V V1 V2 using fun χ : Char p 𝒢 => neumann (1 - L ∘L T χ) (le_max_of_le_right (norm_nonneg _))
    (max_lt h1 (χ.norm_sub_one g)) fun α => by
      rw [show (1 - L ∘L T χ) α = (α - L ((S - 1) α)) + -((χ.toC g - 1) • L (S α)) by simp [hT]; module,
        max_mul_of_nonneg _ _ (norm_nonneg _)]
      refine (norm_add_le_max _ _).trans (max_le_max (h2 α) ?_)
      rw [norm_neg, norm_smul]
      gcongr
      exact (L2 _).trans (by simpa [h] using norm_add_le_max (S α - α) α)
  replace V1 : ∀ χ α, V χ (L (T χ α)) = α := fun χ α => by simpa using V1 χ α
  have pw : ∀ n : ℕ, ∀ {α}, IsFam R α → IsFam R fun χ => ((1 - L ∘L T χ) ^ n) (α χ) := fun n => by
    induction n with
    | zero => exact id
    | succ n ih => exact fun {α} hα => ih (α := fun χ => α χ - L (T χ (α χ))) fun a => sub_mem (hα a) (isFam_map L1 (T1 hα) a)
  refine ⟨fun χ => 1 - T χ ∘L V χ ∘L L, fun α hα a => sub_mem (hα a) (T1 (α := fun χ => V χ (L (α χ)))
    (fun b => IwasawaFamilies.hasSum_mem (fun n => pw n (isFam_map L1 hα) b) fun χ => (IwasawaFamilies.coef b).hasSum (V2 χ _)) a),
    fun χ α => ⟨by simp [V1], fun e => ⟨V χ (L α), (hT _ _).symm.trans (sub_eq_zero.1 e).symm⟩, fun ⟨β, e⟩ => ?_⟩⟩
  simp [← (hT χ β).trans e, V1]

end ArtinSoluble.C.Rec
