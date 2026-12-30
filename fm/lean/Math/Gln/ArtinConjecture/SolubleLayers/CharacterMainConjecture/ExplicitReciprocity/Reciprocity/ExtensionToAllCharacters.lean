import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Families.Operators
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Galois.LocalClassFieldTheory
noncomputable section
open Filter Topology Polynomial
namespace ArtinSoluble.C.Rec.Ops
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
  {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢]
  {ι : Type} (A : Ab K 𝒢) {χ η : Char p 𝒢} {k l : Emb p K → ℤ}

theorem toC_mul_character (g : 𝒢) : (χ * η).toC g = χ.toC g * η.toC g := by simp [Char.toC]

theorem on_mul (a : K) : (χ * η).on A.art a = χ.on A.art a * η.on A.art a := by
  by_cases h : a = 0
  · simp [h]
  · simp only [on_unit _ _ h, toC_mul_character]

theorem algChar_add {a : K} (h : a ≠ 0) : algChar (k + l) a = algChar k a * algChar l a := by
  simp only [algChar, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun τ _ => zpow_add₀ ((map_ne_zero τ).2 h) _ _

theorem hasIntegerWeights_mul (h : HasIntegerWeights (χ.on A.art) k) (h' : HasIntegerWeights (η.on A.art) l) : HasIntegerWeights ((χ * η).on A.art) (k + l) := by
  filter_upwards [h, h', eventually_ne_nhds one_ne_zero] with a e e' h0
  rw [on_mul, algChar_add h0, e, e']

theorem dense {f g : Char p 𝒢 → ℂ_[p]} (hf : f ∈ iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K)) (hg : g ∈ iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K))
    (h : ∀ χ ≠ A.eps, HasIntegerWeights (χ.on A.art) 1 → f χ = g χ) (hχ : χ ≠ A.eps) : f χ = g χ := by
  obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 hχ
  have := iwasawaFunctionRing₂.eq_zero (mul_mem (sub_mem hf hg) (sub_mem (iwasawaFunctionRing₂.toC_mem_iwasawa a) (iwasawaFunctionRing₂.const_mem (A.eps_mem a)))) A.eps fun θ hθ => by
    by_cases e : A.eps * θ = A.eps
    · simp [e]
    · simp [h _ e (by simpa using hasIntegerWeights_mul A A.hasIntegerWeights_eps (A.hasIntegerWeights_of_finite hθ))]
  exact sub_eq_zero.1 ((mul_eq_zero.1 (congrFun this χ)).resolve_right fun e =>
    ha (Units.ext ((algebraMap (PadicAlgCl p) ℂ_[p]).injective (sub_eq_zero.1 e))))

theorem glue {S : Type} (d : S → iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K)) (y : Char p 𝒢 → M p ι) (h0 : ∀ χ, A.Reg χ → ∃ s, (d s).1 χ ≠ 0)
    (hd : ∀ (a b : 𝒢) (f : iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K)), (∀ χ, f.1 χ = (χ.toC a - 1) * (χ.toC b - A.eps.toC b)) →
      f ∈ (Ideal.span (Set.range d)).radical)
    (h : ∀ s, ∃ α, IsFam (CompletedUnramifiedIntegers p K) α ∧ ∀ χ, A.Reg χ → α χ = (d s).1 χ ^ 2 • y χ) :
    ∃ α, IsFam (CompletedUnramifiedIntegers p K) α ∧ ∀ χ, A.Reg χ → y χ = α χ := by
  let J : Ideal (iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K)) :=
    { carrier := {f | ∃ α, IsFam (CompletedUnramifiedIntegers p K) α ∧ ∀ χ, A.Reg χ → α χ = f.1 χ • y χ}
      zero_mem' := ⟨0, fun _ => zero_mem _, fun χ _ => (zero_smul ℂ_[p] (y χ)).symm⟩
      add_mem' := fun ⟨α, a, e⟩ ⟨β, b, e'⟩ => ⟨α + β, fun i => add_mem (a i) (b i), fun χ h => by simp [e χ h, e' χ h, add_smul]⟩
      smul_mem' := fun f _ ⟨α, a, e⟩ => ⟨_, smul_mem f.2 a, fun χ h => by simp [e χ h, smul_smul]⟩ }
  have hJ := Ideal.radical_le_radical_iff.2 (Ideal.span_le.2 (Set.range_subset_iff.2 fun s => (⟨2, h s⟩ : d s ∈ J.radical)))
  have (a : 𝒢) : ∃ P : (CompletedUnramifiedIntegers p K)[X], P.Monic ∧ IsFam (CompletedUnramifiedIntegers p K) fun χ => aeval (χ.toC a) P • y χ := by
    have hf := mul_mem (sub_mem (iwasawaFunctionRing₂.toC_mem_iwasawa a) (one_mem _)) (sub_mem (iwasawaFunctionRing₂.toC_mem_iwasawa a) (iwasawaFunctionRing₂.const_mem (A.eps_mem a)))
    obtain ⟨n, α, hα, e⟩ := hJ (hd a a ⟨_, hf⟩ fun _ => rfl)
    refine ⟨_, ((monic_X_sub_C 1).mul (monic_X_sub_C ⟨_, A.eps_mem a⟩)).pow (n + 1), ?_⟩
    convert smul_mem hf hα using 2 with χ
    simp only [map_pow, map_mul, map_sub, aeval_X, aeval_C]
    change ((χ.toC a - 1) * (χ.toC a - A.eps.toC a)) ^ (n + 1) • y χ = ((χ.toC a - 1) * (χ.toC a - A.eps.toC a)) • α χ
    by_cases r : A.Reg χ
    · rw [e χ r, pow_succ', ← smul_smul]; rfl
    · obtain rfl | rfl : χ = 1 ∨ χ = A.eps := by unfold Ab.Reg at r; tauto
      all_goals simp [Char.toC]
  choose P hP H using this
  obtain ⟨γ, hγ⟩ := A.exists_free
  obtain ⟨β, hβ, e⟩ := IsFam.hartogs hγ (fun i => hP (γ i)) (fun i => H (γ i)) fun χ => smul_comm _ _ _
  refine ⟨β, hβ, fun χ r => ?_⟩
  have zero {u} (hu : u ∈ iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K)) (h : ∀ χ, A.Reg χ → aeval (χ.toC (γ 0)) (P (γ 0)) * u χ = 0) : u χ = 0 := by
    refine norm_le_zero_iff.1 (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (χ.norm_sub_one (γ 1))) fun n => ?_)
    obtain ⟨g, hg, e⟩ := iwasawaFunctionRing₂.hartogs hγ (f := ![0, u])
      (P := ![(X - Polynomial.C 1) * (X - Polynomial.C ⟨_, A.eps_mem (γ 0)⟩) * P (γ 0), (X - Polynomial.C 1) ^ n])
      (Fin.forall_fin_two.2 ⟨((monic_X_sub_C _).mul (monic_X_sub_C _)).mul (hP _), (monic_X_sub_C _).pow n⟩)
      (Fin.forall_fin_two.2 ⟨zero_mem _, hu⟩) fun χ => by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_sub, aeval_X, aeval_C, Pi.zero_apply, mul_zero]
        change (χ.toC _ - 1) * (χ.toC _ - A.eps.toC _) * _ * _ = 0
        by_cases r : A.Reg χ
        · rw [mul_assoc, h χ r, mul_zero]
        · obtain rfl | rfl : χ = 1 ∨ χ = A.eps := by unfold Ab.Reg at r; tauto
          all_goals simp [Char.toC]
    rw [show u χ = (χ.toC (γ 1) - 1) ^ n * g χ by simpa using e 1 χ, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) (iwasawaFunctionRing₂.norm_le hg χ)
  obtain ⟨s, hs⟩ := h0 χ r
  obtain ⟨α, hα, e'⟩ := h s
  refine smul_right_injective _ (pow_ne_zero 2 hs) ((e' χ r).symm.trans (DFunLike.ext _ _ fun a =>
    sub_eq_zero.1 (zero (sub_mem (hα a) (mul_mem (pow_mem (d s).2 2) (hβ a))) fun χ r => ?_)))
  have := DFunLike.congr_fun (e 0 χ) a
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, e' χ r, ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul] at this ⊢
  linear_combination (d s).1 χ ^ 2 * this

theorem tendsto_form {ν : Char p 𝒢 → M p ι →L[ℂ_[p]] ℂ_[p]} (hν : ∀ a, (ν · (.single a)) ∈ iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K)) {θ : ℕ → Char p 𝒢}
    (h : ∀ g, Tendsto (fun n => (θ n).toC g) atTop (𝓝 (χ.toC g))) {α : ℕ → M p ι} {β} (hα : Tendsto α atTop (𝓝 β)) :
    Tendsto (fun n => ν (θ n) (α n)) atTop (𝓝 (ν χ β)) := by
  have lip (χ) : LipschitzWith 1 (ν χ) := .mk_one fun α β => by
    obtain ⟨L, e, b⟩ := M.exists_clm (p := p) (fun a => ν χ (.single a)) fun a => iwasawaFunctionRing₂.norm_le (hν a) χ
    simpa [dist_eq_norm, Symb.clm_ext L (ν χ) e] using b (α - β)
  have : Tendsto (fun n => ν (θ n) β) atTop (𝓝 (ν χ β)) :=
    ((LipschitzWith.uniformEquicontinuous _ 1 fun n => lip (θ n)).equicontinuous.isClosed_setOf_tendsto (l := atTop)
      (ν χ).continuous).mem_of_tendsto (M.hasSum_single β) (.of_forall fun s => by
        simp only [Set.mem_setOf, map_sum, map_smul]
        exact tendsto_finset_sum _ fun a _ => (iwasawaFunctionRing₂.tendsto (hν a) h).const_smul _)
  exact this.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => by simpa [dist_comm] using (lip (θ n)).dist_le_mul β (α n))
    (tendsto_iff_dist_tendsto_zero.1 hα))

theorem exists_limit (z : P.Roots p) (hχ : HasIntegerWeights (χ.on A.art) k) : ∃ (θ : ℕ → Char p 𝒢) (l : ℕ → Emb p K → ℤ),
    (∀ g, Tendsto (fun n => (θ n).toC g) atTop (𝓝 (χ.toC g))) ∧ (∀ᶠ n in atTop, HasIntegerWeights ((θ n).on A.art) (l n) ∧ ∀ τ, 1 ≤ l n τ) ∧
    ∀ (m : ℕ) (G : Cover p K (Fin m)) I v, G.IsBase I v → (∀ i, 1 ≤ k (I i)) →
      Tendsto (fun n => G.F z I v ((θ n).on A.art) (l n)) atTop (𝓝 (G.F z I v (χ.on A.art) k)) := by
  let e (τ) : ℕ := (1 - k τ).toNat
  obtain ⟨η, hη⟩ := A.exists_hasIntegerWeights fun τ => e τ
  let Ψ := onUnits (smooth (η.on A.art) fun τ => e τ)
  have pow (n : ℕ) : (∀ g, (χ * η ^ n).toC g = χ.toC g * η.toC g ^ n) ∧ HasIntegerWeights ((χ * η ^ n).on A.art) (fun τ => k τ + (e τ * n : ℕ)) ∧
      ∀ a, onUnits (smooth ((χ * η ^ n).on A.art) fun τ => k τ + (e τ * n : ℕ)) a = onUnits (smooth (χ.on A.art) k) a * Ψ a ^ n := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [show (fun τ => k τ + (e τ * (n + 1) : ℕ)) = (fun τ => k τ + (e τ * n : ℕ)) + fun τ => (e τ : ℤ) by funext τ; simp; ring]
      simp only [pow_succ, ← mul_assoc]
      refine ⟨fun g => by rw [toC_mul_character, ih.1], hasIntegerWeights_mul A ih.2.1 hη, fun a => ?_⟩
      rw [← ih.2.2]
      simp only [Ψ, onUnits, smooth]
      split_ifs with h
      · rw [on_mul, algChar_add (by rintro rfl; simp at h), mul_div_mul_comm, mul_inv]
      · simp
  have fin : ∀ᶠ n : ℕ in atTop, ∀ a : K, ‖a‖ = 1 → Ψ a ^ n.factorial = 1 := by
    have hS := isSchwartz_onUnits hη
    have : ProperSpace K := FiniteDimensional.proper ℚ_[p] K
    have hf := (hS.smooth.comp_continuous (continuous_subtype_val (p := (· ∈ Metric.sphere (0 : K) 1)))).range_finite
    suffices ∀ᶠ n : ℕ in atTop, ∀ x ∈ Set.range (Ψ ∘ ((↑) : Metric.sphere (0 : K) 1 → K)), x ^ n.factorial = 1 from
      this.mono fun n h a ha => h _ ⟨⟨a, mem_sphere_zero_iff_norm.2 ha⟩, rfl⟩
    refine hf.eventually_all.2 (Set.forall_mem_range.2 fun ⟨a, ha⟩ => ?_)
    have h1 := mem_sphere_zero_iff_norm.1 ha
    have a0 : a ≠ 0 := by rintro rfl; simp at h1
    have h0 : Ψ a ≠ 0 := by
      simp only [Ψ, onUnits, if_pos h1]
      exact inv_ne_zero (div_ne_zero ((_root_.map_ne_zero _).2 a0) (Finset.prod_ne_zero_iff.2 fun τ _ => zpow_ne_zero _ ((_root_.map_ne_zero τ).2 a0)))
    obtain ⟨i, j, lt, eq⟩ := hf.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => Ψ a ^ n) fun n => by
      have : ‖a ^ n‖ = 1 := by rw [norm_pow, h1, one_pow]
      refine ⟨⟨_, mem_sphere_zero_iff_norm.2 this⟩, ?_⟩
      simp only [Function.comp, Ψ, onUnits, if_pos h1, if_pos this, smooth, algChar, map_pow, zpow_natCast, inv_pow, div_pow,
        ← Finset.prod_pow, ← pow_mul, mul_comm]
    filter_upwards [eventually_ge_atTop (j - i)] with n hn
    obtain ⟨c, hc⟩ := Nat.dvd_factorial (by omega) hn
    change Ψ a ^ _ = 1
    rw [hc, pow_mul, pow_sub₀ _ h0 lt.le, eq, mul_inv_cancel₀ (pow_ne_zero _ h0), one_pow]
  have pos (n : ℕ) (τ) : 1 ≤ k τ + (e τ * n.factorial : ℕ) := by
    have := Nat.le_mul_of_pos_right (e τ) n.factorial_pos
    have : e τ = (1 - k τ).toNat := rfl
    omega
  refine ⟨fun n => χ * η ^ n.factorial, fun n τ => k τ + (e τ * n.factorial : ℕ), fun g => ?_, .of_forall fun n => ⟨(pow _).2.1, pos n⟩,
    fun m G I v hv hk => ?_⟩
  · simpa only [(pow _).1, mul_one] using (tendsto_pow_factorial (η.norm_toC g)).const_mul (χ.toC g)
  have e0 (i) : e (I i) = 0 := by have := hk i; simp only [e]; omega
  have ne {τ} (h : e τ ≠ 0) : G.q τ v ≠ 0 := hv.ne τ (by rintro ⟨i, rfl⟩; exact h (e0 i))
  obtain ⟨c, hc⟩ : ∃ c, c = ∏ τ, G.q τ v ^ e τ := ⟨_, rfl⟩
  have c0 : c ≠ 0 := hc ▸ Finset.prod_ne_zero_iff.2 fun τ _ h => ne (pow_eq_zero_iff'.1 h).2 (pow_eq_zero_iff'.1 h).1
  have ok := hv.fractionHypotheses_smooth hχ hk
  have hg : ((fun _ => c⁻¹) * ∏ τ, G.q τ ^ e τ) ∈ G.D.hol :=
    mul_mem (Disc.const_mem trivial) (prod_mem fun τ _ => pow_mem (Disc.mem_hol (G.q_mem τ)) _)
  have h1 (a : K) (ha : onUnits (smooth (χ.on A.art) k) a ≠ 0) : ‖((fun _ => c⁻¹) * ∏ τ, G.q τ ^ e τ : G.X → ℂ_[p]) (a • v)‖ = 1 := by
    have : ‖a‖ = 1 := by_contra fun h => ha (if_neg h)
    simp only [Pi.mul_apply, Finset.prod_apply, Pi.pow_apply, G.q_smul, mul_pow, Finset.prod_mul_distrib, ← hc]
    rw [mul_comm, mul_inv_cancel_right₀ c0]
    simp only [norm_prod, norm_pow, norm_emb, this, one_pow, Finset.prod_const_one]
  refine ((ok.toDisc.tendsto_frac hg h1).const_smul (∏ τ, G.per z v τ ^ k τ)).congr' (fin.mono fun n hn => ?_)
  have eΨ : onUnits (smooth ((χ * η ^ n.factorial).on A.art) fun τ => k τ + (e τ * n.factorial : ℕ)) = onUnits (smooth (χ.on A.art) k) := by
    funext a; rw [(pow _).2.2]
    by_cases h : ‖a‖ = 1
    · rw [hn a h, mul_one]
    · rw [onUnits, if_neg h, zero_mul]
  have ep : ∏ τ, G.per z v τ ^ (k τ + (e τ * n.factorial : ℕ)) = (∏ τ, G.per z v τ ^ k τ) * c ^ n.factorial := by
    rw [hc, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun τ _ => ?_
    by_cases h : e τ = 0
    · simp [h]
    · rw [Cover.per, if_neg (ne h), zpow_add₀ (ne h), zpow_natCast, pow_mul]
  have ok' := (hv.fractionHypotheses_smooth (pow n.factorial).2.1 fun _ => pos n _).toDisc
  rw [eΨ] at ok'
  dsimp only
  rw [Cover.F, eΨ, ep, ← smul_smul, ← Disc.mul_const (D := G.D) (c ^ _), Cover.frac, ok'.mul_frac (Disc.const_mem trivial)]
  simp only [e0, zero_mul, Nat.cast_zero, add_zero] at ok' ⊢
  have congr {f v Ψ u w u' w'} (h : G.D.FractionHypotheses (V := K) f v Ψ u w) (h' : G.D.FractionHypotheses f v Ψ u' w') (e : u' * w = u * w') :
      G.D.frac f v Ψ u' w' = G.D.frac f v Ψ u w := by
    simpa using h.frac_congr (A := 1) (u' := u') (w' := w') (fun i j => by rw [Matrix.one_apply]; split_ifs; exacts [one_mem _, zero_mem _])
      (by simpa using h') (by simp [e])
  refine congrArg _ (congr { ok' with num := mul_mem (Disc.const_mem trivial) ok'.num }
    { ok.toDisc with
      den := mul_mem ok.toDisc.den (pow_mem hg _)
      ne := fun a ha => mul_ne_zero (ok.toDisc.ne a ha) (pow_ne_zero _ (norm_ne_zero_iff.1 (by rw [h1 a ha]; simp))) } (funext fun x => ?_))
  simp only [Pi.mul_apply, Pi.pow_apply, Finset.prod_apply, mul_pow, inv_pow]
  rw [mul_left_comm _ (_)⁻¹, mul_mul_mul_comm, mul_inv_cancel₀ (pow_ne_zero _ c0), one_mul]
  simp only [← Finset.prod_ite_mem_eq (Finset.univ.image I)ᶜ, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ => ?_
  split_ifs with h
  · simp only [← pow_mul, ← pow_add]; congr 1; omega
  · obtain ⟨i, rfl⟩ : ∃ i, I i = τ := by simpa using h
    simp [e0]

end ArtinSoluble.C.Rec.Ops
