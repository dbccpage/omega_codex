import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.Foundations.ClassFieldTheory.Part08
namespace ComplementsTheory
section
open scoped NumberField Classical
open TB9 WeilGroupLocal IsDedekindDomain NumberField Filter Topology
noncomputable section
namespace IdelicClassFields
namespace A
variable {K : Type} [Field K] [NumberField K] {c : Pl K → ℂ}
lemma nrm_lt (c : Pl K → ℂ) (s : ℝ) (x : Pl K × ℕ) :
    ‖lt c s x‖ = ‖c x.1‖ ^ (x.2 + 1) * wtN ((x.2 + 1) * s) x.1 / (x.2 + 1) := by
  rw [lt, norm_div, norm_mul, norm_pow, Complex.norm_natCast_cpow_of_pos (by linarith [two_le x.1])]
  congr 1
  · simp [wtN]
  · exact_mod_cast Complex.norm_natCast (x.2 + 1)
lemma lt_zero (c : Pl K → ℂ) (s : ℝ) (v) : lt c s (v, 0) = c v * wtN s v := by
  simp [lt, wtN, Complex.ofReal_cpow]
lemma primeZetaSummable_of_summable (h : T.DirichletSeriesSummable) (K : Type) [Field K] [NumberField K] : IsPrimeZetaSummable K := fun s hs => by
  have := (h K (fun _ => 1) s (by simp) (by simpa using hs)).comp_injective (Prod.mk_left_injective 0)
  refine this.congr fun v => ?_
  simp [nrm_lt]
lemma lt_le (hc : ∀ v, ‖c v‖ ≤ 1) {s t : ℝ} (h : t ≤ s) (x) :
    ‖lt c s x‖ ≤ wtN ((x.2 + 1) * t) x.1 / (x.2 + 1) := by
  rw [nrm_lt]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact (mul_le_of_le_one_left (primeNormWeight_nonneg _ _) (pow_le_one₀ (norm_nonneg _) (hc _))).trans
    (wt_anti (by gcongr) _)
lemma cont_F (h : T.DirichletSeriesSummable) (hc : ∀ v, ‖c v‖ ≤ 1) : ContinuousOn (fun s : ℝ => ∑' x, lt c s x) (Set.Ioi 1) := by
  intro s hs
  obtain ⟨t, h1, h2⟩ := exists_between (show 1 < s from hs)
  refine ContinuousAt.continuousWithinAt (ContinuousOn.continuousAt (s := Set.Ici t) ?_ (Ici_mem_nhds h2))
  refine continuousOn_tsum (fun x => Continuous.continuousOn ?_) (h K (fun _ => 1) t (by simp) (by simpa using h1))
    fun x s hs => (lt_le hc hs x).trans_eq (by simp [nrm_lt])
  have : (Ideal.absNorm x.1.asIdeal : ℂ) ≠ 0 := by have := two_le x.1; norm_cast; omega
  unfold lt
  refine (continuous_const.mul (Continuous.const_cpow (by fun_prop) (.inl this))).div_const _
lemma F_sub (h : T.DirichletSeriesSummable) (hc : ∀ v, ‖c v‖ ≤ 1) : ∃ C, ∀ s : ℝ, 1 < s → ‖∑' x, lt c s x - PS c s‖ ≤ C := by
  have S := summable_mul_of_summable_norm ((primeZetaSummable_of_summable h K 2 one_lt_two).norm)
    (summable_geometric_two.mul_left 2).norm
  refine ⟨_, fun s hs => le_of_eq_of_le ?_ (tsum_of_norm_bounded
    (f := fun x => if x.2 = 0 then 0 else lt c s x) S.hasSum ?_)⟩
  · have S1 := (h K c s hc (by simpa using hs)).of_norm
    have e : PS c s = ∑' x, if x.2 = 0 then lt c s x else 0 := by
      rw [← (Prod.mk_left_injective 0).tsum_eq]
      · simp [lt_zero, PS]
      · rintro ⟨v, j⟩ hx
        obtain rfl : j = 0 := by_contra fun hj => hx (by simp [hj])
        exact ⟨v, rfl⟩
    rw [e, ← S1.tsum_sub (S1.norm.of_norm_bounded fun x => by split_ifs <;> simp)]
    congr 2; funext x; split_ifs <;> simp
  · rintro ⟨v, _ | j⟩
    · simpa using primeNormWeight_nonneg 2 v
    simp only [Nat.succ_ne_zero, if_false]
    refine (lt_le hc hs.le _).trans ((div_le_self (primeNormWeight_nonneg _ _) (by simp; positivity)).trans ?_)
    have h2 := two_le' v
    simp only [wtN]
    rw [show -((((j + 1 : ℕ) : ℝ) + 1) * 1) = -2 + -(j : ℝ) by push_cast; ring, Real.rpow_add (by linarith),
      Real.rpow_neg (by linarith) j, Real.rpow_natCast, ← inv_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [pow_succ, show ∀ a : ℝ, 2 * (a * (1 / 2)) = a from fun a => by ring, one_div]
    gcongr
lemma continuousAt_gammaReal {s : ℂ} (hs : 0 < s.re) : ContinuousAt Complex.Gammaℝ s := by
  have := (Complex.differentiable_Gammaℝ_inv.continuous.continuousAt (x := s)).fun_inv₀
    (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hs))
  simpa only [inv_inv] using this
lemma gam_one (p : Finset (RealInfinitePlace K)) : ContinuousAt (Gam p) 1 ∧ Gam p 1 ≠ 0 := by
  have e : Complex.Gammaℂ = fun s => Complex.Gammaℝ s * Complex.Gammaℝ (s + 1) :=
    funext fun s => (Complex.Gammaℝ_mul_Gammaℝ_add_one s).symm
  have h : ∀ w, 0 < (1 + if w ∈ p then 1 else 0 : ℂ).re := fun w => by split_ifs <;> simp
  unfold Gam
  rw [e]
  refine ⟨(((continuousAt_gammaReal (by simp)).mul (ContinuousAt.comp (g := Complex.Gammaℝ) (continuousAt_gammaReal (by simp)) (by fun_prop))).pow _).mul
    (tendsto_finsetProd _ fun w _ => ContinuousAt.comp (g := Complex.Gammaℝ) (f := fun s => s + _) (continuousAt_gammaReal (h w))
      (by fun_prop)), mul_ne_zero (pow_ne_zero _ (mul_ne_zero ?_ ?_)) (Finset.prod_ne_zero_iff.2 fun w _ => ?_)⟩ <;>
    apply Complex.Gammaℝ_ne_zero_of_re_pos
  exacts [by simp, by simp, h w]
lemma dn_of (h : T.DirichletSeriesSummable) (hc : ∀ v, ‖c v‖ ≤ 1) {f Γ : ℂ → ℂ} (hf : Differentiable ℂ f) (h1 : ContinuousAt Γ 1)
    (h0 : Γ 1 ≠ 0) (e : ∀ s : ℂ, 1 < s.re → f s = s * (1 - s) * Γ s * LFunctionOfCoefficients c s) :
    ∃ n : ℕ, Dn c (1 - n) ∧ (n = 0 ↔ f 1 ≠ 0) := by
  have T1 : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 1) (𝓝 1) :=
    (Complex.continuous_ofReal.tendsto' 1 1 (by simp)).mono_left nhdsWithin_le_nhds
  have E : ∀ᶠ s : ℝ in 𝓝[>] 1, 1 < s ∧ Γ s ≠ 0 := Eventually.and self_mem_nhdsWithin (T1.eventually (h1.eventually_ne h0))
  have ne : ∀ s : ℝ, 1 < s → (s : ℂ) ≠ 0 ∧ (s : ℂ) - 1 ≠ 0 := fun s hs =>
    ⟨by norm_cast; linarith, by norm_cast; linarith⟩
  obtain ⟨n, g, ha, g0, hg⟩ := (hf.analyticAt 1).exists_eventuallyEq_pow_smul_nonzero_iff.2 fun hz => by
    obtain ⟨s, ⟨a, b⟩, d⟩ := (E.and (T1.eventually hz)).exists
    rw [e s (by simpa using a)] at d
    have := ne s a
    simp [LFunctionOfCoefficients, b, this.1, sub_eq_zero] at d
    norm_cast at d; linarith
  refine ⟨n, ⟨⟨1, hc⟩, ?_⟩, by rw [hg.self_of_nhds]; simp [g0]⟩
  have cE : ContinuousOn (fun s => (el s : ℂ)) (Set.Ioi 1) := Complex.continuous_ofReal.comp_continuousOn
    (((continuousOn_id.sub continuousOn_const).log fun s hs => (sub_pos.2 (show 1 < s from hs)).ne').neg)
  obtain ⟨C, hC⟩ := log_bdd (u := fun s => ∑' x, lt c s x - (1 - n) * el s) (L := -g 1 / (1 * Γ 1))
    ((cont_F h hc).sub (continuousOn_const.mul cE)) (by simp [g0, h0]) (by
      refine ((ha.continuousAt.tendsto.comp T1).neg.div (T1.mul (h1.tendsto.comp T1)) (by simpa)).congr' ?_
      filter_upwards [E, T1.eventually hg] with s ⟨a, b⟩ d
      rw [e s (by simpa using a), LFunctionOfCoefficients, smul_eq_mul] at d
      have := ne s a
      have x : Complex.exp (el s) = ((s : ℂ) - 1)⁻¹ := by
        rw [← Complex.ofReal_exp, el, Real.exp_neg, Real.exp_log (sub_pos.2 a)]; simp
      simp only [Function.comp, Pi.div_apply]
      rw [sub_mul, one_mul, Complex.exp_sub, Complex.exp_sub, Complex.exp_nat_mul, x, inv_pow]
      have p := pow_ne_zero n this.2
      have := this.1
      field_simp
      linear_combination d)
  obtain ⟨C', hC'⟩ := F_sub h hc
  have := (tendsto_div_densityDenominator_zero (u := fun s => PS c s - (1 - n) * el s) (C := C + C') (by
    filter_upwards [hC, self_mem_nhdsWithin] with s a b
    refine le_of_eq_of_le (by congr 1; ring) ((norm_sub_le _ _).trans (add_le_add a (hC' s b))))).add_const (1 - n : ℂ)
  rw [zero_add] at this
  refine this.congr' ?_
  filter_upwards [tendsto_densityDenominator_atTop.eventually_gt_atTop 0] with s h2
  have e : (el s : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
  field_simp; ring
lemma dn_hc (hF : T.HeckeFunctionalEquation₂) (h : T.DirichletSeriesSummable) (k : Fld) [NumberField k] (ω : IdeleGroup₂ k →* ℂˣ) (hω : IsOpenKernelHeckeCharacter ω)
    (hc1 : ∀ v, ‖hc ω v‖ ≤ 1) : ∃ n : ℕ, Dn (hc ω) (1 - n) ∧ (n = 0 ↔ ω = 1) := by
  obtain ⟨f, g, h1, -, h2, -, h3, h4⟩ := hF k ω hω
  obtain ⟨n, a, b⟩ := dn_of h hc1 h1 (gam_one _).1 (gam_one _).2 fun s hs => (h2 s hs).1
  exact ⟨n, a, b.trans ⟨fun x => by_contra fun y => x (h3 y), h4⟩⟩
lemma hc_one : hc (1 : IdeleGroup₂ K →* ℂˣ) = fun _ => 1 := funext fun v => by simp [hc, UnrAt]
lemma dn_one (hF : T.HeckeFunctionalEquation₂) (h : T.DirichletSeriesSummable) (k : Fld) [NumberField k] : Dn (fun _ : Pl k => 1) 1 := by
  obtain ⟨n, a, b⟩ := dn_hc hF h k 1 ⟨by simp, fun _ => rfl⟩ (by simp [hc_one])
  simpa [b.2 rfl, hc_one] using a
end A
end IdelicClassFields
end
end
section
open scoped NumberField Classical
open TB9 WeilGroupLocal WeilGroupLocal.F IsDedekindDomain NumberField Filter Topology
noncomputable section
namespace IdelicClassFields
namespace A
variable {A : Type} [CommGroup A] [Finite A]
lemma orth [Fintype (A →* ℂˣ)] (a : A) : ∑ ψ : A →* ℂˣ, (ψ a : ℂ) = if a = 1 then (Nat.card A : ℂ) else 0 := by
  have : NeZero ((Monoid.exponent A : ℕ) : ℂ) := ⟨by exact_mod_cast Monoid.exponent_ne_zero_of_finite⟩
  split_ifs with h
  · simp [h, ← CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A ℂ]
  · obtain ⟨ψ, hψ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity A ℂ h
    exact sum_hom_units_eq_zero ((Units.coeHom ℂ).comp (MonoidHom.eval a)) fun e =>
      hψ (Units.ext (DFunLike.congr_fun e ψ))
lemma norm_character_eq_one₄ (ψ : A →* ℂˣ) (a : A) : ‖(ψ a : ℂ)‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (n := Nat.card A) (by rw [← Units.val_pow_eq_pow_val, ← map_pow]; simp)
    Nat.card_pos.ne'
omit [Finite A] in
lemma unr_ae (hO : T.OpenSub) {k : Type} [Field k] [NumberField k] {ω : IdeleGroup₂ k →* A} (hω : IsOpenKernelHeckeCharacter ω) :
    ∀ᶠ v in cofinite, UnrAt ω v := by
  obtain ⟨-, ⟨S, hS⟩, -⟩ := hO k ω.ker hω.1
  refine S.eventually_cofinite_notMem.mono fun v hv u hu => hS _ (isLocalIdeleAt_localIdele v u).1 (fun w => ?_) fun w hw =>
    (isLocalIdeleAt_localIdele v u).ne (ne_of_mem_of_not_mem hw hv)
  by_cases e : w = v
  · subst e; rwa [(isLocalIdeleAt_localIdele w u).self]
  · rw [(isLocalIdeleAt_localIdele v u).ne e]; exact one_mem _
def pv {k : Type} [Field k] [NumberField k] (ω : IdeleGroup₂ k →* A) (v : Pl k) : A := ω (atI v (ex_pi v).choose)
lemma exists_density_character (hF : T.HeckeFunctionalEquation₂) (h : T.DirichletSeriesSummable) (k : Fld) [NumberField k] {ω : IdeleGroup₂ k →* A} (hω : IsOpenKernelHeckeCharacter ω)
    (hu : ∀ᶠ v in cofinite, UnrAt ω v) (hs : Function.Surjective ω) (ψ : A →* ℂˣ) :
    ∃ n : ℕ, Dn (fun v => (ψ (pv ω v) : ℂ)) (1 - n) ∧ (n = 0 ↔ ψ = 1) := by
  obtain ⟨n, a, b⟩ := dn_hc hF h k (ψ.comp ω) ⟨Subgroup.isOpen_mono (H₁ := ω.ker)
    (fun a ha => by simp [MonoidHom.mem_ker.1 ha]) hω.1, fun u => by simp [hω.2]⟩ fun v => by
      unfold hc; split_ifs <;> simp [norm_character_eq_one₄]
  refine ⟨n, a.congr (primeZetaSummable_of_summable h k) ⟨1, fun v => (norm_character_eq_one₄ _ _).le⟩ (hu.mono fun v hv => ?_), b.trans
    ⟨fun e => (MonoidHom.cancel_right hs).1 (e.trans (MonoidHom.one_comp ω).symm), fun e => by simp [e]⟩⟩
  rw [hc, if_pos (show UnrAt _ v from fun u hu => by simp [hv u hu])]; rfl
lemma main (hF : T.HeckeFunctionalEquation₂) (h : T.DirichletSeriesSummable) (k : Fld) [NumberField k] {ω : IdeleGroup₂ k →* A} (hω : IsOpenKernelHeckeCharacter ω)
    (hu : ∀ᶠ v in cofinite, UnrAt ω v) (hs : Function.Surjective ω) {c : Pl k → ℂ} {n : ℕ} (hc : Dn c 1)
    (hn : ∀ᶠ v in cofinite, (c v).re ≤ if pv ω v = 1 then (n : ℝ) else 0) :
    Nat.card A ≤ n ∧ (Nat.card A = n → (∀ ψ : A →* ℂˣ, ψ ≠ 1 → Dn (fun v => (ψ (pv ω v) : ℂ)) 0) ∧
      ∀ σ, Dn (fun v => if pv ω v = σ then 1 else 0) (1 / n)) := by
  have : NeZero ((Monoid.exponent A : ℕ) : ℂ) := ⟨by exact_mod_cast Monoid.exponent_ne_zero_of_finite⟩
  let _ := Fintype.ofFinite (A →* ℂˣ)
  have hS := primeZetaSummable_of_summable h k
  choose m h1 h2 using exists_density_character hF h k hω hu hs
  have h3 := (hc.mul (Nat.card A)).le hS ((dn_sum hS Finset.univ fun ψ _ => h1 ψ).mul n) (hn.mono fun v hv => by
    rw [orth]
    split_ifs at hv ⊢
    · simpa [mul_comm] using mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (Nat.card A))
    · simpa using mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (Nat.card A)) hv)
  have h4 : (Nat.card A : ℝ) ≤ n * (1 - ∑ ψ ∈ Finset.univ.erase 1, ((m ψ : ℝ) - 1)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 1), (h2 1).2 rfl] at h3
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, Complex.add_re, Complex.re_sum, Complex.sub_re,
      Complex.one_re, zero_mul, Finset.sum_sub_distrib] at h3 ⊢
    push_cast at h3
    linarith
  have h5 : ∀ ψ ∈ Finset.univ.erase 1, 0 ≤ (m ψ : ℝ) - 1 := fun ψ hψ => by
    have : m ψ ≠ 0 := mt (h2 ψ).1 (Finset.ne_of_mem_erase hψ)
    rw [sub_nonneg]; norm_cast; omega
  have h6 := Finset.sum_nonneg h5
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨by exact_mod_cast h4.trans (show _ ≤ (n : ℝ) by nlinarith), fun e => ?_⟩
  have np : (0 : ℝ) < n := by exact_mod_cast e ▸ Nat.card_pos
  rw [e] at h4
  have h7 := (Finset.sum_eq_zero_iff_of_nonneg h5).1 (le_antisymm (by nlinarith) h6)
  have h8 : ∀ ψ : A →* ℂˣ, ψ ≠ 1 → Dn (fun v => (ψ (pv ω v) : ℂ)) 0 := fun ψ hψ => by
    have : m ψ = 1 := by exact_mod_cast sub_eq_zero.1 (h7 ψ (by simp [hψ]))
    simpa [this] using h1 ψ
  refine ⟨h8, fun σ => ?_⟩
  have := (dn_sum hS Finset.univ (d := fun ψ : A →* ℂˣ => ψ σ⁻¹ * if ψ = 1 then 1 else 0) fun ψ _ => Dn.mul (by
    split_ifs with a
    · simpa [(h2 ψ).2 a] using h1 ψ
    · exact h8 ψ a) _).mul (1 / n)
  convert this using 1
  · funext v
    simp only [← Units.val_mul, ← map_mul, orth, inv_mul_eq_one, e, eq_comm (a := σ)]
    have : (n : ℂ) ≠ 0 := by exact_mod_cast np.ne'
    split_ifs <;> simp [this]
  · simp
end A
end IdelicClassFields
end
end
section
open scoped NumberField Pointwise Classical
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F IsDedekindDomain NumberField Filter Topology
noncomputable section
namespace IdelicClassFields
namespace A
variable {k E L : Fld} [NumberField k] [NumberField E]
def cnt (h : k ≤ E) (c : Pl E → ℂ) (v : Pl k) : ℂ :=
  ∑ w ∈ placesOver₂ h v with Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal, c w
lemma card_le (h : k ≤ E) (v) : (placesOver₂ h v).card ≤ (Gal E).relIndex (Gal k) := by
  rw [index_Gal h, ← finrank_sum v, ← Fintype.card_coe, Fintype.card_eq_sum_ones]
  refine Finset.sum_le_sum fun w _ => ?_
  let _ := (exT w).toAlgebra
  have := (isCompletionExtension_placesAboveAlong w).fin
  exact Module.finrank_pos
def bel (k : Fld) [NumberField k] (w : Pl E) : Pt := ptP k inferInstance (ptV E w).P (ptV E w).max
lemma mem_placesOver_iff₂ (h : k ≤ E) (v) (w) : w ∈ placesOver₂ h v ↔ (bel k w).v = v := by
  have : Ov _ (bel k w).v w := liesOver_of_le (x := bel k w) (y := ptV E w) ⟨h, rfl⟩
  exact (mem_plOver h v).trans ⟨fun e => HeightOneSpectrum.ext (this.symm.trans e),
    fun e => this.trans (congrArg _ e)⟩
lemma Dn.cnt (hS : T.DirichletSeriesSummable) (h : k ≤ E) {c : Pl E → ℂ} {δ} (hc : Dn c δ) : Dn (cnt h c) δ :=
  hc.push (primeZetaSummable_of_summable hS _) (primeZetaSummable_of_summable hS _) _ (fun w => (bel k w).v) (mem_placesOver_iff₂ h) (card_le h) fun w => by
    obtain ⟨-, f, h0, e, -⟩ := weil.sub (bel k w) (ptV E w) ⟨h, rfl⟩
    rw [(weil.phi _).2.2.2, (weil.phi _).2.2.2] at e
    exact ⟨f, h0, e⟩
lemma ram_ae (k L : Fld) [NumberField k] [FiniteDimensional ℚ L] : ∀ᶠ v : Pl k in cofinite,
    ∀ P : Ideal AlgebraicIntegers₂, P.under (𝓞 k) = v.asIdeal → Ine P ≤ Gal L := by
  obtain ⟨n, h0, h⟩ := ram_finite L
  refine eventually_cofinite.2 ((Ideal.finite_factors (I := Ideal.span {(n : 𝓞 k)}) (by simpa using h0)).subset
    fun v hv => ?_)
  by_contra hn
  exact hv fun P hP => h P fun a => hn (by
    rw [Set.mem_ofPred, Ideal.dvd_span_singleton, ← hP]; exact (nat_mem_under k P n).2 a)
omit [NumberField k] in
lemma frob_conj {P : Ideal AlgebraicIntegers₂} {φ g : G} (h : IsFrob k P φ) (hg : g ∈ Gal k) : IsFrob k (g⁻¹ • P) (g⁻¹ * φ * g) := by
  refine ⟨mul_mem (mul_mem (inv_mem hg) h.1) hg, fun x => ?_⟩
  rw [← Same.under ⟨g⁻¹, inv_mem hg, rfl⟩, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  simpa [mul_smul, smul_sub] using h.2 (g • x)
lemma frob_eq {P : Ideal AlgebraicIntegers₂} [P.IsMaximal] {φ ψ : G} (h : IsFrob k P φ) (h' : IsFrob k P ψ) : φ⁻¹ * ψ ∈ Ine P := by
  simpa using ((isDeg_iff h).1 (frob_iff.1 h')).1
lemma deg_one {x y : Pt} (h : x.FieldWithPlaceLe y) (hI : Ine x.P ≤ Gal y.k) {φ} (hφ : IsFrob x.k x.P φ) :
    y.q = x.q ↔ φ ∈ Gal y.k := by
  have := x.max
  have := y.max
  constructor
  · intro e
    obtain ⟨ψ, hψ⟩ := exists_frob y.k y.P
    have : IsFrob x.k x.P ψ := ⟨Gal_anti h.1 hψ.1, fun z => by
      have := hψ.2 z; rwa [show Nat.card _ = _ from e, ← h.2] at this⟩
    simpa using mul_mem hψ.1 (hI (frob_eq this hφ))
  · intro e
    obtain ⟨a, f, -, b, c, -⟩ := weil.sub x y h
    have := c φ (a.ge ⟨frobenius_mem_localWeilGroup hφ, e⟩)
    rw [deg_frob hφ] at this
    obtain rfl : f = 1 := by exact_mod_cast Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg f) this.symm
    simpa using b
lemma D_le {x : Pt} {E : Fld} [FiniteDimensional ℚ E] (h : x.k ≤ E) (hI : Ine x.P ≤ Gal E) {φ}
    (hφ : IsFrob x.k x.P φ) (e : φ ∈ Gal E) : x.D ≤ Gal E := fun g hg => by
  have := x.max
  obtain ⟨j, i, hi, n, hn, rfl⟩ := TB9.cyc E h hφ hg.2 hg.1
  exact mul_mem (mul_mem (pow_mem e j) (hI hi.1)) hn
lemma cnt_le (h : GalOver k E) {p : Pl k → Prop}
    (hp : ∀ v, (∀ P : Ideal AlgebraicIntegers₂, P.IsMaximal → P.under (𝓞 k) = v.asIdeal → TC9.loc k P ≤ Gal E) → p v) :
    ∀ᶠ v in cofinite, (cnt h.1 (fun _ => 1) v).re ≤ if p v then ((Gal E).relIndex (Gal k) : ℝ) else 0 := by
  refine (ram_ae k E).mono fun v hv => ?_
  simp only [cnt, Finset.sum_const, nsmul_eq_mul, mul_one, Complex.natCast_re]
  split_ifs with a
  · exact_mod_cast (Finset.card_filter_le _ _).trans (card_le h.1 v)
  rw [Finset.filter_eq_empty_iff.2 fun w hw e => a (hp v fun P _ hP g hg => ?_)]; · simp
  obtain rfl := (mem_placesOver_iff₂ h.1 v w).1 hw
  have := (bel k w).max
  obtain ⟨φ, hφ⟩ := exists_frob k (bel k w).P
  have hI := hv _ (bel k w).ov
  have := D_le (x := bel k w) h.1 hI hφ ((deg_one (x := bel k w) (y := ptV E w) ⟨h.1, rfl⟩ hI hφ).1 (by
    rw [(weil.phi _).2.2.2, (weil.phi _).2.2.2]; exact e))
  obtain ⟨t, ht, rfl⟩ := trans_primes k (bel k w).P P ((bel k w).ov.trans hP.symm)
  simpa [mul_assoc] using h.2 t ht _
    (this ⟨mem_Dec_smul.1 hg.1, (Gal k).mul_mem ((Gal k).mul_mem ((Gal k).inv_mem ht) hg.2) ht⟩)
lemma localIdele_mem_normIdeles_of_decomposition_le (hN : T.LocalNormSubgroupOpen) {v : Pl k}
    (h : ∀ P : Ideal AlgebraicIntegers₂, P.IsMaximal → P.under (𝓞 k) = v.asIdeal → TC9.loc k P ≤ Gal L) (a) :
    atI v a ∈ NmI k L := by
  refine ⟨fun w P hP ho y hy e => ?_, fun w c _ _ => by simp [(isLocalIdeleAt_localIdele v a).1]⟩
  by_cases hw : w = v
  · subst hw
    rw [(isLocalIdeleAt_localIdele w a).2.1]
    exact ((hN _ y hy).2.2.1 (by rw [ab_D hy, e]; exact inf_eq_left.2 (h P hP ho))).ge (Set.mem_univ a)
  · obtain ⟨n, hn⟩ := exists_localNorm_monoidHom hy
    exact ⟨1, by rw [(isLocalIdeleAt_localIdele v a).2.2 w hw, ← hn]; simp⟩
end A
end IdelicClassFields
namespace IdelicClassFields
open A
theorem second_inequality_and_density (hF : T.HeckeFunctionalEquation₂) (hS : T.DirichletSeriesSummable) (hG : T.NormGroupProperties) (hO : T.OpenSub) (hN : T.LocalNormSubgroupOpen) (k L : Fld)
    [NumberField k] (fd : FiniteDimensional ℚ L) (h : GalOver k L) :
    (IdelicNormGroup k L).index ≤ (Gal L).relIndex (Gal k) ∧ ((IdelicNormGroup k L).index = (Gal L).relIndex (Gal k) →
      ∀ ψ : IdeleGroup₂ k ⧸ IdelicNormGroup k L →* ℂˣ, ψ ≠ 1 → Dn (fun v => (ψ (pv (QuotientGroup.mk' _) v) : ℂ)) 0) := by
  have := nf L
  have o := (hG k L fd h).1
  have := (hO k _ o).2.2.1 le_sup_right
  have hω : IsOpenKernelHeckeCharacter (A := IdeleGroup₂ k ⧸ IdelicNormGroup k L) (QuotientGroup.mk' (IdelicNormGroup k L)) := ⟨by rwa [QuotientGroup.ker_mk'], fun u =>
    (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sup_right (MonoidHom.mem_range.2 ⟨u, rfl⟩))⟩
  exact (main hF hS k hω (unr_ae hO hω) (QuotientGroup.mk'_surjective _) ((dn_one hF hS L).cnt hS h.1)
    (cnt_le h fun v hv => (QuotientGroup.eq_one_iff _).2
      (Subgroup.mem_sup_left (Subgroup.subset_closure (localIdele_mem_normIdeles_of_decomposition_le hN hv _))))).imp_right fun a b => (a b).1
theorem secondNormIndexInequality_holds (hF : T.HeckeFunctionalEquation₂) (hS : T.DirichletSeriesSummable) (hG : T.NormGroupProperties) (hO : T.OpenSub) (hN : T.LocalNormSubgroupOpen) : T.SecondNormIndexInequality :=
  fun k L _ fd h => (second_inequality_and_density hF hS hG hO hN k L fd h).1
end IdelicClassFields
end
end
section
open scoped NumberField Pointwise Classical
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F IsDedekindDomain NumberField Filter Topology
noncomputable section
namespace IdelicClassFields
namespace A
lemma ab_cheb (hR : T.Recip) (hF : T.HeckeFunctionalEquation₂) (hS : T.DirichletSeriesSummable) {E L : Fld} [NumberField E] (h : AbG E L) {A : Type}
    [CommGroup A] [Finite A] (χ : Gal E →* A) (hk : ∀ g, χ g = 1 ↔ (g : G) ∈ Gal L) (hs : Function.Surjective χ)
    (σ : A) : ∃ c : Pl E → ℂ, Dn c (1 / Nat.card A) ∧ ∀ (w : Pl E) (P : Ideal AlgebraicIntegers₂), P.IsMaximal →
      P.under (𝓞 E) = w.asIdeal → Ine P ≤ Gal L → ∀ φ : Gal E, IsFrob E P φ → c w = if χ φ = σ then 1 else 0 := by
  have := h.2.1
  have := nf L
  obtain ⟨ω, ⟨h1, h2⟩, -, h3⟩ := hR E L h A χ hk
  have hg : GalOver E L := ⟨h.1, fun g hg t ht => by
    simpa using mul_mem (h.2.2 g hg t (Gal_anti h.1 ht)) ht⟩
  have e : Nat.card A = (Gal L).relIndex (Gal E) := by
    rw [Subgroup.relIndex, show (Gal L).subgroupOf (Gal E) = χ.ker from Subgroup.ext fun g => (hk g).symm,
      Subgroup.index_ker, MonoidHom.range_eq_top.2 hs, Subgroup.card_top]
  have fr : ∀ v : Pl E, ∃ φ : Gal E, IsFrob E (ptV E v).P φ := fun v => by
    have := (ptV E v).max
    obtain ⟨φ, hφ⟩ := exists_frob E (ptV E v).P
    exact ⟨⟨φ, hφ.1⟩, hφ⟩
  have := ((main hF hS E h1 ((ram_ae E L).mono fun v hv u hu => by
      obtain ⟨φ, hφ⟩ := fr v
      rw [h2 v _ (ptV E v).max (ptV E v).ov (fun g a => (hk g).2 (hv _ (ptV E v).ov a)) φ hφ, mem_localUnitGroup_iff_ord.1 hu, zpow_zero])
    (MonoidHom.range_eq_top.1 (h3.trans (MonoidHom.range_eq_top.2 hs))) ((dn_one hF hS L).cnt hS h.1)
    (cnt_le hg fun v hv => by
      obtain ⟨φ, hφ⟩ := fr v
      have hv := hv _ (ptV E v).max (ptV E v).ov
      have := (ptV E v).max
      rw [pv, h2 v _ (ptV E v).max (ptV E v).ov (fun g a => (hk g).2 (hv ⟨Ine_le_Dec _ a, g.2⟩)) φ hφ,
        (hk φ).2 (hv (frob_loc hφ)), one_zpow])).2 e).2 σ
  refine ⟨_, e ▸ this, fun w P a b c φ hφ => ?_⟩
  rw [pv, h2 w P a b (fun g a => (hk g).2 (c a)) φ hφ, (ex_pi w).choose_spec, zpow_one]
lemma count {k E L : Fld} [NumberField k] [NumberField E] (h : k ≤ E) {Q : Type} [Group Q] [Fintype Q]
    (π : Gal k →* Q) (hs : Function.Surjective π) (hL : Gal L ≤ Gal E) {σ : Q}
    (hE : ∀ g : Gal k, (g : G) ∈ Gal E ↔ π g ∈ Subgroup.zpowers σ) {c : Pl E → ℂ}
    (hc : ∀ (w : Pl E) (P : Ideal AlgebraicIntegers₂), P.IsMaximal → P.under (𝓞 E) = w.asIdeal → Ine P ≤ Gal L →
      ∀ φ : Gal k, IsFrob E P φ → c w = if π φ = σ then 1 else 0)
    {v : Pl k} (hI : ∀ P : Ideal AlgebraicIntegers₂, P.under (𝓞 k) = v.asIdeal → Ine P ≤ Gal L) (φ : Gal k)
    (hφ : IsFrob k (ptV k v).P φ) :
    Nat.card (Subgroup.zpowers σ) * cnt h c v = (Finset.univ.filter fun q => q⁻¹ * π φ * q = σ).card := by
  choose s hs using hs
  let x := ptV k v
  let y := ptP E inferInstance x.P x.max
  have hy : x.FieldWithPlaceLe y := ⟨h, rfl⟩
  let pl : Gal k → Pl E := fun g => (conjPlace₂ y g).v
  have ov : ∀ g : Gal k, ((g : G)⁻¹ • x.P).under (𝓞 k) = v.asIdeal := fun g =>
    (Same.under ⟨_, inv_mem g.2, rfl⟩).symm.trans x.ov
  let z := fun g : Gal k => mvP x ((g : G)⁻¹ • x.P) (conjPlace₂ y g).max (ov g)
  have fz : ∀ g : Gal k, IsFrob k (z g).P (g⁻¹ * φ * g : Gal k) := fun g => frob_conj hφ g.2
  have Iz : ∀ g : Gal k, Ine (z g).P ≤ Gal E := fun g => (hI _ (ov g)).trans hL
  have k0 : ∀ g : Gal k, (conjPlace₂ y g).q = (z g).q ↔ π (g⁻¹ * φ * g) ∈ Subgroup.zpowers σ := fun g =>
    (deg_one (x := z g) (y := conjPlace₂ y g) ⟨h, rfl⟩ (Iz g) (fz g)).trans (hE _)
  have k1 : ∀ g : Gal k, Ideal.absNorm (pl g).asIdeal = Ideal.absNorm v.asIdeal ↔
      π (g⁻¹ * φ * g) ∈ Subgroup.zpowers σ := fun g => by
    rw [← k0, (weil.phi _).2.2.2, (weil.phi _).2.2.2]; rfl
  have k2 : ∀ g : Gal k, π (g⁻¹ * φ * g) ∈ Subgroup.zpowers σ →
      c (pl g) = if π (g⁻¹ * φ * g) = σ then 1 else 0 := fun g a =>
    hc _ _ (conjPlace₂ y g).max (conjPlace₂ y g).ov (hI _ (ov g)) _ ⟨(hE _).2 a, fun u => by
      have := (fz g).2 u
      rwa [← show Nat.card (𝓞 E ⧸ (conjPlace₂ y g).P.under (𝓞 E)) = Nat.card (𝓞 k ⧸ (z g).P.under (𝓞 k)) from
        (k0 g).2 a] at this⟩
  have k3 : ∀ g g0 : Gal k, π (g0⁻¹ * φ * g0) ∈ Subgroup.zpowers σ →
      (pl g = pl g0 ↔ (π g)⁻¹ * π g0 ∈ Subgroup.zpowers σ) := fun g g0 a => by
    rw [show pl g = pl g0 ↔ _ from conjPlace_eq_iff, ← map_inv, ← map_mul, ← hE]
    refine ⟨fun ⟨t, ht, e⟩ => (mul_mem_cancel_left ht).1 (D_le (x := z g0) h (Iz g0) (fz g0) ((hE _).2 a)
      ⟨mem_Dec.2 ?_, mul_mem (Gal_anti h ht) (g⁻¹ * g0).2⟩), fun b => ⟨_, inv_mem b, by simp [mul_smul]⟩⟩
    change (t * ((g : G)⁻¹ * g0)) • (g0 : G)⁻¹ • y.P = (g0 : G)⁻¹ • y.P
    rw [mul_smul, mul_smul, smul_inv_smul, ← e]
  have cj : ∀ q, π ((s q)⁻¹ * φ * s q) = q⁻¹ * π φ * q := fun q => by simp [hs]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun q => pl (s q)) (t := placesOver₂ h v)
    fun q _ => mem_placesAboveAlong_iff.2 (conjPlace_liesOver hy (s q).2), cnt, Finset.sum_filter, Finset.mul_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  obtain ⟨g0, rfl⟩ : ∃ g : Gal k, pl g = w := by
    have := x.max
    have := (ptV E w).max
    obtain ⟨t, ht, e⟩ := trans_primes k x.P (ptV E w).P
      (x.ov.trans ((bel k w).ov.trans (congrArg _ ((mem_placesOver_iff₂ h v w).1 hw))).symm)
    refine ⟨⟨t⁻¹, inv_mem ht⟩, HeightOneSpectrum.ext (Eq.trans ?_ (ptV E w).ov)⟩
    rw [e]; exact congrArg (Ideal.under (𝓞 E)) (show t⁻¹⁻¹ • x.P = _ by simp)
  by_cases a : π (g0⁻¹ * φ * g0) = σ
  · have b : π (g0⁻¹ * φ * g0) ∈ Subgroup.zpowers σ := a ▸ Subgroup.mem_zpowers _
    rw [if_pos ((k1 g0).2 b), k2 g0 b, if_pos a, mul_one, Nat.cast_inj, ← Nat.card_eq_finsetCard]
    refine Nat.card_congr ⟨fun t => ⟨π g0 * t⁻¹, ?_⟩, fun q => ⟨q.1⁻¹ * π g0, ?_⟩, fun t => by simp, fun q => by simp⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, (k3 _ _ b).2 (by simp [hs])⟩
      obtain ⟨_, i, rfl⟩ := t
      simp only [map_mul, map_inv] at a
      rw [show ∀ u, (π g0 * u)⁻¹ * π φ * (π g0 * u) = u⁻¹ * ((π g0)⁻¹ * π φ * π g0) * u from fun u => by group, a]
      simp only [Subgroup.coe_inv]; group
    · simpa [hs] using (k3 _ _ b).1 (Finset.mem_filter.1 q.2).2
  · rw [Finset.filter_eq_empty_iff.2 fun q hq e => a ?_]
    · split_ifs with b
      · rw [k2 g0 ((k1 g0).1 b), if_neg a]; simp
      · simp
    have d := (cj q).trans (Finset.mem_filter.1 hq).2
    have b : π ((s q)⁻¹ * φ * s q) ∈ Subgroup.zpowers σ := d ▸ Subgroup.mem_zpowers _
    have := k2 _ b
    rw [if_pos d, e, k2 g0 ((k1 g0).1 (e ▸ (k1 _).2 b))] at this
    exact (zero_ne_one ((if_neg a).symm.trans this)).elim
lemma ex_E {k L : Fld} [FiniteDimensional ℚ L] (h : k ≤ L) {Q : Type} [Group Q] (π : Gal k →* Q)
    (hπ : ∀ g, π g = 1 ↔ (g : G) ∈ Gal L) (Z : Subgroup Q) : ∃ E : Fld, FiniteDimensional ℚ E ∧ k ≤ E ∧ E ≤ L ∧
      ∀ g : Gal k, (g : G) ∈ Gal E ↔ π g ∈ Z := by
  obtain ⟨E, fd, e⟩ := fld_of_sub ((Z.comap π).map (Gal k).subtype) (N := L) inferInstance
    fun g hg => ⟨⟨g, Gal_anti h hg⟩, by
      change π _ ∈ Z
      rw [(hπ _).2 hg]; exact one_mem _, rfl⟩
  have l1 : Gal E ≤ Gal k := e.trans_le (Subgroup.map_subtype_le _)
  have hE : ∀ g : Gal k, (g : G) ∈ Gal E ↔ π g ∈ Z := fun g => by simp [e]
  have l2 : Gal L ≤ Gal E := fun g hg => (hE ⟨g, Gal_anti h hg⟩).2 (by rw [(hπ _).2 hg]; exact one_mem _)
  have le : ∀ {a b : Fld}, Gal b ≤ Gal a → a ≤ b := fun l x hx => mem_of_fixed fun g hg => mem_Gal.1 (l hg) x hx
  exact ⟨E, fd, le l1, le l2, hE⟩
lemma cyc_cheb (hR : T.Recip) (hF : T.HeckeFunctionalEquation₂) (hS : T.DirichletSeriesSummable) {k E L : Fld} [NumberField E] [FiniteDimensional ℚ L]
    (h1 : k ≤ E) (h2 : E ≤ L) {Q : Type} [Group Q] [Finite Q] (π : Gal k →* Q) (hs : Function.Surjective π)
    (hπ : ∀ g, π g = 1 ↔ (g : G) ∈ Gal L) {σ : Q} (hE : ∀ g : Gal k, (g : G) ∈ Gal E ↔ π g ∈ Subgroup.zpowers σ) :
    ∃ c : Pl E → ℂ, Dn c (1 / Nat.card (Subgroup.zpowers σ)) ∧ ∀ (w : Pl E) (P : Ideal AlgebraicIntegers₂), P.IsMaximal →
      P.under (𝓞 E) = w.asIdeal → Ine P ≤ Gal L → ∀ φ : Gal k, IsFrob E P φ → c w = if π φ = σ then 1 else 0 := by
  have l1 := Gal_anti h1
  let _ : CommGroup (Subgroup.zpowers σ) := IsCyclic.commGroup
  obtain ⟨χ, hχ⟩ : ∃ χ : Gal E →* Subgroup.zpowers σ, ∀ g, (χ g : Q) = π ⟨g, l1 g.2⟩ :=
    ⟨(π.comp (Subgroup.inclusion l1)).codRestrict _ fun g => (hE ⟨g, l1 g.2⟩).1 g.2, fun _ => rfl⟩
  have hk : ∀ g, χ g = 1 ↔ (g : G) ∈ Gal L := fun g => by rw [Subtype.ext_iff, hχ]; exact hπ _
  have ab : AbG E L := ⟨h2, inferInstance, fun a ha b hb => by
    have := (hk (⟨a, ha⟩ * ⟨b, hb⟩ * (⟨a, ha⟩ : Gal E)⁻¹ * (⟨b, hb⟩ : Gal E)⁻¹)).1 (by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_cancel_comm, mul_inv_cancel])
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using this⟩
  have su : Function.Surjective χ := fun t => by
    obtain ⟨g, hg⟩ := hs t
    exact ⟨⟨g, (hE g).2 (hg ▸ t.2)⟩, Subtype.ext ((hχ _).trans hg)⟩
  obtain ⟨c, h1, h2⟩ := ab_cheb hR hF hS ab χ hk su ⟨σ, Subgroup.mem_zpowers σ⟩
  refine ⟨c, h1, fun w P a b d ψ hψ => ?_⟩
  rw [h2 w P a b d ⟨ψ, hψ.1⟩ hψ]
  have : χ ⟨ψ, hψ.1⟩ = ⟨σ, Subgroup.mem_zpowers σ⟩ ↔ π ψ = σ := by rw [Subtype.ext_iff, hχ]
  by_cases e : π ψ = σ
  · rw [if_pos e, if_pos (this.2 e)]
  · rw [if_neg e, if_neg (mt this.1 e)]
lemma dn_theta (hR : T.Recip) (hF : T.HeckeFunctionalEquation₂) (hS : T.DirichletSeriesSummable) {k L : Fld} [NumberField k] [FiniteDimensional ℚ L]
    (h : k ≤ L) {Q : Type} [Group Q] [Fintype Q] (π : Gal k →* Q) (hs : Function.Surjective π)
    (hπ : ∀ g, π g = 1 ↔ (g : G) ∈ Gal L) (φ : Pl k → Gal k) (hφ : ∀ v, IsFrob k (ptV k v).P (φ v)) (σ : Q) :
    Dn (fun v => ((Finset.univ.filter fun q => q⁻¹ * π (φ v) * q = σ).card : ℂ)) 1 := by
  obtain ⟨E, fd, l1, l2, hE⟩ := ex_E h π hπ (Subgroup.zpowers σ)
  have := nf E
  obtain ⟨c, h1, h3⟩ := cyc_cheb hR hF hS l1 l2 π hs hπ hE
  have := ((h1.cnt hS l1).mul (Nat.card (Subgroup.zpowers σ))).congr (primeZetaSummable_of_summable hS k)
    (c' := fun v => ((Finset.univ.filter fun q => q⁻¹ * π (φ v) * q = σ).card : ℂ))
    ⟨Fintype.card Q, fun v => by simpa using Finset.card_le_univ _⟩
    ((ram_ae k L).mono fun v hv => count l1 π hs (Gal_anti l2) hE h3 hv _ (hφ v))
  rwa [mul_one_div_cancel (by exact_mod_cast Nat.card_pos.ne')] at this
lemma dn_C (hR : T.Recip) (hF : T.HeckeFunctionalEquation₂) (hS : T.DirichletSeriesSummable) {k L : Fld} [NumberField k] [FiniteDimensional ℚ L]
    (h : k ≤ L) {Q : Type} [Group Q] [Finite Q] (π : Gal k →* Q) (hs : Function.Surjective π)
    (hπ : ∀ g, π g = 1 ↔ (g : G) ∈ Gal L) (φ : Pl k → Gal k) (hφ : ∀ v, IsFrob k (ptV k v).P (φ v)) {C : Set Q}
    (cj : ∀ a q, q⁻¹ * a * q ∈ C ↔ a ∈ C) :
    Dn (fun v => if π (φ v) ∈ C then 1 else 0) ((C.ncard : ℝ) / Nat.card Q : ℝ) := by
  let _ := Fintype.ofFinite Q
  convert (dn_sum (primeZetaSummable_of_summable hS k) C.toFinset fun σ _ => dn_theta hR hF hS h π hs hπ φ hφ σ).mul (1 / Nat.card Q) using 1
  · funext v
    rw [← Nat.cast_sum, Finset.sum_card_fiberwise_eq_card_filter _ _ fun q => q⁻¹ * π (φ v) * q]
    simp only [Set.mem_toFinset, cj]
    split_ifs with a <;> simp [a]
  · simp [Set.ncard_eq_toFinset_card', div_eq_inv_mul]
end A
end IdelicClassFields
namespace IdelicClassFields
open A
theorem cheb (hR : T.Recip) (hF : T.HeckeFunctionalEquation₂) (hS : T.DirichletSeriesSummable) : Cheb := fun k L _ fd h C hC => by
  have : ((Gal L).subgroupOf (Gal k)).Normal := ⟨fun n hn g => h.2 g g.2 n hn⟩
  have := finiteIndex_gal L
  let π := QuotientGroup.mk' ((Gal L).subgroupOf (Gal k))
  have hs : Function.Surjective π := QuotientGroup.mk'_surjective _
  have hπ : ∀ g, π g = 1 ↔ (g : G) ∈ Gal L := fun g => QuotientGroup.eq_one_iff _
  have fr : ∀ v : Pl k, ∃ φ : Gal k, IsFrob k (ptV k v).P φ := fun v => by
    have := (ptV k v).max
    obtain ⟨φ, hφ⟩ := exists_frob k (ptV k v).P
    exact ⟨⟨φ, hφ.1⟩, hφ⟩
  choose φ hφ using fr
  have cj : ∀ a q, q⁻¹ * a * q ∈ C ↔ a ∈ C := fun a q => by
    obtain ⟨a, rfl⟩ := hs a
    obtain ⟨q, rfl⟩ := hs q
    exact ⟨fun b => by simpa [mul_assoc, π] using hC (q⁻¹ * a * q) q b, fun b => by simpa [π] using hC a q⁻¹ b⟩
  refine Dn.den (dn_one hF hS k) ((dn_C hR hF hS h.1 π hs hπ φ hφ cj).congr (primeZetaSummable_of_summable hS k)
    ⟨1, fun v => by dsimp only; split_ifs <;> simp⟩ ((ram_ae k L).mono fun v hv => ?_))
  have := (ptV k v).max
  refine if_congr ⟨fun a P _ hP => ⟨inf_le_left.trans (hv P hP), fun ψ hψ => ?_⟩,
    fun a => (a _ (ptV k v).max (ptV k v).ov).2 _ (hφ v)⟩ rfl rfl
  obtain ⟨t, ht, e⟩ := trans_primes k P (ptV k v).P (hP.trans (ptV k v).ov.symm)
  have b := frob_conj (hφ v) ht
  rw [e, inv_smul_smul] at b
  have := (hπ (((⟨t, ht⟩ : Gal k)⁻¹ * φ v * ⟨t, ht⟩)⁻¹ * ψ)).2 (hv P hP (frob_eq b hψ))
  rw [map_mul, map_inv, inv_mul_eq_one] at this
  change π ψ ∈ C
  rw [← this, map_mul, map_mul, map_inv, cj]; exact a
end IdelicClassFields
end
end
section
noncomputable section
namespace IdelicClassFields
namespace I
open LinearMap
variable {M M' M'' : Type} [AddCommGroup M] [AddCommGroup M'] [AddCommGroup M'']
def CyclicNormEndomorphism (s : Module.End ℤ M) (n : ℕ) : Module.End ℤ M := ∑ i ∈ Finset.range n, s ^ i
def h0 (s : Module.End ℤ M) (n : ℕ) : ℕ := (range (CyclicNormEndomorphism s n)).toAddSubgroup.relIndex (ker (s - 1)).toAddSubgroup
def h1 (s : Module.End ℤ M) (n : ℕ) : ℕ := (range (s - 1)).toAddSubgroup.relIndex (ker (CyclicNormEndomorphism s n)).toAddSubgroup
def hq (s : Module.End ℤ M) (n : ℕ) : ℚ := (h0 s n : ℚ) / h1 s n
variable {s : Module.End ℤ M} {s' : Module.End ℤ M'} {s'' : Module.End ℤ M''} {n : ℕ}
lemma hq_ne : hq s n ≠ 0 ↔ h0 s n * h1 s n ≠ 0 := by simp [hq]
lemma eq_pow {φ : M →ₗ[ℤ] M'} (h : ∀ x, φ (s x) = s' (φ x)) (k : ℕ) (x : M) : φ ((s ^ k) x) = (s' ^ k) (φ x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, h, ih]; rfl
lemma eq_N {φ : M →ₗ[ℤ] M'} (h : ∀ x, φ (s x) = s' (φ x)) (x : M) : φ (CyclicNormEndomorphism s n x) = CyclicNormEndomorphism s' n (φ x) := by
  simp [CyclicNormEndomorphism, LinearMap.sum_apply, eq_pow h]
lemma sub_one_apply_norm_eq_zero (h : s ^ n = 1) (x : M) : (s - 1) (CyclicNormEndomorphism s n x) = 0 := by
  rw [← Module.End.mul_apply, CyclicNormEndomorphism, mul_geom_sum, h, sub_self]; rfl
lemma norm_apply_sub_one_eq_zero (h : s ^ n = 1) (x : M) : CyclicNormEndomorphism s n ((s - 1) x) = 0 := by
  rw [← Module.End.mul_apply, CyclicNormEndomorphism, geom_sum_mul, h, sub_self]; rfl
def mu (f : M →ₗ[ℤ] M') : Multiplicative M →* Multiplicative M' := AddMonoidHom.toMultiplicative f.toAddMonoidHom
lemma mu_idx (f g : Module.End ℤ M) :
    (mu g).range.relIndex (mu f).ker = (range g).toAddSubgroup.relIndex (ker f).toAddSubgroup := by
  rw [← AddSubgroup.relIndex_toSubgroup]
  congr 1
lemma herbrand_quotient_exact_properties (H : T.HerbrandMultiplicativity) (i : M' →ₗ[ℤ] M) (p : M →ₗ[ℤ] M'') (hi : Function.Injective i)
    (hp : Function.Surjective p) (e : range i = ker p) (h : s ^ n = 1) (ei : ∀ x, i (s' x) = s (i x))
    (ep : ∀ x, p (s x) = s'' (p x)) :
    (hq s' n ≠ 0 → hq s'' n ≠ 0 → hq s n = hq s' n * hq s'' n) ∧ (hq s' n ≠ 0 → hq s n ≠ 0 → hq s'' n ≠ 0) ∧
    (hq s n ≠ 0 → hq s'' n ≠ 0 → hq s' n ≠ 0) ∧ (Finite M → hq s n = 1) := by
  have := H _ _ _ (mu i) (mu p) (mu (s' - 1)) (mu (CyclicNormEndomorphism s' n)) (mu (s - 1)) (mu (CyclicNormEndomorphism s n)) (mu (s'' - 1)) (mu (CyclicNormEndomorphism s'' n))
    hi hp (Subgroup.ext fun x => (SetLike.ext_iff.1 e x.toAdd)) (MonoidHom.ext fun x => sub_one_apply_norm_eq_zero h x.toAdd)
    (MonoidHom.ext fun x => norm_apply_sub_one_eq_zero h x.toAdd)
    (MonoidHom.ext fun x => show i ((s' - 1) x.toAdd) = (s - 1) (i x.toAdd) by simp [ei])
    (MonoidHom.ext fun x => eq_N ei x.toAdd)
    (MonoidHom.ext fun x => show p ((s - 1) x.toAdd) = (s'' - 1) (p x.toAdd) by simp [ep])
    (MonoidHom.ext fun x => eq_N ep x.toAdd)
  simp only [mu_idx] at this
  obtain ⟨a, b, c, d, f⟩ := this
  simp only [hq_ne]
  refine ⟨fun x y => ?_, b, c, fun x => ?_⟩
  · have z := a x y
    have d := congrArg (Nat.cast : ℕ → ℚ) (d x y)
    simp only [ne_eq, mul_eq_zero, not_or] at x y z
    obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y; obtain ⟨z1, z2⟩ := z
    unfold hq h0 h1 at *
    push_cast at d
    field_simp
    linear_combination d
  · obtain ⟨f1, f2⟩ := f x
    unfold hq h0 h1
    rw [← f1, div_self (by exact_mod_cast f2)]
lemma cyclicHerbrandQuotient_of_finite (H : T.HerbrandMultiplicativity) [Finite M] (h : s ^ n = 1) : hq s n = 1 :=
  (herbrand_quotient_exact_properties (s' := s) (s'' := (1 : Module.End ℤ PUnit)) H LinearMap.id 0 (fun _ _ => id) (fun _ => ⟨0, rfl⟩) (by simp) h
    (fun _ => rfl) (fun _ => rfl)).2.2.2 ‹_›
lemma cyclicHerbrandQuotient_eq_of_injective (H : T.HerbrandMultiplicativity) (i : M' →ₗ[ℤ] M) (hi : Function.Injective i) [Finite (M ⧸ range i)] (h : s ^ n = 1)
    (ei : ∀ x, i (s' x) = s (i x)) : hq s' n = hq s n := by
  let t : Module.End ℤ (M ⧸ range i) := (range i).mapQ _ s (by rintro _ ⟨x, rfl⟩; exact ⟨_, ei x⟩)
  have ht : hq t n = 1 := cyclicHerbrandQuotient_of_finite H (LinearMap.ext fun x => by
    obtain ⟨x, rfl⟩ := (range i).mkQ_surjective x
    rw [← eq_pow (φ := (range i).mkQ) (s := s) (fun _ => rfl) n x, h]; rfl)
  obtain ⟨a, -, b, -⟩ := herbrand_quotient_exact_properties (s'' := t) H i (range i).mkQ hi (range i).mkQ_surjective (by simp) h ei (fun _ => rfl)
  rw [ht] at a b
  by_cases z : hq s' n = 0
  · rw [z]; by_contra y; exact b (Ne.symm y) one_ne_zero z
  · rw [a z one_ne_zero, mul_one]
lemma cyclicHerbrandQuotient_mul_of_exact (H : T.HerbrandMultiplicativity) (i : M' →ₗ[ℤ] M) (p : M →ₗ[ℤ] M'') (hi : Function.Injective i)
    [Finite (M'' ⧸ range p)] (e : range i = ker p) (h : s ^ n = 1) (h'' : s'' ^ n = 1) (ei : ∀ x, i (s' x) = s (i x))
    (ep : ∀ x, p (s x) = s'' (p x)) (a : hq s' n ≠ 0) (b : hq s'' n ≠ 0) : hq s n = hq s' n * hq s'' n := by
  let t : Module.End ℤ (range p) := s''.restrict (by rintro _ ⟨x, rfl⟩; exact ⟨_, ep x⟩)
  haveI : Finite (M'' ⧸ range (range p).subtype) := by rwa [Submodule.range_subtype]
  have : hq t n = hq s'' n := cyclicHerbrandQuotient_eq_of_injective H (range p).subtype Subtype.val_injective h'' fun _ => rfl
  rw [← this] at b ⊢
  exact (herbrand_quotient_exact_properties (s'' := t) H i p.rangeRestrict hi p.surjective_rangeRestrict (by rwa [ker_rangeRestrict]) h ei
    fun x => Subtype.ext (ep x)).1 a b
variable {W V : Type} [Fintype W] [Fintype V] [DecidableEq V]
def pm (τ : Equiv.Perm W) (R : Type) [AddCommGroup R] : Module.End ℤ (W → R) := LinearMap.funLeft ℤ R τ
omit [Fintype W] in
lemma permutationModule_pow_apply (τ : Equiv.Perm W) {R : Type} [AddCommGroup R] (k : ℕ) (f : W → R) (w) :
    (pm τ R ^ k) f w = f ((τ ^ k) w) := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih => rw [pow_succ', Module.End.mul_apply, pow_succ]; exact ih _
omit [Fintype W] in
lemma pm_one {τ : Equiv.Perm W} {R : Type} [AddCommGroup R] (h : τ ^ n = 1) : pm τ R ^ n = 1 :=
  LinearMap.ext fun f => funext fun w => by rw [permutationModule_pow_apply, h]; rfl
lemma herbrandQuotient_permutationModule (τ : Equiv.Perm W) (h : τ ^ n = 1) (p : W → V) (hp : Function.Surjective p) (e : V → ℕ)
    (ho : ∀ w w', p w = p w' ↔ ∃ k : ℕ, (τ ^ k) w = w') (he : ∀ v, e v * (Finset.univ.filter (p · = v)).card = n)
    (hn : n ≠ 0) : hq (pm τ ℤ) n = ∏ v, (e v : ℚ) := by
  classical
  have inv : ∀ f : W → ℤ, (pm τ ℤ - 1) f = 0 → ∀ w w', p w = p w' → f w = f w' := by
    intro f hf w w' hw
    obtain ⟨k, rfl⟩ := (ho _ _).1 hw
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [ih ((ho _ _).2 ⟨k, rfl⟩), pow_succ']
      exact (sub_eq_zero.1 (congrFun hf ((τ ^ k) w))).symm
  let σ : (W → ℤ) → V → ℤ := fun f v => ∑ w with p w = v, f w
  have hN : ∀ f w, CyclicNormEndomorphism (pm τ ℤ) n f w = e (p w) * σ f (p w) := by
    intro f w
    have c : ((Finset.univ.filter (p · = p w)).card : ℤ) ≠ 0 :=
      Nat.cast_ne_zero.2 fun z => hn (by rw [← he (p w), z, mul_zero])
    apply mul_left_cancel₀ c
    have h1 : σ (CyclicNormEndomorphism (pm τ ℤ) n f) (p w) = (Finset.univ.filter (p · = p w)).card * CyclicNormEndomorphism (pm τ ℤ) n f w := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun w' hw => inv _ (sub_one_apply_norm_eq_zero (pm_one h) f) _ _ (Finset.mem_filter.1 hw).2
    rw [← h1, ← mul_assoc, mul_comm _ (e _ : ℤ), ← Nat.cast_mul, he]
    simp only [σ, CyclicNormEndomorphism, LinearMap.sum_apply, Finset.sum_apply, permutationModule_pow_apply]
    rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.card_range n, ← Finset.sum_const, Finset.card_range]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_equiv (τ ^ k) (fun x => ?_) fun _ _ => rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← (ho x _).2 ⟨k, rfl⟩]
  choose r hr using hp
  have e0 : ∀ v, e v ≠ 0 := fun v z => hn (by rw [← he v, z, zero_mul])
  have H1 : h1 (pm τ ℤ) n = 1 := by
    refine AddSubgroup.relIndex_eq_one.2 fun f hf => ?_
    have hs : ∀ v, σ f v = 0 := fun v => by
      have := hN f (r v)
      rw [show CyclicNormEndomorphism (pm τ ℤ) n f = 0 from hf, hr] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (Nat.cast_ne_zero.2 (e0 v))
    have k1 : ∀ (k : ℕ) w, Pi.single ((τ ^ k) w) (1 : ℤ) - Pi.single w 1 ∈ range (pm τ ℤ - 1) := by
      intro k w
      induction k with
      | zero => simp
      | succ k ih =>
        have : (pm τ ℤ - 1) (Pi.single ((τ ^ (k + 1)) w) (1 : ℤ)) =
            Pi.single ((τ ^ k) w) 1 - Pi.single ((τ ^ (k + 1)) w) 1 := by
          funext x; simp [pm, pow_succ', Pi.single_apply]
        convert sub_mem ih ⟨_, this⟩ using 1; abel
    have : f = -∑ w, f w • (Pi.single (r (p w)) (1 : ℤ) - Pi.single w 1 : W → ℤ) := by
      simp only [smul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_fiberwise (g := p), Finset.sum_eq_zero]
      · funext x; simp [Finset.sum_apply, Pi.single_apply]
      · intro v _
        rw [Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.1 hw).2], ← Finset.sum_smul]
        exact (congrArg (· • _) (hs v)).trans (zero_smul _ _)
    rw [this]
    refine neg_mem (Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ ?_)
    obtain ⟨k, hk⟩ := (ho w (r (p w))).1 (hr _).symm
    rw [← hk]; exact k1 k w
  have H0 : h0 (pm τ ℤ) n = ∏ v, e v := by
    let j : (V → ℤ) →+ (W → ℤ) := (LinearMap.funLeft ℤ ℤ p).toAddMonoidHom
    have j1 : (ker (pm τ ℤ - 1)).toAddSubgroup = (⊤ : AddSubgroup _).map j := by
      ext f; constructor
      · exact fun hf => ⟨f ∘ r, trivial, funext fun w => inv f hf _ _ (hr _)⟩
      · rintro ⟨g, -, rfl⟩
        exact funext fun w => sub_eq_zero.2 (congrArg g ((ho w _).2 ⟨1, rfl⟩).symm)
    have j2 : (range (CyclicNormEndomorphism (pm τ ℤ) n)).toAddSubgroup.comap j =
        AddSubgroup.pi Set.univ fun v => AddSubgroup.zmultiples (e v : ℤ) := by
      ext g; constructor
      · rintro ⟨f, hf⟩ v -
        have := (hN f (r v)).symm.trans (congrFun hf (r v))
        exact Int.mem_zmultiples_iff.2 ⟨σ f v, by simpa [j, hr] using this.symm⟩
      · intro hg
        choose c hc using fun v => Int.mem_zmultiples_iff.1 (hg v trivial)
        refine ⟨fun w => if w = r (p w) then c (p w) else 0, funext fun w => ?_⟩
        rw [hN, show j g w = g (p w) from rfl, hc]
        congr 1
        rw [show σ _ (p w) = ∑ w with _, _ from rfl, Finset.sum_eq_single (r (p w))]
        · simp [hr]
        · intro b hb hb'
          rw [if_neg]; rwa [(Finset.mem_filter.1 hb).2]
        · simp [hr]
    rw [h0, j1, ← AddSubgroup.relIndex_comap, j2, AddSubgroup.relIndex_top_right, AddSubgroup.index_pi]
    simp
  rw [hq, H0, H1]; simp
end I
end IdelicClassFields
end
end
section
open scoped NumberField
open NumberField
noncomputable section
namespace IdelicClassFields
namespace I
open LinearMap
variable {M : Type} [AddCommGroup M] {s : Module.End ℤ M} {n : ℕ}
lemma herbrandQuotient_lattice (H : T.HerbrandMultiplicativity) [Module.Finite ℤ M] {W : Type} [Fintype W] (τ : Equiv.Perm W) (hs : s ^ n = 1)
    (hτ : τ ^ n = 1) (hn : n ≠ 0) (l : M →ₗ[ℤ] W → ℝ) (hl : ∀ x w, l (s x) w = l x (τ w))
    (h0 : ∀ x, ∑ w, l x w = 0) (hu : ∀ w₁, ∃ u, ∀ w, w ≠ w₁ → l u w < 0)
    (hr : Module.finrank ℤ M + 1 = Fintype.card W) : hq s n * n = hq (pm τ ℤ) n := by
  classical
  choose u hu using hu
  let y : W → M := fun w => ∑ i ∈ Finset.range n, (s ^ i) (u ((τ ^ i) w))
  have hy : ∀ w, s (y (τ w)) = y w := fun w => by
    have := (Finset.sum_range_succ (fun i => (s ^ i) (u ((τ ^ i) w))) n).symm.trans (Finset.sum_range_succ' _ n)
    rw [hs, hτ, pow_zero, pow_zero, add_left_inj] at this
    simp only [y, map_sum]
    rw [this]
    exact Finset.sum_congr rfl fun i _ => by rw [pow_succ' s, pow_succ τ]; rfl
  have hneg : ∀ w w', w' ≠ w → l (y w) w' < 0 := fun w w' h => by
    simp only [y, map_sum, Finset.sum_apply]
    refine Finset.sum_neg (fun i _ => ?_) (Finset.nonempty_range_iff.2 hn)
    rw [eq_pow (s' := pm τ ℝ) (fun x => funext (hl x)), permutationModule_pow_apply]
    exact hu _ _ ((τ ^ i).injective.ne h)
  obtain ⟨ε, e0, he⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ w w', w' ≠ w → l (y w) w' + ε < 0 := by
    have : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ w w', w' ≠ w → l (y w) w' + ε < 0 := by
      simp only [Filter.eventually_all]
      intro w w' h
      refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      filter_upwards [Iio_mem_nhds (neg_pos.2 (hneg w w' h))] with ε hε
      linarith [Set.mem_Iio.1 hε]
    obtain ⟨ε, a, b⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨ε, b, a⟩
  let φ : (W → ℤ) →ₗ[ℤ] M × (Unit → ℤ) := Fintype.linearCombination ℤ fun w => (y w, 1)
  have hφ : Function.Injective φ := by
    refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
    have c1 : ∑ w, c w • y w = 0 := by simpa [φ, Fintype.linearCombination_apply, Prod.fst_sum] using congrArg Prod.fst hc
    have c2 : ∑ w, c w = 0 := by
      simpa [φ, Fintype.linearCombination_apply, Prod.snd_sum] using congrFun (congrArg Prod.snd hc) ()
    let A : Matrix W W ℝ := Matrix.of fun w' w => l (y w) w' + ε
    have hA : A.det ≠ 0 := Matrix.det_ne_zero_of_sum_col_pos (fun i j h => he j i h) fun j => by
      simp only [A, Matrix.of_apply, Finset.sum_add_distrib, h0, zero_add]
      exact Finset.sum_pos (fun _ _ => e0) ⟨j, Finset.mem_univ _⟩
    have : A.mulVec (fun w => (c w : ℝ)) = 0 := funext fun w' => by
      have d1 := congrFun (congrArg l c1) w'
      have d2 := congrArg (Int.cast : ℤ → ℝ) c2
      simp only [map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply] at d1
      simp only [zsmul_eq_mul, map_zero, Pi.zero_apply] at d1
      push_cast at d2
      simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, d2,
        mul_zero, add_zero, Pi.zero_apply]
      simpa only [mul_comm] using d1
    funext w
    simpa using congrFun (Matrix.eq_zero_of_mulVec_eq_zero hA this) w
  have : Finite ((M × (Unit → ℤ)) ⧸ range φ) := by
    refine Module.finite_of_fg_torsion _ (Module.finrank_eq_zero_iff_isTorsion.1 ?_)
    have a := (range φ).finrank_quotient_add_finrank
    have b := (range (LinearMap.inl ℤ M (Unit → ℤ))).finrank_quotient_add_finrank
    rw [finrank_range_of_inj hφ, Module.finrank_fintype_fun_eq_card] at a
    rw [finrank_range_of_inj inl_injective, range_inl,
      (quotKerEquivOfSurjective _ snd_surjective).finrank_eq, Module.finrank_fintype_fun_eq_card,
      Fintype.card_unit] at b
    omega
  let t : Module.End ℤ (M × (Unit → ℤ)) := s.prodMap (pm 1 ℤ)
  have ht : t ^ n = 1 := by
    refine LinearMap.ext fun x => Prod.ext ?_ ?_
    · rw [show ((t ^ n) x).1 = _ from eq_pow (φ := fst ℤ _ _) (s' := s) (fun _ => rfl) n x, hs]; rfl
    · rw [show ((t ^ n) x).2 = _ from eq_pow (φ := snd ℤ _ _) (s' := pm 1 ℤ) (fun _ => rfl) n x,
        pm_one (one_pow n)]; rfl
  rw [cyclicHerbrandQuotient_eq_of_injective (s := t) H φ hφ ht]
  · have hZ : hq (pm (1 : Equiv.Perm Unit) ℤ) n = n := by
      rw [herbrandQuotient_permutationModule 1 (one_pow n) _root_.id (fun _ => ⟨_, rfl⟩) (fun _ => n) (by simp) (by simp) hn]; simp
    obtain ⟨a, -, b, -⟩ := herbrand_quotient_exact_properties (s' := s) (s'' := pm 1 ℤ) H (inl ℤ M (Unit → ℤ)) (snd ℤ _ _) inl_injective
      snd_surjective (range_inl _ _ _) ht (fun _ => by simp [t]) fun _ => rfl
    rw [hZ] at a b
    have z : (n : ℚ) ≠ 0 := by exact_mod_cast hn
    by_cases e : hq s n = 0
    · rw [e, zero_mul]; by_contra x; exact b (Ne.symm x) z e
    · rw [a e z]
  · intro c
    simp only [φ, Fintype.linearCombination_apply, map_sum, map_zsmul]
    refine Fintype.sum_equiv τ _ _ fun w => ?_
    rw [show t (y (τ w), 1) = (s (y (τ w)), 1) from rfl, hy]; rfl
variable {L : Type} [Field L] [NumberField L]
def pI (σ : L ≃+* L) : Equiv.Perm (InfinitePlace L) where
  toFun w := w.comap σ.toRingHom
  invFun w := w.comap σ.symm.toRingHom
  left_inv w := by ext x; simp
  right_inv w := by ext x; simp
omit [NumberField L] in
lemma infinitePlacePerm_pow_apply (σ : RingAut L) (k : ℕ) (w x) : ((pI σ ^ k) w) x = w ((σ ^ k) x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ]; exact ih _
omit [NumberField L] in
lemma infinitePlacePerm_pow_eq_one {σ : RingAut L} (h : σ ^ n = 1) : pI σ ^ n = 1 :=
  Equiv.ext fun w => InfinitePlace.ext _ _ fun x => by rw [infinitePlacePerm_pow_apply, h]; rfl
def sO (σ : L ≃+* L) : Module.End ℤ (Additive (𝓞 L)ˣ) :=
  (MonoidHom.toAdditive (Units.map (RingOfIntegers.mapRingHom σ.toRingHom).toMonoidHom)).toIntLinearMap
lemma herbrandQuotient_units (H : T.HerbrandMultiplicativity) (σ : RingAut L) (h : σ ^ n = 1) (hn : n ≠ 0) (hs : sO σ ^ n = 1) :
    hq (sO σ) n * n = hq (pm (pI σ) ℤ) n := by
  let l : Additive (𝓞 L)ˣ →+ InfinitePlace L → ℝ := AddMonoidHom.mk'
    (fun x w => w.mult * Real.log (w (x.toMul : L))) fun a b => funext fun w => by
      simp [Real.log_mul (Units.pos_at_place _ _).ne' (Units.pos_at_place _ _).ne', mul_add]
  refine herbrandQuotient_lattice H _ hs (infinitePlacePerm_pow_eq_one h) hn l.toIntLinearMap (fun x w => ?_) (fun x => Units.sum_mult_mul_log _)
    (fun w => ?_) ?_
  · have : (pI σ w).mult = w.mult := by
      classical
      unfold InfinitePlace.mult
      exact if_congr (InfinitePlace.isReal_comap_iff σ) rfl rfl
    change (w.mult : ℝ) * _ = (pI σ w).mult * _
    rw [this]; rfl
  · obtain ⟨u, hu⟩ := Units.dirichletUnitTheorem.exists_unit L w
    exact ⟨Additive.ofMul u, fun w' h => mul_neg_of_pos_of_neg (Nat.cast_pos.2 InfinitePlace.mult_pos) (hu w' h)⟩
  · rw [Units.finrank_eq, Units.rank, Nat.sub_add_cancel Fintype.card_pos]
end I
end IdelicClassFields
end
end
section
open scoped NumberField Classical
open NumberField IsDedekindDomain WeilGroupLocal WeilGroupLocal.F WithZero TB9
noncomputable section
namespace IdelicClassFields
namespace I
open LinearMap
variable {L : Type} [Field L] [NumberField L] {n : ℕ}
def og (w : Pl L) (u : Lˣ) : ℤ := od (evI w (principalIdele₃ L u))
lemma globalOrd_mul (w : Pl L) (a b : Lˣ) : og w (a * b) = og w a + og w b := by simp [og, localOrd_mul]
lemma globalOrd_zpow (w : Pl L) (a : Lˣ) (k : ℤ) : og w (a ^ k) = k * og w a := by simp [og, localOrd_zpow]
lemma globalOrd_prod (w : Pl L) {I : Type} (s : Finset I) (f : I → Lˣ) : og w (∏ i ∈ s, f i) = ∑ i ∈ s, og w (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using globalOrd_zpow w 1 0
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, globalOrd_mul, ih]
lemma globalOrd_eq_iff {w : Pl L} {u : Lˣ} {k : ℤ} : og w u = k ↔ w.valuation L u = exp (-k) := by
  rw [og, localOrd_eq_iff, ← val_alg]; rfl
lemma valuation_eq_exp_neg_globalOrd (w : Pl L) (u : Lˣ) : w.valuation L u = exp (-og w u) := globalOrd_eq_iff.1 rfl
lemma mem_unit {T : Set (Pl L)} {u : Lˣ} : u ∈ T.unit L ↔ ∀ w ∉ T, og w u = 0 := by
  simp only [globalOrd_eq_iff]; rfl
lemma exists_globalOrd_eq_of_isPrincipal (w : Pl L) (k : ℕ) (I : Ideal (𝓞 L)) (hI : I ≠ 0) (h : (w.asIdeal ^ k * I).IsPrincipal) :
    ∃ u : Lˣ, ∀ v : Pl L, ¬ v.asIdeal ∣ I → og v u = if v = w then (k : ℤ) else 0 := by
  obtain ⟨a, ha⟩ := h
  have h0 : w.asIdeal ^ k * I ≠ 0 := mul_ne_zero (pow_ne_zero _ w.ne_bot) hI
  have a0 : a ≠ 0 := by rintro rfl; exact h0 (by simpa using ha)
  refine ⟨Units.mk0 (a : L) (by simpa using a0), fun v hv => globalOrd_eq_iff.2 ?_⟩
  have : v.valuation L (a : L) = v.intValuation a := v.valuation_of_algebraMap a
  rw [Units.val_mk0, this, v.intValuation_if_neg a0, show Ideal.span {a} = _ from ha.symm, ← Associates.mk_mul_mk,
    Associates.count_mul (by simpa using pow_ne_zero k w.ne_bot) (by simpa using hI) v.associates_irreducible,
    not_not.1 (mt (Associates.count_ne_zero_iff_dvd hI v.irreducible).1 hv), Associates.mk_pow,
    Associates.count_pow (by simpa using w.ne_bot) v.associates_irreducible]
  split_ifs with e
  · rw [e, Associates.count_self w.associates_irreducible]; simp
  · rw [Associates.count_eq_zero_of_ne v.associates_irreducible w.associates_irreducible]
    · simp
    · exact fun x => e (HeightOneSpectrum.ext (associated_iff_eq.1 (Associates.mk_eq_mk_iff_associated.1 x)))
lemma exists_globalOrd_eq_ite : ∃ h : ℕ, h ≠ 0 ∧ ∀ w : Pl L, ∃ u : Lˣ, ∀ v, og v u = if v = w then (h : ℤ) else 0 := by
  refine ⟨Fintype.card (ClassGroup (𝓞 L)), Fintype.card_ne_zero, fun w => ?_⟩
  obtain ⟨u, hu⟩ := exists_globalOrd_eq_of_isPrincipal w (Fintype.card (ClassGroup (𝓞 L))) 1 one_ne_zero (by
    have := pow_card_eq_one (x := ClassGroup.mk0 ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩)
    rw [← map_pow] at this
    rw [mul_one]; exact (ClassGroup.mk0_eq_one_iff _).1 this)
  exact ⟨u, fun v => hu v fun x => v.irreducible.not_isUnit (isUnit_of_dvd_one x)⟩
def Big (T : Set (Pl L)) : Prop := ∀ w ∉ T, ∃ u : Lˣ, ∀ v ∉ T, og v u = if v = w then 1 else 0
lemma Big.mono {T T' : Set (Pl L)} (h : Big T) (l : T ⊆ T') : Big T' := fun w hw =>
  (h w (mt (@l w) hw)).imp fun _ hu v hv => hu v (mt (@l v) hv)
lemma exists_big (L : Type) [Field L] [NumberField L] : ∃ T : Set (Pl L), T.Finite ∧ Big T := by
  choose I hI using ClassGroup.mk0_surjective (R := 𝓞 L)
  refine ⟨⋃ c, {v | v.asIdeal ∣ (I c).1}, Set.finite_iUnion fun c =>
    Ideal.finite_factors (nonZeroDivisors.ne_zero (I c).2), fun w _ => ?_⟩
  let p : nonZeroDivisors (Ideal (𝓞 L)) := ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩
  obtain ⟨u, hu⟩ := exists_globalOrd_eq_of_isPrincipal w 1 _ (nonZeroDivisors.ne_zero (I (ClassGroup.mk0 p)⁻¹).2) (by
    have : ClassGroup.mk0 (p * I (ClassGroup.mk0 p)⁻¹) = 1 := by rw [map_mul, hI, mul_inv_cancel]
    rw [pow_one]; exact (ClassGroup.mk0_eq_one_iff _).1 this)
  exact ⟨u, fun v hv => by simpa using hu v fun x => hv (Set.mem_iUnion.2 ⟨_, x⟩)⟩
lemma Big.div {T : Set (Pl L)} (h : Big T) (d : Pl L → ℤ) (hd : ∀ᶠ v in Filter.cofinite, d v = 0) :
    ∃ u : Lˣ, ∀ v ∉ T, og v u = d v := by
  choose! π hπ using h
  have hf := Filter.eventually_cofinite.1 hd
  refine ⟨∏ w ∈ hf.toFinset with w ∉ T, π w ^ d w, fun v hv => ?_⟩
  rw [globalOrd_prod, Finset.sum_congr rfl fun w hw => by rw [globalOrd_zpow, hπ w (Finset.mem_filter.1 hw).2 v hv]]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  split_ifs with e
  · rfl
  · by_contra x; exact e (by simpa [hv] using Ne.symm x)
lemma eventually_globalOrd_eq_zero (u : Lˣ) : ∀ᶠ v in Filter.cofinite, og v u = 0 := (val_one_ae u.ne_zero).mono fun _ h => globalOrd_eq_iff.2 h
def cmp (σ : L ≃+* L) (w : Pl L) : Pl L :=
  w.comap (RingOfIntegers.mapRingHom σ.toRingHom) (RingOfIntegers.mapRingEquiv σ).surjective
lemma val_cmp (σ : L ≃+* L) (w : Pl L) (a : L) : (cmp σ w).valuation L a = w.valuation L (σ a) := by
  obtain ⟨e, -, he⟩ := Ov.val (c := σ.toRingHom) (v := cmp σ w) (w := w) rfl
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer L
  have h1 := he (σ.symm π)
  have p0 : σ.symm π ≠ 0 := by rintro z; rw [(map_eq_zero _).1 z] at hπ; simp at hπ; exact exp_ne_zero hπ.symm
  have h2 := valuation_eq_exp_neg_globalOrd (cmp σ w) (Units.mk0 _ p0)
  rw [Units.val_mk0] at h2
  simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply] at h1
  rw [hπ, h2, ← WithZero.exp_nsmul, exp_inj, nsmul_eq_mul, mul_neg, neg_inj] at h1
  have : e = 1 := by exact_mod_cast Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg e) h1.symm
  simpa [this] using (he a).symm
lemma place_ext_valuation {v w : Pl L} (h : ∀ a, v.valuation L a = w.valuation L a) : v = w :=
  HeightOneSpectrum.eq_of_valuation_isEquiv_valuation (K := L) (by rw [Valuation.ext h])
def pF (σ : L ≃+* L) : Equiv.Perm (Pl L) where
  toFun := cmp σ
  invFun := cmp σ.symm
  left_inv w := place_ext_valuation fun a => by simp [val_cmp]
  right_inv w := place_ext_valuation fun a => by simp [val_cmp]
lemma finitePlacePerm_pow_valuation (σ : RingAut L) (k : ℕ) (w x) : ((pF σ ^ k) w).valuation L x = w.valuation L ((σ ^ k) x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ]; exact (val_cmp _ _ _).trans (ih _)
lemma finitePlacePerm_pow_eq_one {σ : RingAut L} (h : σ ^ n = 1) : pF σ ^ n = 1 :=
  Equiv.ext fun w => place_ext_valuation fun x => by rw [finitePlacePerm_pow_valuation, h]; rfl
lemma globalOrd_finitePlacePerm (σ : L ≃+* L) (w : Pl L) (u : Lˣ) : og (pF σ w) u = og w (Units.map σ.toMonoidHom u) :=
  globalOrd_eq_iff.2 ((val_cmp _ _ _).trans (valuation_eq_exp_neg_globalOrd w (Units.map σ.toMonoidHom u)))
variable {T : Set (Pl L)}
def sU (σ : L ≃+* L) (hT : ∀ w, pF σ w ∈ T ↔ w ∈ T) : Module.End ℤ (Additive (T.unit L)) :=
  (MonoidHom.toAdditive (((Units.map σ.toMonoidHom).comp (T.unit L).subtype).codRestrict _ fun u =>
    mem_unit.2 fun w hw => (globalOrd_finitePlacePerm σ w u).symm.trans (mem_unit.1 u.2 _ (mt (hT w).1 hw)))).toIntLinearMap
def vv (x : Additive (T.unit L)) : L := (x.toMul.1 : Lˣ)
lemma sUnitValue_injective {x y : Additive (T.unit L)} (h : vv x = vv y) : x = y :=
  Additive.toMul.injective (Subtype.ext (Units.ext h))
lemma sUnitValue_action_pow (σ : RingAut L) (hT : ∀ w, pF σ w ∈ T ↔ w ∈ T) (k : ℕ) (x) : vv ((sU σ hT ^ k) x) = (σ ^ k) (vv x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ']; exact congrArg σ ih
lemma sUnitValue_cyclicNormEndomorphism (σ : RingAut L) (hT : ∀ w, pF σ w ∈ T ↔ w ∈ T) (x) :
    vv (CyclicNormEndomorphism (sU σ hT) n x) = ∏ i ∈ Finset.range n, (σ ^ i) (vv x) := by
  simp only [← sUnitValue_action_pow σ hT]; simp [CyclicNormEndomorphism, vv]
lemma sUnitValue_action_sub_one (σ : RingAut L) (hT : ∀ w, pF σ w ∈ T ↔ w ∈ T) (x) : vv ((sU σ hT - 1) x) = σ (vv x) / vv x := by
  simp [vv, sU]
lemma val_O (u : (𝓞 L)ˣ) (w : Pl L) : og w (Units.map (algebraMap (𝓞 L) L).toMonoidHom u) = 0 :=
  globalOrd_eq_iff.2 (w.valuation_eq_one_iff_notMem.2 fun x => w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ x u.isUnit))
def iO (T : Set (Pl L)) : Additive (𝓞 L)ˣ →ₗ[ℤ] Additive (T.unit L) := (MonoidHom.toAdditive
  ((Units.map (algebraMap (𝓞 L) L).toMonoidHom).codRestrict (T.unit L) fun u =>
    mem_unit.2 fun w _ => val_O u w)).toIntLinearMap
lemma sUnitValue_unitInclusion (x) : vv (iO T x) = (x.toMul.1 : L) := rfl
lemma unitInclusion_injective : Function.Injective (iO T) := fun x y e =>
  Additive.toMul.injective (Units.ext (RingOfIntegers.ext (by rw [← sUnitValue_unitInclusion (T := T), e, sUnitValue_unitInclusion])))
def sUnitOrderMap (T : Set (Pl L)) : Additive (T.unit L) →ₗ[ℤ] T → ℤ := (AddMonoidHom.mk'
  (fun (x : Additive (T.unit L)) (w : T) => og w.1 x.toMul.1)
  fun a b => funext fun w => globalOrd_mul w.1 a.toMul.1 b.toMul.1).toIntLinearMap
lemma finite_quotient_range_sUnitOrd [Finite T] : Finite ((T → ℤ) ⧸ range (sUnitOrderMap T)) := by
  obtain ⟨c, c0, hc⟩ := exists_globalOrd_eq_ite (L := L)
  choose u hu using hc
  refine Module.finite_of_fg_torsion _ fun x => ?_
  obtain ⟨x, rfl⟩ := (range (sUnitOrderMap T)).mkQ_surjective x
  refine ⟨⟨c, mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.2 c0)⟩, ?_⟩
  have := Fintype.ofFinite T
  rw [Submonoid.smul_def, ← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, pi_eq_sum_univ x,
    Finset.smul_sum]
  refine Submodule.sum_mem _ fun w _ => ?_
  rw [smul_comm]
  refine Submodule.smul_mem _ _ ⟨Additive.ofMul ⟨u w, mem_unit.2 fun v hv => ?_⟩, funext fun v => (hu w v).trans ?_⟩
  · rw [hu, if_neg]; rintro rfl; exact hv w.2
  · simp [Subtype.ext_iff, eq_comm]
lemma range_unitInclusion_eq_ker_sUnitOrd : range (iO T) = ker (sUnitOrderMap T) := by
  ext x; constructor
  · rintro ⟨y, rfl⟩
    exact funext fun w => val_O _ _
  · intro hx
    have k : ∀ w, og w x.toMul.1 = 0 := fun w => if e : w ∈ T then congrFun hx ⟨w, e⟩ else mem_unit.1 x.toMul.2 w e
    obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one L (vv x) fun w => (globalOrd_eq_iff.1 (k w)).le
    obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one L (vv x)⁻¹ fun w => by
      rw [map_inv₀, vv, globalOrd_eq_iff.1 (k w)]; simp
    have : a * b = 1 := RingOfIntegers.ext (by
      rw [show ((a * b : 𝓞 L) : L) = algebraMap _ L a * algebraMap _ L b from rfl, ha, hb]
      exact mul_inv_cancel₀ (Units.ne_zero _))
    exact ⟨Additive.ofMul (Units.mkOfMulEqOne a b this), sUnitValue_injective ha⟩
lemma herbrandQuotient_sUnits (H : IdelicClassFields.T.HerbrandMultiplicativity) (σ : RingAut L) (h : σ ^ n = 1) (hn : n ≠ 0) [Finite T] (hT : ∀ w, pF σ w ∈ T ↔ w ∈ T)
    (a : hq (pm (pI σ) ℤ) n ≠ 0) (b : hq (pm ((pF σ).subtypePerm hT) ℤ) n ≠ 0) :
    hq (sU σ hT) n * n = hq (pm (pI σ) ℤ) n * hq (pm ((pF σ).subtypePerm hT) ℤ) n := by
  have hs : sU σ hT ^ n = 1 := LinearMap.ext fun x => sUnitValue_injective (by rw [sUnitValue_action_pow, h]; rfl)
  have ei : ∀ x, iO T (sO σ x) = sU σ hT (iO T x) := fun x => sUnitValue_injective rfl
  have hO := herbrandQuotient_units H σ h hn (LinearMap.ext fun x => unitInclusion_injective (T := T) (by rw [eq_pow ei, hs]; rfl))
  have := finite_quotient_range_sUnitOrd (T := T)
  have e : (pF σ).subtypePerm hT ^ n = 1 := by rw [Equiv.Perm.subtypePerm_pow]; exact Equiv.ext fun x => Subtype.ext (congrArg (· x.1) (finitePlacePerm_pow_eq_one h))
  rw [cyclicHerbrandQuotient_mul_of_exact (s'' := pm ((pF σ).subtypePerm hT) ℤ) H (iO T) (sUnitOrderMap T) unitInclusion_injective range_unitInclusion_eq_ker_sUnitOrd hs (pm_one e) ei
    (fun x => funext fun w => (globalOrd_finitePlacePerm σ _ _).symm) (fun z => a (by rw [← hO, z, zero_mul])) b, ← hO]
  ring
lemma idx {G : Type} [Group G] (A B : Subgroup G) (A' B' : Submodule ℤ (Additive (T.unit L))) (j : G →* Lˣ)
    (hj : Function.Injective j) (hA : ∀ u : Lˣ, (∃ a ∈ A, j a = u) ↔ ∃ x ∈ A', vv x = u)
    (hB : ∀ u : Lˣ, (∃ a ∈ B, j a = u) ↔ ∃ x ∈ B', vv x = u) :
    A'.toAddSubgroup.relIndex B'.toAddSubgroup = A.relIndex B := by
  have k : ∀ (A : Subgroup G) (A' : Submodule ℤ (Additive (T.unit L))),
      (∀ u : Lˣ, (∃ a ∈ A, j a = u) ↔ ∃ x ∈ A', vv x = u) →
      (AddSubgroup.toSubgroup' A'.toAddSubgroup).map (T.unit L).subtype = A.map j := fun A A' h =>
    Subgroup.ext fun u => ((h u).trans ⟨fun ⟨x, a, b⟩ => ⟨x.toMul, a, Units.ext b⟩,
      fun ⟨x, a, b⟩ => ⟨Additive.ofMul x, a, congrArg Units.val b⟩⟩).symm
  rw [← Subgroup.relIndex_map_map_of_injective A B hj, ← k A A' hA, ← k B B' hB,
    Subgroup.relIndex_map_map_of_injective _ _ Subtype.val_injective]
  rfl
lemma herbrandQuotient_trivial_perm {W : Type} [Fintype W] {τ : Equiv.Perm W} (h : τ = 1) (hn : n ≠ 0) :
    hq (pm τ ℤ) n = n ^ Fintype.card W := by
  rw [h, herbrandQuotient_permutationModule 1 (one_pow n) _root_.id (fun _ => ⟨_, rfl⟩) (fun _ => n) (by simp)
    (fun v => by rw [Finset.card_eq_one.2 ⟨v, by ext; simp⟩, mul_one]) hn]; simp
end I
end IdelicClassFields
namespace IdelicClassFields
open I
theorem sUnit (H : T.HerbrandMultiplicativity) : T.SUnitPowerIndex := by
  intro k _ S n U hn hμ hU
  obtain rfl : U = (S : Set (Pl k)).unit k := Subgroup.ext hU
  have : NeZero n := ⟨hn.ne'⟩
  have e1 : pF (1 : RingAut k) = 1 := by simpa using finitePlacePerm_pow_eq_one (σ := (1 : RingAut k)) (n := 1) (one_pow 1)
  have e2 : pI (1 : RingAut k) = 1 := by simpa using infinitePlacePerm_pow_eq_one (σ := (1 : RingAut k)) (n := 1) (one_pow 1)
  have hT : ∀ w, pF (1 : RingAut k) w ∈ (S : Set (Pl k)) ↔ w ∈ (S : Set (Pl k)) := by simp [e1]
  have n0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have a := herbrandQuotient_trivial_perm e2 hn.ne'
  have b := herbrandQuotient_trivial_perm (τ := (pF (1 : RingAut k)).subtypePerm hT) (Equiv.ext fun x => Subtype.ext (congrArg (· x.1) e1)) hn.ne'
  have := herbrandQuotient_sUnits H 1 (one_pow n) hn.ne' hT (a ▸ pow_ne_zero _ n0) (b ▸ pow_ne_zero _ n0)
  have hN : ∀ x, vv (CyclicNormEndomorphism (sU (1 : RingAut k) hT) n x) = vv x ^ n := fun x => by simp [sUnitValue_cyclicNormEndomorphism]
  have hD : ∀ x, (sU (1 : RingAut k) hT - 1) x = 0 := fun x => sUnitValue_injective (by
    rw [sUnitValue_action_sub_one]; exact div_self (Units.ne_zero _))
  have H0 : h0 (sU (1 : RingAut k) hT) n = (((S : Set (Pl k)).unit k).map (powMonoidHom n)).relIndex ((S : Set (Pl k)).unit k) := by
    refine idx _ _ _ _ (MonoidHom.id _) Function.injective_id (fun u => ⟨?_, ?_⟩) fun u => ⟨?_, ?_⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨_, ⟨Additive.ofMul ⟨x, hx⟩, rfl⟩, (hN _).trans (by simp [vv])⟩
    · rintro ⟨_, ⟨x, rfl⟩, e⟩; exact ⟨_, ⟨_, x.toMul.2, rfl⟩, Units.ext (by rw [← e, hN]; simp [vv])⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨Additive.ofMul ⟨x, hx⟩, hD _, rfl⟩
    · rintro ⟨x, -, e⟩; exact ⟨_, x.toMul.2, Units.ext e⟩
  have H1 : h1 (sU (1 : RingAut k) hT) n = n := by
    obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb n
    have hz' : IsPrimitiveRoot (⟨z, hμ z hz.pow_eq_one⟩ : k) n := IsPrimitiveRoot.coe_submonoidClass_iff.1 hz
    refine (idx ⊥ (rootsOfUnity n k) _ _ (MonoidHom.id _) Function.injective_id (fun u => ⟨?_, ?_⟩) fun u => ⟨?_, ?_⟩).trans
      ((Subgroup.relIndex_bot_left _).trans hz'.card_rootsOfUnity)
    · rintro ⟨_, rfl, rfl⟩; exact ⟨0, zero_mem _, rfl⟩
    · rintro ⟨_, ⟨x, rfl⟩, e⟩; exact ⟨1, rfl, Units.ext (by rw [← e, hD]; rfl)⟩
    · rintro ⟨x, hx, rfl⟩
      have hx' : x ^ n = 1 := hx
      refine ⟨Additive.ofMul ⟨x, mem_unit.2 fun w _ => ?_⟩, sUnitValue_injective ((hN _).trans (congrArg Units.val hx')), rfl⟩
      have := globalOrd_zpow w x n
      rw [zpow_natCast, hx', show og w 1 = 0 by simpa using globalOrd_zpow w 1 0] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (Nat.cast_ne_zero.2 hn.ne')
    · rintro ⟨x, hx, e⟩
      refine ⟨u, Units.ext ?_, rfl⟩
      rw [Units.val_pow_eq_pow_val, ← e, ← hN, show CyclicNormEndomorphism _ n x = 0 from hx]; rfl
  rw [a, b, hq, H0, H1, div_mul_cancel₀ _ n0] at this
  simp only [Finset.coe_sort_coe, Fintype.card_coe] at this
  rw [pow_add, mul_comm]
  exact_mod_cast this
end IdelicClassFields
end
end
section
open scoped NumberField Classical Topology
open IsDedekindDomain NumberField Filter Finset
noncomputable section
namespace IdelicClassFields
namespace H
section euler
variable {P : Type} {z : P → ℂ}
def mon (z : P → ℂ) (e : P →₀ ℕ) : ℂ := e.prod fun p k => z p ^ k
lemma mon_sum (h1 : ∀ p, ‖z p‖ ≤ 1 / 2) (hs : Summable fun p => ‖z p‖) : Summable fun e => ‖mon z e‖ :=
  (S10.summable_finsupp_prod _ (fun _ => norm_nonneg _) h1 hs).congr fun e => by
    simp [mon, Finsupp.prod]
def truncatedMonomial (z : P → ℂ) (F : Finset P) (e : P →₀ ℕ) : ℂ := if e.support ⊆ F then mon z e else 0
lemma norm_truncatedMonomial_le (F e) : ‖truncatedMonomial z F e‖ ≤ ‖mon z e‖ := by unfold truncatedMonomial; split_ifs <;> simp
lemma prod_one_sub_mul_tsum_truncatedMonomial (hs : Summable fun e => ‖mon z e‖) (F : Finset P) :
    (∏ p ∈ F, (1 - z p)) * ∑' e, truncatedMonomial z F e = 1 := by
  have S : ∀ F, Summable (truncatedMonomial z F) := fun F => hs.of_norm_bounded (norm_truncatedMonomial_le F)
  induction F using Finset.induction_on with
  | empty =>
    rw [tsum_eq_single 0 fun e he => by simp [truncatedMonomial, he]]; simp [truncatedMonomial, mon]
  | insert p F hp ih =>
    have inj : Function.Injective fun e : P →₀ ℕ => e + Finsupp.single p 1 := add_left_injective _
    have key : ∑' e, (truncatedMonomial z (insert p F) e - truncatedMonomial z F e) = z p * ∑' e, truncatedMonomial z (insert p F) e := by
      rw [← inj.tsum_eq, ← tsum_mul_left]
      · refine tsum_congr fun e => ?_
        have h1 : ¬ (e + Finsupp.single p 1).support ⊆ F := fun h => hp (h (by simp))
        have h2 : (e + Finsupp.single p 1).support ⊆ insert p F ↔ e.support ⊆ insert p F := by
          simp only [subset_iff, Finsupp.mem_support_iff, mem_insert, Finsupp.add_apply]
          refine forall_congr' fun a => ?_
          by_cases h : a = p <;> simp [h, eq_comm]
        simp only [truncatedMonomial, h1, h2, if_false, sub_zero]
        split_ifs
        · rw [mon, Finsupp.prod_add_index' (by simp) (by simp [pow_add])]; simp [mon, mul_comm]
        · simp
      · intro e he
        by_cases h : e p = 0
        · refine absurd ?_ he
          have : e.support ⊆ insert p F ↔ e.support ⊆ F := subset_insert_iff_of_notMem (by simpa using h)
          simp [truncatedMonomial, this]
        · refine ⟨e - Finsupp.single p 1, ?_⟩
          ext a
          by_cases h' : a = p
          · subst h'; simp; omega
          · simp [Finsupp.single_eq_of_ne h']
    rw [(S _).tsum_sub (S _)] at key
    rw [prod_insert hp]; linear_combination (∏ p ∈ F, (1 - z p)) * key + ih
lemma euler (h1 : ∀ p, ‖z p‖ ≤ 1 / 2) (hs : Summable fun p => ‖z p‖)
    (hl : Summable fun x : P × ℕ => z x.1 ^ (x.2 + 1) / (x.2 + 1)) :
    Complex.exp (∑' x : P × ℕ, z x.1 ^ (x.2 + 1) / (x.2 + 1)) = ∑' e, mon z e := by
  have hm := mon_sum h1 hs
  have lt : ∀ p, ‖z p‖ < 1 := fun p => (h1 p).trans_lt (by norm_num)
  have ne : ∀ p, 1 - z p ≠ 0 := fun p e => by have := lt p; rw [← sub_eq_zero.1 e] at this; simp at this
  have a : ∀ p, HasSum (fun n : ℕ => z p ^ (n + 1) / (n + 1)) (-Complex.log (1 - z p)) := fun p => by
    have := (hasSum_nat_add_iff' 1).2 (Complex.hasSum_taylorSeries_neg_log (lt p))
    simpa using this
  have b := (hl.hasSum.prod_fiberwise a).cexp
  refine tendsto_nhds_unique b ?_
  have c := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := truncatedMonomial z) (g := mon z) hm
    (fun e => tendsto_const_nhds.congr' ((eventually_ge_atTop e.support).mono fun F h => (if_pos h).symm))
    (Eventually.of_forall norm_truncatedMonomial_le)
  refine c.congr fun F => ?_
  simp only [Function.comp, Complex.exp_neg, Complex.exp_log (ne _), prod_inv_distrib]
  exact eq_inv_of_mul_eq_one_right (prod_one_sub_mul_tsum_truncatedMonomial hm F)
def intExponentMonomial (z : P → ℂ) (e : P →₀ ℤ) : ℂ := e.prod fun p k => if 0 ≤ k then z p ^ k.toNat else 0
lemma hasSum_intExponentMonomial (hs : Summable fun e => ‖mon z e‖) : HasSum (intExponentMonomial z) (∑' e, mon z e) := by
  have inj : Function.Injective fun e : P →₀ ℕ => e.mapRange (Nat.cast : ℕ → ℤ) rfl :=
    Finsupp.mapRange_injective _ _ Nat.cast_injective
  refine (inj.hasSum_iff fun e he => ?_).1 (hs.of_norm.hasSum.congr_fun fun e => ?_)
  · by_contra h
    refine he ⟨e.mapRange Int.toNat rfl, ?_⟩
    ext p
    by_cases hp : p ∈ e.support
    · have := prod_ne_zero_iff.1 h p hp
      simp only [Finsupp.mapRange_apply]
      exact Int.toNat_of_nonneg (by_contra fun l => this (if_neg l))
    · simp [Finsupp.notMem_support_iff.1 hp]
  · simp only [Function.comp, intExponentMonomial]
    rw [Finsupp.prod_mapRange_index (by simp)]; simp [mon]
end euler
variable {K : Type} [Field K] [NumberField K]
lemma q_two (v : Pl K) : (2 : ℝ) ≤ Ideal.absNorm v.asIdeal := by exact_mod_cast S10.two_le_norm K v
def eulerTerm₂ (c : Pl K → ℂ) (s : ℂ) (v : Pl K) : ℂ := c v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)
variable {c : Pl K → ℂ} {s : ℂ}
lemma norm_eulerTerm_le_absNorm_rpow (hc : ∀ v, ‖c v‖ ≤ 1) (v) : ‖eulerTerm₂ c s v‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) := by
  have := q_two v
  rw [eulerTerm₂, norm_mul, Complex.norm_natCast_cpow_of_pos (two_pos.trans_le (S10.two_le_norm K v))]
  exact mul_le_of_le_one_left (by positivity) (hc v)
lemma norm_eulerTerm_le_half (hc : ∀ v, ‖c v‖ ≤ 1) (hs : 1 < s.re) (v) : ‖eulerTerm₂ c s v‖ ≤ 1 / 2 := by
  have := q_two v
  refine (norm_eulerTerm_le_absNorm_rpow hc v).trans ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : -s.re ≤ -1)).trans ?_)
  rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ two_pos this
lemma summable_norm_eulerTerm (hc : ∀ v, ‖c v‖ ≤ 1) (hs : 1 < s.re) : Summable fun v => ‖eulerTerm₂ c s v‖ :=
  ((S10.ideal_summable K hs).comp_injective (i := fun v : Pl K => v.asIdeal)
    fun _ _ h => HeightOneSpectrum.ext h).of_nonneg_of_le (fun _ => norm_nonneg _) (norm_eulerTerm_le_absNorm_rpow hc)
lemma lt_eq (x) : lt c s x = eulerTerm₂ c s x.1 ^ (x.2 + 1) / (x.2 + 1) := by
  rw [lt, eulerTerm₂, mul_pow, ← Complex.cpow_nat_mul]; congr 3; push_cast; ring
end H
end IdelicClassFields
namespace IdelicClassFields
theorem sumL : T.DirichletSeriesSummable := fun K _ _ c s hc hs => by
  refine ((H.summable_norm_eulerTerm hc hs).mul_of_nonneg summable_geometric_two (fun _ => norm_nonneg _)
    fun _ => by positivity).of_nonneg_of_le (fun _ => norm_nonneg _) fun x => ?_
  rw [H.lt_eq, norm_div, norm_pow, pow_succ']
  refine (div_le_self (by positivity) ?_).trans (by gcongr; exact H.norm_eulerTerm_le_half hc hs _)
  rw [← Nat.cast_succ, Complex.norm_natCast]; simp
lemma H.hasSum_intExponentMonomial_LFunction {K : Type} [Field K] [NumberField K] {c : Pl K → ℂ} {s : ℂ} (hc : ∀ v, ‖c v‖ ≤ 1) (hs : 1 < s.re) :
    HasSum (H.intExponentMonomial (H.eulerTerm₂ c s)) (LFunctionOfCoefficients c s) := by
  have := (sumL K c s hc hs).of_norm
  rw [funext H.lt_eq] at this
  rw [LFunctionOfCoefficients, funext H.lt_eq, H.euler (H.norm_eulerTerm_le_half hc hs) (H.summable_norm_eulerTerm hc hs) this]
  exact H.hasSum_intExponentMonomial (H.mon_sum (H.norm_eulerTerm_le_half hc hs) (H.summable_norm_eulerTerm hc hs))
end IdelicClassFields
end
end
section
namespace WeilGroupLocal
theorem classFieldTheory_of_rec_of_existence (lr : LocRec) (le : LocEx) (gr : GlobRec) (ge : GlobEx) : ClassFieldTheoryStatements :=
  ⟨lr, le, locNorm' lr, gr, ge⟩
end WeilGroupLocal
end
section
open scoped NumberField Pointwise Classical
open IsDedekindDomain TB9
namespace WeilGroupLocal
namespace B
section
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}
lemma v_one {x : K} (h : v (x - 1) < 1) : v x = 1 := by simpa using v.map_one_add_of_lt h
lemma v_mul {x y : K} (h : v (x - 1) < 1) (h' : v (y - 1) < 1) : v (x * y - 1) < 1 := by
  rw [show x * y - 1 = x * (y - 1) + (x - 1) by ring]
  exact v.map_add_lt (by rwa [map_mul, v_one h, one_mul]) h
lemma v_pow {x : K} (h : v (x - 1) < 1) (n : ℕ) : v (x ^ n - 1) < 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact v_mul ih h
lemma v_inv {x : K} (h : v (x - 1) < 1) : v (x⁻¹ - 1) < 1 := by
  have h1 := v_one h
  have : x ≠ 0 := by rintro rfl; simp at h1
  rw [show x⁻¹ - 1 = -(x - 1) * x⁻¹ by field_simp; ring, map_mul, map_inv₀, h1, v.map_neg]
  simpa using h
lemma v_root {x : K} (h : v (x - 1) < 1) {n : ℕ} (hn : v n = 1) (e : x ^ n = 1) : x = 1 := by
  by_contra h1
  have h2 := geom_sum_mul x n
  rw [e, sub_self, mul_eq_zero, or_iff_left (sub_ne_zero.2 h1)] at h2
  have h3 : v (∑ i ∈ Finset.range n, (x ^ i - 1)) < 1 :=
    v.map_sum_lt one_ne_zero fun i _ => v_pow h i
  rw [Finset.sum_sub_distrib, h2] at h3
  simp [hn] at h3
end
attribute [local instance] Ideal.Quotient.field in
lemma unit_pow {k : Fld} [NumberField k] (t : HeightOneSpectrum (𝓞 k)) : ∃ e : ℕ, 0 < e ∧
    ∀ w : k, t.valuation k w = 1 → t.valuation k (w ^ e - 1) < 1 := by
  have := t.isMaximal
  have : Finite (𝓞 k ⧸ t.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ t.ne_bot
  let _ := Fintype.ofFinite (𝓞 k ⧸ t.asIdeal)
  have h : ∀ a : 𝓞 k, t.valuation k (a : k) = 1 →
      t.valuation k ((a : k) ^ (Fintype.card (𝓞 k ⧸ t.asIdeal) - 1) - 1) < 1 := fun a ha => by
    have h1 := (t.valuation_eq_one_iff_notMem (K := k)).1 ha
    have h2 := FiniteField.pow_card_sub_one_eq_one (Ideal.Quotient.mk t.asIdeal a)
      (mt Ideal.Quotient.eq_zero_iff_mem.1 h1)
    rw [← map_pow, ← map_one (Ideal.Quotient.mk t.asIdeal), Ideal.Quotient.eq,
      ← t.valuation_lt_one_iff_mem (K := k)] at h2
    simpa using h2
  refine ⟨_, Nat.sub_pos_of_lt (Fintype.one_lt_card (α := 𝓞 k ⧸ t.asIdeal)), fun w hw => ?_⟩
  obtain ⟨a, b, hab⟩ := t.exists_primeCompl_mul_eq_of_integer (K := k) _ hw.le
  have hb := (t.valuation_eq_one_iff_notMem (K := k)).2 b.2
  change w * ((b : 𝓞 k) : k) = (a : k) at hab
  change t.valuation k ((b : 𝓞 k) : k) = 1 at hb
  have ha : t.valuation k (a : k) = 1 := by rw [← hab, map_mul, hw, hb, mul_one]
  have hb0 : ((b : 𝓞 k) : k) ≠ 0 := fun e => by simp [e] at hb
  rw [(eq_mul_inv_iff_mul_eq₀ hb0).2 hab, mul_pow, inv_pow]
  exact v_mul (h a ha) (v_inv (h b hb))
end B
end WeilGroupLocal
namespace WeilGroupLocal
open B
theorem chevalley (hC : Chebotarev) : Chevalley := by
  intro k _ S B n hn
  let W := NumberField.Units.torsionOrder k
  have hW : W ≠ 0 := NumberField.Units.torsionOrder_ne_zero k
  obtain ⟨B', hB, -, hB'⟩ := exists_B B hW
  obtain ⟨Q, hQ, hQB, -⟩ := exists_t hC (le_refl k) B' hB 0
  obtain ⟨e, he, hE⟩ := unit_pow (placeUnderMaximalIdeal₂ k Q)
  have hm : 0 < n * e * W := by positivity
  have : NeZero (n * e * W) := ⟨hm.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (n * e * W)
  obtain ⟨T, h1, h2⟩ := exists_T hC k S B hm hζ
  refine ⟨insert (placeUnderMaximalIdeal₂ k Q) T, Finset.disjoint_insert_left.2 ⟨(hB' Q hQB).1, h1⟩, fun u hu hT => ?_⟩
  obtain ⟨y, hy, hf⟩ := h2 u (fun v hv => by simp [ord, hu v hv]) fun t ht =>
    ⟨1, by simpa using v_inv (hT t (Finset.mem_insert_of_mem ht))⟩
  obtain ⟨d, j, ej, hj, w, hw⟩ := sah_exists_pow_eq_pow_of_radical_fixed hm hζ u hy hf
  have hd : d ≠ 0 := by rintro rfl; omega
  have : NeZero d := ⟨hd⟩
  have hp : IsPrimitiveRoot (⟨ζ ^ j, hj⟩ : k) d :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap k Qb) (hζ.pow hm (by rw [ej, mul_comm]))
      (algebraMap k Qb).injective
  obtain ⟨s, hs⟩ : d ∣ W := NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot hp
  have h3 : u ^ W = ((w ^ s) ^ (e * n)) ^ W := by
    conv_lhs => rw [hs, pow_mul, hw]
    simp only [← pow_mul]; congr 1; ring
  generalize w ^ s = x at h3
  have h0 := hT _ (Finset.mem_insert_self _ _)
  have hv : ∀ v : HeightOneSpectrum (𝓞 k), v.valuation k (u : k) = 1 → v.valuation k (x : k) = 1 :=
    fun v h => by
      have := congrArg (fun z : kˣ => v.valuation k (z : k)) h3
      simp only [Units.val_pow_eq_pow_val, map_pow, h, one_pow, ← pow_mul] at this
      exact (pow_eq_one_iff_left (by positivity)).1 this.symm
  have h4 : (u : k) * ((x : k) ^ e) ⁻¹ ^ n = 1 :=
    v_root (v_mul h0 (v_pow (v_inv (hE _ (hv _ (v_one h0)))) n)) (n := W)
      (by simpa using ((placeUnderMaximalIdeal₂ k Q).valuation_eq_one_iff_notMem (K := k) (r := (W : 𝓞 k))).2
            fun h => (hB' Q hQB).2 ((nat_mem_under k Q W).1 h))
      (by
        have := congrArg (fun z : kˣ => (z : k)) h3
        simp only [Units.val_pow_eq_pow_val] at this
        rw [mul_pow, this, inv_pow, ← pow_mul (x : k) e n, ← mul_pow, mul_inv_cancel₀ (by simp), one_pow])
  refine ⟨x ^ e, fun v h => by simp [hv v (hu v h)], Units.ext ?_⟩
  rw [inv_pow, mul_inv_eq_one₀ (by simp)] at h4
  simpa using h4
end WeilGroupLocal
end
end ComplementsTheory
