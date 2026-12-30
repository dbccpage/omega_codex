import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPartStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Filter MvPowerSeries IsLocalRing
open scoped MvPowerSeries.WithPiTopology Pointwise

theorem isAdicComplete_of_compact_discreteValuationRing (A : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [TopologicalSpace A] [IsTopologicalRing A] [CompactSpace A] [T2Space A] :
    IsAdicComplete (maximalIdeal A) A := by
  refine { prec' := fun f hf => ?_ }
  let S n : Set A := f n +ᵥ ((maximalIdeal A ^ n : Ideal A) : Set A)
  have hS n : S (n + 1) ⊆ S n := by
    apply (Set.vadd_set_subset_vadd_set_iff.mpr (Ideal.pow_le_pow_right n.le_succ)).trans
    simpa [S] using (hf n.le_succ).symm
  have h n : IsClosed (S n) := (IsNoetherianRing.isClosed_ideal (maximalIdeal A ^ n)).vadd (f n)
  obtain ⟨L, hL⟩ := (h 0).isCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S hS (by simp [S]) h
  refine ⟨L, fun n => ?_⟩
  obtain ⟨y, hy, rfl⟩ := Set.mem_iInter.mp hL n
  simpa [SModEq.sub_mem] using hy

theorem dn_fin0 {A K : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [IsAdicComplete (maximalIdeal A) A] [Field K] (φ : A →+* K)
    (hφ : Function.Injective φ) (a : PowerSeries A) (ha : a ≠ 0) :
    {t : K | ∃ e : PowerSeries A →+* K, (∀ x, e (PowerSeries.C x) = φ x) ∧ e PowerSeries.X = t ∧ e a = 0}.Finite := by
  classical
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (wellFounded_dvdNotUnit (α := A)).has_min (Set.range fun k => PowerSeries.coeff k a) (Set.range_nonempty _)
  have hd : ∀ k, PowerSeries.coeff n a ∣ PowerSeries.coeff k a := fun k => by
    by_contra h
    exact hn _ ⟨k, rfl⟩ (dvdNotUnit_of_dvd_of_not_dvd ((ValuationRing.dvd_total _ _).resolve_left h) h)
  choose b hb using hd
  have hab : a = PowerSeries.C (PowerSeries.coeff n a) * PowerSeries.mk b := by
    ext k
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    exact hb k
  have hc : PowerSeries.coeff n a ≠ 0 := fun h => ha (by rw [hab, h]; simp)
  have hb1 : b n = 1 := mul_left_cancel₀ hc (by rw [← hb, mul_one])
  obtain ⟨f, h, H⟩ := (PowerSeries.mk b).exists_isWeierstrassFactorization fun h0 => by
    have := congrArg (PowerSeries.coeff n) h0
    simp [hb1] at this
  refine ((f.map φ).roots.toFinset.finite_toSet).subset ?_
  rintro _ ⟨e, h0, rfl, he⟩
  have h1 : e.comp Polynomial.coeToPowerSeries.ringHom = Polynomial.eval₂RingHom φ (e PowerSeries.X) := by
    ext <;> simp [h0]
  have h1 : e (f : PowerSeries A) = (f.map φ).eval (e PowerSeries.X) := by
    simpa [Polynomial.eval_map] using congrArg (· f) h1
  rw [hab, H.eq_mul, map_mul, map_mul, h0, h1] at he
  have h2 : φ (PowerSeries.coeff n a) ≠ 0 := (map_ne_zero_iff _ hφ).2 hc
  simpa [h2, (H.isDistinguishedAt.monic.map φ).ne_zero, (H.isUnit.map e).ne_zero] using he

variable {p : ℕ} [Fact p.Prime] {o : Subring (PadicAlgCl p)}

theorem dn_fin (r0 : R0) (ho : IsIntegersOfFiniteExtension o) (g : MvPowerSeries (Fin 1) o) (hg : g ≠ 0) :
    {t : PadicAlgCl p | ∃ a, IsTorsionPointEvaluation a ∧ a (1 + X 0) = t ∧ a g = 0}.Finite := by
  obtain ⟨_, _, _⟩ := r0.2 p o 0 ho
  have := isAdicComplete_of_compact_discreteValuationRing o
  let e := renameEquiv o (finOneEquiv : Fin 1 ≃ Unit)
  refine ((dn_fin0 o.subtype o.subtype_injective (e g) (by simpa using hg)).image (1 + ·)).subset ?_
  rintro _ ⟨a, ha, rfl, h⟩
  refine ⟨a (X 0), ⟨a.comp e.symm.toRingEquiv.toRingHom, fun x => ?_, ?_, by simpa using h⟩, by simp⟩
  · exact (congrArg a (rename_C _ x)).trans (ha.2.1 x)
  · exact congrArg a (rename_X _ ())

theorem dn_near (ho : IsIntegersOfFiniteExtension o) (c : o) (n : ℕ) (h : c.1 ^ p ^ n = 1) : ‖c.1 - 1‖ < 1 := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq (Fact.out : p.Prime) (c - 1) 1 n
  obtain ⟨L, _, hL⟩ := ho
  have h1 : (c.1 - 1) ^ p ^ n = p * (-((c - 1) * r) : o).1 := by
    have := congrArg Subtype.val hr
    simp only [sub_add_cancel, SubmonoidClass.coe_pow, h] at this
    push_cast at this ⊢
    linear_combination -this
  have hp : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']; exact Padic.norm_p_lt_one
  refine lt_of_pow_lt_pow_left₀ (p ^ n) zero_le_one ?_
  rw [← norm_pow, h1, norm_mul, one_pow]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hp ((hL _).1 (Subtype.prop _)).2

theorem dn_low {A : Type} [CommRing A] [IsDomain A] [CharZero A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] {d : ℕ}
    (f : MvPowerSeries (Fin d) A) (hf : f ≠ 0) : ∃ N : Fin d → ℕ, ∀ b : MvPowerSeries (Fin d) A →+* MvPowerSeries (Fin 1) A, Continuous b →
      (∀ x, b (C x) = C x) → (∀ i, b (X i) = (1 + X 0) ^ N i - 1) → b f ≠ 0 := by
  classical
  have hex : ∃ m, ∃ e : Fin d →₀ ℕ, ∑ i, e i = m ∧ coeff e f ≠ 0 := by
    by_contra! h
    exact hf (MvPowerSeries.ext fun e => h _ e rfl)
  obtain ⟨e₀, he₀, hc⟩ := Nat.find_spec hex
  set m := Nat.find hex
  let D := Finset.finsuppAntidiag (Finset.univ : Finset (Fin d)) m
  have hD : ∀ e, e ∈ D ↔ ∑ i, e i = m := fun e => by simp [D]
  let P : MvPolynomial (Fin d) A := ∑ e ∈ D, MvPolynomial.monomial e (coeff e f)
  have hP : P ≠ 0 := fun h => hc (by
    have := congrArg (MvPolynomial.coeff e₀) h
    simpa [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, (hD e₀).2 he₀] using this)
  have : ∃ N : Fin d → ℕ, MvPolynomial.eval (fun i => (N i : A)) P ≠ 0 := by
    by_contra! h
    refine hP (MvPolynomial.funext_set (fun _ => Set.range (Nat.cast : ℕ → A)) (fun _ => Set.infinite_range_of_injective Nat.cast_injective) fun x hx => ?_)
    choose N hN using fun i => hx i trivial
    rw [← funext hN, h, map_zero]
  obtain ⟨N, hN⟩ := this
  refine ⟨N, fun b hb b0 b1 h0 => hN ?_⟩
  let u (i : Fin d) : MvPowerSeries (Fin 1) A := ∑ k ∈ Finset.range (N i), (1 + X 0) ^ k
  have b2 i : b (X i) = X 0 * u i := by rw [b1, ← mul_geom_sum]; simp [u]
  have b3 (e : Fin d →₀ ℕ) (c : A) : b (monomial e c) = monomial (.single 0 (∑ i, e i)) 1 * (C c * ∏ i, u i ^ e i) := by
    have : monomial e c = C c * ∏ i, (X i : MvPowerSeries (Fin d) A) ^ e i := by
      rw [← Finsupp.prod_fintype e (fun i k => (X i : MvPowerSeries (Fin d) A) ^ k) (by simp), ← monomial_one_eq, ← monomial_zero_eq_C_apply, monomial_mul_monomial]
      simp
    rw [this, ← X_pow_eq]
    simp only [map_mul, map_prod, map_pow, b0, b2, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    ring
  have H := ((WithPiTopology.hasSum_of_monomials_self f).map b hb).map (coeff (Finsupp.single 0 m)) (WithPiTopology.continuous_coeff _ _)
  rw [h0, map_zero] at H
  rw [H.unique (hasSum_sum_of_ne_finset_zero (s := D) fun e he => ?_)]
  · simp only [P, map_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    simp only [Function.comp, b3, (hD e).1 he, coeff_monomial_mul]
    simp [MvPolynomial.eval_monomial, Finsupp.prod_fintype, u]
  · rcases lt_or_gt_of_ne (mt (hD e).2 he) with h | h
    · have : coeff e f = 0 := by
        by_contra h'
        exact Nat.find_min hex h ⟨e, rfl, h'⟩
      simp [this]
    · simp only [Function.comp, b3, coeff_monomial_mul]
      rw [if_neg (by simpa using h)]

theorem dn_line (ev : SubstitutionsAndPoints) {o' : Subring (PadicAlgCl p)} (ho : IsIntegersOfFiniteExtension o) (ho' : IsIntegersOfFiniteExtension o') (h : o ≤ o') {d n : ℕ} (c : Fin d → o') (hc : ∀ i, (c i).1 ^ p ^ n = 1) (N : Fin d → ℕ) :
    ∃ b : MvPowerSeries (Fin d) o →+* MvPowerSeries (Fin 1) o', Continuous b ∧ (∀ x, b (C x) = C (Subring.inclusion h x)) ∧
      (∀ i, b (X i) = C (c i) * (1 + X 0) ^ N i - 1) ∧ ∀ a, IsTorsionPointEvaluation a → IsTorsionPointEvaluation (a.comp b) ∧ ∀ i, a.comp b (1 + X i) = c i * a (1 + X 0) ^ N i := by
  obtain ⟨b, ⟨h1, h2, h3⟩, -⟩ := (ev p o d ho).1 o' h (Fin 1) (fun i => C (c i) * (1 + X 0) ^ N i - 1) ho' fun i => by
    simpa using dn_near ho' (c i) n (hc i)
  refine ⟨b, h1, h2, h3, fun a ⟨a1, a2, k, a3⟩ => ?_⟩
  have H i : a.comp b (1 + X i) = c i * a (1 + X 0) ^ N i := by
    rw [RingHom.comp_apply, map_add, map_one, h3, add_sub_cancel, map_mul, map_pow, a2]
  refine ⟨⟨a1.comp h1, fun x => by rw [RingHom.comp_apply, h2, a2]; rfl, n + k, fun i => ?_⟩, H⟩
  rw [H, mul_pow, pow_right_comm, pow_add, pow_mul, hc, pow_mul', a3]
  simp

theorem dn_ev (r0 : R0) (ev : SubstitutionsAndPoints) (ho : IsIntegersOfFiniteExtension o) (g : MvPowerSeries (Fin 1) o) (hg : g ≠ 0) :
    ∀ᶠ n in atTop, ∀ ω : PadicAlgCl p, IsPrimitiveRoot ω (p ^ n) → ∃ a, IsTorsionPointEvaluation a ∧ a (1 + X 0) = ω ∧ a g ≠ 0 := by
  obtain ⟨B, hB⟩ := ((dn_fin r0 ho g hg).image orderOf).bddAbove
  filter_upwards [eventually_ge_atTop B] with n hn ω hω
  obtain ⟨a, ⟨h1, h2⟩, -⟩ := (ev p o 1 ho).2.1 (fun _ => ω) n fun _ => hω.pow_eq_one
  refine ⟨a, h1, h2 0, fun h => ?_⟩
  have := hB ⟨ω, ⟨a, h1, h2 0, h⟩, rfl⟩
  rw [← hω.eq_orderOf] at this
  exact (this.trans hn).not_gt (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)

theorem dn_root (n : ℕ) : ∃ ω : PadicAlgCl p, IsPrimitiveRoot ω (p ^ n) :=
  have : NeZero ((p ^ n : ℕ) : PadicAlgCl p) := ⟨by exact_mod_cast pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  HasEnoughRootsOfUnity.exists_primitiveRoot _ _

theorem dn_of (r0 : ProPGrothendieck.MarkedExtensions₂.B.R0) (ev : ProPGrothendieck.MarkedExtensions₂.B.SubstitutionsAndPoints) : ProPGrothendieck.MarkedExtensions₂.B.TorsionPointsDense := by
  classical
  intro p _ o d ho f hf
  have hp := (Fact.out : p.Prime)
  obtain ⟨a, ha, haf⟩ : ∃ a, IsTorsionPointEvaluation a ∧ a f ≠ 0 := by
    obtain ⟨N, hN⟩ := dn_low f hf
    obtain ⟨b, b1, b2, b3, b4⟩ := dn_line ev ho ho le_rfl (n := 0) (fun _ : Fin d => 1) (by simp) N
    obtain ⟨n, hn⟩ := (dn_ev r0 ev ho (b f) (hN b b1 b2 (by simpa using b3))).exists
    obtain ⟨ω, hω⟩ := dn_root (p := p) n
    obtain ⟨a, h1, -, h2⟩ := hn ω hω
    exact ⟨_, (b4 a h1).1, h2⟩
  obtain ⟨k, hk⟩ := ha.2.2
  let z i := a (1 + X i)
  obtain ⟨o', h, ho', _, hz⟩ := (r0.2 p o 0 ho).2.2.2.2 (Finset.univ.image z)
  let c (i : Fin d) : o' := ⟨z i, (hz _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))).2 (by
    refine (pow_le_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero k hp.ne_zero)).1 ?_
    rw [← norm_pow, hk, norm_one])⟩
  have H (i : Fin d) : ∀ᶠ n in atTop, ∀ ω : PadicAlgCl p, IsPrimitiveRoot ω (p ^ n) →
      ∃ a, IsTorsionPointEvaluation a ∧ a f ≠ 0 ∧ ∀ j, a (1 + X j) = (z * Pi.mulSingle i ω : Fin d → PadicAlgCl p) j := by
    obtain ⟨b, -, -, -, b4⟩ := dn_line ev ho ho' h c hk (Pi.single i 1)
    obtain ⟨a', ⟨h1, h2⟩, -⟩ := (ev p o' 1 ho').2.1 1 0 (by simp)
    have e : a'.comp b = a := ((ev p o d ho).2.1 z k hk).unique ⟨(b4 a' h1).1, fun j => by rw [(b4 a' h1).2, h2]; simp [c]⟩ ⟨ha, fun _ => rfl⟩
    filter_upwards [dn_ev r0 ev ho' (b f) fun h0 => haf (by rw [← e, RingHom.comp_apply, h0, map_zero])] with n hn ω hω
    obtain ⟨a, h1, h2, h3⟩ := hn ω hω
    refine ⟨_, (b4 a h1).1, h3, fun j => ?_⟩
    rw [(b4 a h1).2, h2]
    by_cases hj : j = i <;> simp [hj, c]
  obtain ⟨n, hn, n1, nk⟩ := ((eventually_all.2 H).and ((eventually_ge_atTop 1).and (eventually_ge_atTop k))).exists
  refine ⟨n, n1, ⟨a, ha, haf⟩, fun ζ hζ => ?_⟩
  obtain ⟨ω, hω⟩ := dn_root (p := p) n
  have hzn : z ^ p ^ n = 1 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le nk
    funext i
    rw [Pi.pow_apply, pow_add, pow_mul, hk, one_pow, Pi.one_apply]
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  rw [← Finset.univ_prod_mulSingle ζ]
  refine Submonoid.prod_mem _ fun i _ => ?_
  obtain ⟨j, -, hj⟩ := hω.eq_pow_of_pow_eq_one (congrFun hζ i)
  rw [← hj, Pi.mulSingle_pow]
  refine pow_mem ?_ j
  have e : (Pi.mulSingle i ω : Fin d → PadicAlgCl p) = z ^ (p ^ n - 1) * (z * Pi.mulSingle i ω) := by
    rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero this.out), hzn, one_mul]
  rw [e]
  refine Submonoid.mul_mem _ (Submonoid.pow_mem _ (Submonoid.subset_closure ?_) _) (Submonoid.subset_closure ⟨?_, hn i ω hω⟩)
  · exact ⟨hzn, a, ha, haf, fun _ => rfl⟩
  rw [mul_pow, hzn, ← Pi.mulSingle_pow, hω.pow_eq_one]
  simp
end ProPGrothendieck.MarkedExtensions₂.B
