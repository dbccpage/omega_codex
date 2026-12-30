import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.FoxCalculus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Topology MvPowerSeries ProPGrothendieck.IR
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [hp : Fact p.Prime]
theorem dn_low {I : Type} [Fintype I] (f : MvPowerSeries I ℤ_[p]) (S : I → Set ℤ_[p]) (hS : ∀ i, (S i).Infinite) (h : ∀ u ∈ Set.pi .univ S, ∃ (s : MvPowerSeries I ℤ_[p] →+* MvPowerSeries Unit ℤ_[p]) (v : I → _),
    Continuous s ∧ s f = 0 ∧ ∀ i, s (X i) = X () * v i ∧ constantCoeff (v i) = u i) : f = 0 := by
  classical
  suffices ∀ r d, d.degree = r → coeff d f = 0 from ext fun d => this _ d rfl
  intro r
  induction r using Nat.strong_induction_on with | _ r ih
  obtain ⟨T, hT⟩ : ∃ T : Finset (I →₀ ℕ), ∀ d, d ∈ T ↔ d.degree = r :=
    ⟨((Finsupp.finite_of_degree_le r).subset (t := {d | d.degree = r}) fun d (o : d.degree = r) => o.le).toFinset, fun d => Set.Finite.mem_toFinset _⟩
  have z : ∑ d ∈ T, MvPolynomial.monomial d (coeff d f) = 0 := MvPolynomial.funext_set S hS fun u m => by
    obtain ⟨s, v, c, e, k⟩ := h u m
    have a : s ∘ C = C := PadicInt.denseRange_intCast.equalizer (c.comp WithPiTopology.continuous_C) WithPiTopology.continuous_C (funext fun n => by simp)
    have b : ∀ d y, coeff (.single () r) (s (monomial d y)) = if d.degree ≤ r then coeff (.single () (r - d.degree)) (C y * ∏ i, v i ^ d i) else 0 := fun d y => by
      have : s (monomial d y) = monomial (.single () d.degree) 1 * (C y * ∏ i, v i ^ d i) := by
        rw [show monomial d y = C y * monomial d 1 by rw [← monomial_zero_eq_C_apply, monomial_mul_monomial, zero_add, mul_one], map_mul, show s (C y) = C y from congrFun a y, monomial_one_eq,
          Finsupp.prod_fintype _ _ fun _ => pow_zero _, map_prod, ← X_pow_eq, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum, mul_left_comm, ← Finset.prod_mul_distrib]
        simp only [map_pow, (k _).1, mul_pow]
      rw [this, coeff_monomial_mul, one_mul, ← Finsupp.single_tsub]
      simp only [Finsupp.single_le_iff, Finsupp.single_eq_same]
    have t := ((WithPiTopology.hasSum_of_monomials_self f).map s c).map (coeff (.single () r)) (WithPiTopology.continuous_coeff _ _)
    rw [e, map_zero] at t
    rw [map_zero, map_sum, t.unique (hasSum_sum_of_ne_finset_zero (s := T) fun d o => ?_)]
    · refine Finset.sum_congr rfl fun d o => ?_
      rw [Function.comp_apply, Function.comp_apply, b, (hT d).1 o, if_pos le_rfl, Nat.sub_self, Finsupp.single_zero, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
      simp [(k _).2]
    · rw [Function.comp_apply, Function.comp_apply, b]
      split_ifs with l
      · rw [ih _ (lt_of_le_of_ne l fun n => o ((hT d).2 n)) d rfl]; simp
      · rfl
  intro d o
  simpa [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, (hT d).2 o] using congrArg (MvPolynomial.coeff d) z
theorem dn_one (g : MvPowerSeries Unit ℤ_[p]) (h : ∀ᶠ m in atTop, ∃ θ : ℂ_[p], IsPrimitiveRoot θ (p ^ m) ∧ ∀ ev : MvPowerSeries Unit ℤ_[p] →+* ℂ_[p], Continuous ev → ev (X ()) = θ - 1 → ev g = 0) : g = 0 := by
  obtain ⟨M, h⟩ := eventually_atTop.1 h
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.out.one_lt
  choose μ hμ e using fun k => h (k + M + 1) (by omega)
  have h1 k : ‖μ k - 1‖ < 1 := by
    rw [SurfaceGroupOuterActions.C.norm_primitiveRoot_sub_one₂ (hμ k)]
    exact Real.rpow_lt_one_of_one_lt_of_neg p1 (div_neg_of_neg_of_pos (by simp) (mul_pos (by positivity) (sub_pos.2 p1)))
  have h2 : Tendsto (‖μ · - 1‖) atTop (𝓝 1) := by
    simp only [SurfaceGroupOuterActions.C.norm_primitiveRoot_sub_one₂ (hμ _)]
    have := (tendsto_const_nhds (x := (p : ℝ))).rpow (((tendsto_pow_atTop_atTop_of_one_lt p1).atTop_mul_const (sub_pos.2 p1)).const_div_atTop (-1)) (.inl (by positivity))
    rw [Real.rpow_zero] at this
    exact (tendsto_add_atTop_iff_nat M).2 this
  have cz : Continuous (zC p) := (AddMonoidHomClass.isometry_of_norm _ SenTheoryCharts.norm_zC₂).continuous
  have := coeff_eq_zero_of_hasSum_zero_of_compact₂ h1 h2 (isCompact_range cz) (fun n => zC p (coeff (.single () n) g)) (fun _ => ⟨_, rfl⟩) fun k => by
    obtain ⟨ev, a, b, s⟩ := exists_continuous_eval_hasSum (I := Unit) _ fun _ => h1 k
    have := ((Finsupp.single_injective ()).hasSum_iff fun d o => (o ⟨_, (Finsupp.unique_single d).symm⟩).elim).2 (s g)
    rw [e k ev a (b ())] at this
    simpa [Function.comp_def] using this
  refine MvPowerSeries.ext fun d => ?_
  have := congrArg norm (congrFun this (d ()))
  rw [SenTheoryCharts.norm_zC₂, Pi.zero_apply, norm_zero, norm_eq_zero] at this
  rw [Finsupp.unique_single d]
  exact this
theorem dn_holds : CharacterBallsDense := by
  rintro p _ Q _ _ _ _ _ _ g a b G _ hQ _ _ _ O h x χ _ ⟨o, sf, cχ, hχ⟩ R f ⟨l₀, k, c₀, B⟩ hf
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen o).isCompact
  have hO : ProP p O := fun N n _ => by
    obtain ⟨e, he⟩ := MarkedSurfaceGroups.exists_index_eq_pow_of_proP₂ hQ ⟨N.map O.subtype, o.isOpenMap_subtype_val _ n⟩
    exact ((Nat.dvd_prime_pow Fact.out).1 (show N.index ∣ p ^ e by rw [← he]; exact Dvd.intro _ (Subgroup.index_map_subtype _).symm)).imp fun _ => And.right
  have dn : ∀ D : Subgroup O, IsClosed (D : Set O) → (∀ i, x i ∈ D) → ∀ y, y ∈ D := fun D c m => SurfaceGroupOuterActions.M.mk_dense hO sf D c (by rintro (i | i) <;> exact m _)
  refine dn_low f (fun i => Set.range fun j : ℕ => (((l₀ (x i)).toAdd.appr k + p ^ k * j : ℕ) : ℤ_[p])) (fun i => Set.infinite_range_of_injective fun j j' e =>
    Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos k) (Nat.add_left_cancel (Nat.cast_injective e))) fun u m => ?_
  have : ∀ i, ∃ (n : ℕ) (w : ℤ_[p]), (n : ℤ_[p]) = u i ∧ (l₀ (x i)).toAdd + p ^ k * w = n := fun i => by
    obtain ⟨j, e⟩ := m i trivial
    obtain ⟨w, r⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec k (l₀ (x i)).toAdd)
    exact ⟨_, j - w, e, by push_cast; linear_combination r⟩
  choose n w n1 n2 using this
  obtain ⟨l, cl, l1, l2⟩ := FinitelyGeneratedFields.et_ex sf (fun i => w (.inl i)) fun i => w (.inr i)
  have lv : ∀ y, ((l₀ * l ^ p ^ k) y).toAdd = (l₀ y).toAdd + p ^ k * (l y).toAdd := fun y => by simp
  have lx : ∀ i, ((l₀ * l ^ p ^ k) (x i)).toAdd = n i := fun i => by
    rw [lv, ← n2, show (l (x i)).toAdd = w i by rcases i with i | i; exacts [l1 i, l2 i]]
  have lc : Continuous (l₀ * l ^ p ^ k :) := (c₀.mul (cl.pow (p ^ k))).congr fun y => by simp
  replace B := B _ lc fun y => ⟨_, by rw [lv, add_sub_cancel_left]⟩
  generalize l₀ * l ^ p ^ k = L at lx lc B
  obtain ⟨s, cs, hs⟩ := exists_continuous_eval_mvPowerSeries (p := p) (fun i => (1 + X ()) ^ n i - 1) fun i => by simp
  refine ⟨s, fun i => ∑ j ∈ Finset.range (n i), (1 + X ()) ^ j, cs, dn_one _ (B.mono ?_), fun i => ⟨by rw [hs, ← mul_geom_sum, add_sub_cancel_left], by simp [n1]⟩⟩
  rintro m ⟨θ, ψ, t, e, r⟩
  refine ⟨θ, t, fun ev c v => ?_⟩
  have pw : ∀ (z : ℤ_[p]) (j : ℕ), PadicInt.toZModPow m z = j → θ ^ z.appr m = θ ^ j := fun z j o => pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff _ _ _).1 o) t.pow_eq_one
  have cψ : Continuous ψ := ((((FinitelyGeneratedFields.et_cont_iff _).1 (continuous_toAdd.comp lc) m).comp fun z => θ ^ z.val).continuous).congr fun y => by
    have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    exact ((e y).trans (pw _ _ (ZMod.natCast_zmod_val _).symm)).symm
  have q : (ev.comp s).toMonoidHom.comp χ = ψ := MonoidHom.ext (dn (((ev.comp s).toMonoidHom.comp χ).eqLocus ψ) (isClosed_eq ((c.comp cs).comp cχ) cψ) fun i => by
    show ev (s (χ (x i))) = ψ (x i)
    rw [e, lx, pw _ _ (map_natCast _ _), hχ]
    simp [hs, v])
  refine hf (ev.comp s) (c.comp cs) (q ▸ r) (q ▸ isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ m, pow_pos (Fact.out : p.Prime).pos m, MonoidHom.ext fun y => ?_⟩)
  rw [MonoidHom.pow_apply, e, ← pow_mul, mul_comm, pow_mul, t.pow_eq_one, one_pow, MonoidHom.one_apply]
end ProPGrothendieck.CurveTowers
