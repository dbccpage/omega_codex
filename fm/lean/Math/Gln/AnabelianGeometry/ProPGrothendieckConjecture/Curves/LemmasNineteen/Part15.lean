import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part17

noncomputable section
namespace ProPGrothendieck.CurveTowers.S
open IntermediateField Filter Topology PowerSeries
open scoped Pointwise
section
variable {p : ℕ} {Y : CharPTower p} {W : ValuationSubring Y.E} {s : Y.E}
theorem p5_s0 (h : Y.IsParameterAtPlace W s) : s ≠ 0 := by
  rintro rfl
  refine h.1.1 (top_unique fun y _ => by_contra fun n => n ?_)
  have := h.2.2.2 y⁻¹ ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ W _).2 (.inr (by simpa using n)))
  rw [show y = 0 by simpa using this]
  exact zero_mem _
theorem p5_e1 (h : Y.IsParameterAtPlace W s) {a : Y.E} {f : Y.k⟦X⟧} (m : (a - Polynomial.aeval s (trunc 1 f)) / s ^ 1 ∈ W) : Y.HasValueAtPlace₈ W a (coeff 0 f) := by
  rw [trunc_one_left, Polynomial.aeval_C, pow_one, ← W.valuation_le_one_iff, map_div₀, div_le_one₀ (by simpa [pos_iff_ne_zero] using p5_s0 h)] at m
  exact m.trans_lt h.2.2.1
theorem value_at_place_unique (v : IsPlaceTrivialOnConstants Y.k W) {a : Y.E} {c c' : Y.k} (h : Y.HasValueAtPlace₈ W a c) (h' : Y.HasValueAtPlace₈ W a c') : c = c' := by
  have := W.valuation.map_sub_lt h' h
  rw [sub_sub_sub_cancel_left, ← map_sub, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, ← map_inv₀, _root_.map_eq_zero, sub_eq_zero] at this
  exact this.resolve_right fun n => n (v.2 _ (isAlgebraic_algebraMap _))
theorem exists_pole_cocycle_inv (p1 : P1) (hp : p.Prime) (ok : Y.IsUnramifiedOrdinary) (U : OpenSubgroup Y.F) (h : Y.IsParameterAtPlace W s) : ∃ φ c, Y.HasPolarPartOnOrbit U W s⁻¹ φ c := by
  classical
  obtain ⟨-, h1, h2⟩ := p1 p Y U hp ok
  obtain ⟨a, ha⟩ : ∃ a : ValuationSubring Y.E → Y.E, ∀ W', a W' = if ∃ γ ∈ U.toSubgroup, W' = γ • W then s⁻¹ else 0 := ⟨_, fun _ => rfl⟩
  have a1 : ∀ W' (γ : Y.F), γ • a W' = a W' := fun W' γ => by
    rw [ha]
    split_ifs
    · rw [smul_inv'', h.2.1 γ trivial]
    · exact smul_zero _
  have a2 : ∀ W', ∀ γ ∈ U, a (γ • W') = a W' := fun W' γ m => by
    rw [ha, ha]
    exact if_congr ⟨fun ⟨δ, d, e⟩ => ⟨γ⁻¹ * δ, mul_mem (inv_mem m) d, by rw [mul_smul, ← e, inv_smul_smul]⟩, fun ⟨δ, d, e⟩ => ⟨γ * δ, mul_mem m d, by rw [mul_smul, e]⟩⟩ rfl rfl
  obtain ⟨φ, f⟩ := h2 a {W} fun W' => ⟨fun γ _ => a1 _ γ, a2 W', by
    rw [ha]
    split_ifs with o
    · obtain ⟨δ, d, rfl⟩ := o
      exact .inr ⟨δ⁻¹, inv_mem d, by simp⟩
    · exact .inl (zero_mem _)⟩
  choose! c hc using fun γ (m : γ ∈ U) => h1 (γ • φ - φ) fun W' v => by
    have := f (γ⁻¹ • W') ⟨fun z => v.1 (top_unique fun y _ => ValuationSubring.smul_mem_pointwise_smul_iff.1 (z.ge (trivial : γ⁻¹ • y ∈ ⊤))), fun y o =>
      ValuationSubring.mem_inv_pointwise_smul_iff.2 (v.2 _ (o.algHom (MulSemiringAction.toAlgHom Y.k Y.E γ)))⟩
    rw [a2 _ _ (inv_mem m), ValuationSubring.mem_inv_pointwise_smul_iff, smul_sub, a1] at this
    simpa using sub_mem this (f W' v)
  refine ⟨φ, c, fun W' v => ⟨fun o => ?_, fun o => ?_⟩, fun γ m => by rw [← hc γ m, add_sub_cancel]⟩
  · simpa only [ha, if_pos o] using f W' v
  · have := f W' v
    rwa [ha, if_neg fun ⟨δ, d, e⟩ => o δ d e, sub_zero] at this
theorem eventually_X_pow_dvd_character_sub_one (ok : Y.IsUnramifiedOrdinary) {V : Subgroup Y.F} {u} {χ : V →* Y.k⟦X⟧} (h : Y.IsMovingPointTrivialisation V W s u χ) : (∀ n, ∀ᶠ γ in 𝓝 1, X ^ n ∣ χ γ - 1) ∧ ∀ γ, constantCoeff (χ γ) = 1 := by
  refine ⟨fun n => ?_, fun γ => (algebraMap Y.k Y.E).injective ?_⟩
  · have : ∀ᶠ γ : V in 𝓝 1, ∀ i ∈ Finset.range n, γ.1 • coeff i u = coeff i u :=
      (eventually_all_finset _).2 fun i _ => ((ok.2.2.1 _).preimage continuous_subtype_val).mem_nhds (one_smul Y.F _)
    refine this.mono fun γ e => X_pow_dvd_iff.2 fun i l => (algebraMap Y.k Y.E).injective ?_
    have : X ^ n ∣ PowerSeries.map (algebraMap Y.k Y.E) (χ γ - 1) * u := X_pow_dvd_iff.2 fun i l => by
      rw [map_sub, map_one, sub_mul, one_mul, map_sub, ← h.2.1, e i (Finset.mem_range.2 l), sub_self]
    rw [(isUnit_iff_constantCoeff.2 (by simp [h.1])).dvd_mul_right] at this
    rw [← coeff_map, X_pow_dvd_iff.1 this i l, map_zero]
  · have := h.2.1 γ 0
    rw [coeff_zero_eq_constantCoeff, map_mul, h.1, smul_one, mul_one, ← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff] at this
    rw [← this, map_one]
theorem p5_ord (ok : Y.IsUnramifiedOrdinary) (b : Y.E) : ∀ᶠ M in atTop, ∀ W s, Y.IsParameterAtPlace W s → b / s ^ M ∈ W → b = 0 := by
  obtain ⟨-, -, o, -, -, -, ⟨L, _, l⟩, -⟩ := ok
  let _ : TopologicalSpace Y.E := ⊥
  have : DiscreteTopology Y.E := ⟨rfl⟩
  have : ContinuousSMul Y.F Y.E := continuousSMul_iff_stabilizer_isOpen.2 o
  have : SMulCommClass Y.F L Y.E := ⟨fun γ a b => (smul_mul' γ a.1 b).trans (congrArg (· * γ • b) ((l _).1 a.2 γ trivial))⟩
  have : Algebra.IsInvariant L Y.E Y.F := ⟨fun a h => ⟨⟨a, (l a).2 fun γ _ => h γ⟩, rfl⟩⟩
  have : Algebra.IsIntegral L Y.E := Algebra.IsInvariant.isIntegral_of_profinite (G := Y.F)
  have : Algebra.IsAlgebraic L Y.E := ⟨fun a => (this.1 a).isAlgebraic⟩
  exact (p5_bd L b).mono fun M h W s v => h W s v.1 ((l s).2 v.2.1) (p5_s0 v) v.2.2.1
end
theorem p5_of : P1 → P2 → P3 → P4 → P5 := by
  intro p1 p2 p3 p4 p Y V hp ok
  have := Fact.mk hp
  obtain ⟨⟨μ, m1, m2⟩, fin, nz⟩ := p2 p Y V hp ok
  have := fin.to_subtype
  obtain ⟨T, tf, ht⟩ := p5_gen hp ok.1 (Subtype.val : Y.M V → Y.E)
  obtain ⟨N, bd⟩ := ((tendsto_add_atTop_nat 1).eventually ((eventually_all_finite tf).2 fun t _ => (eventually_all_finite fin).2 fun m _ =>
    p5_ord ok (MvPolynomial.aeval Subtype.val t.1 / m ^ t.2))).exists
  obtain ⟨U₀, u0, hu⟩ := p5_sub (k := Y.k) (p := p) (fun U => let ⟨_, _, e, _⟩ := ok.2.2.2.2.2.2.2.2 U; Nat.finite_of_card_ne_zero (e.trans_ne (pow_ne_zero _ hp.ne_zero))) V (N + 1)
  obtain ⟨U, u1⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one U₀.isOpen U₀.one_mem
  have u2 : U.toSubgroup ≤ V.toSubgroup := fun _ m => u0 (u1 m)
  obtain ⟨⟨ν, n1, n2⟩, -⟩ := p2 p Y U.toOpenSubgroup hp ok
  have : U.toSubgroup.FiniteIndex := let ⟨_, e⟩ := ok.2.1 U.toOpenSubgroup; ⟨e.trans_ne (pow_ne_zero _ hp.ne_zero)⟩
  let O := U.toSubgroup.subgroupOf V.toSubgroup
  have := Fintype.ofFinite (V.toSubgroup ⧸ O)
  have loc : ∀ W s, Y.IsParameterAtPlace W s → ∃ (χ f : V.toSubgroup → Y.k⟦X⟧) (c : Y.F → Y.k) (b e : Y.k⟦X⟧ˣ), (∀ γ, constantCoeff (χ γ) = 1) ∧ (∀ γ, derivative (R := _) (χ γ) = -(χ γ * f γ)) ∧
      (∀ γ, X ^ (N + 2) ∣ b.1 * (1 - χ γ) - X * e.1 * ∑ q : V.toSubgroup ⧸ O, c ((γ • q).out⁻¹ * γ * q.out).1 • χ q.out⁻¹) ∧
      (∀ γ n, (μ γ.1 / Y.d s - Polynomial.aeval s (trunc n (f γ))) / s ^ n ∈ W) ∧ ∀ γ ∈ U.toSubgroup, Y.HasValueAtPlace₈ W (ν γ / Y.d s) (c γ) := fun W s h => by
    obtain ⟨u, χ, t, d⟩ := p3 p Y V hp ok W s h
    choose f f1 f2 using fun γ : V.toSubgroup => m2 W s h γ.1 γ.2
    obtain ⟨φ, c, o⟩ := exists_pole_cocycle_inv p1 hp ok U.toOpenSubgroup h
    obtain ⟨t1, t2⟩ := eventually_X_pow_dvd_character_sub_one ok t
    obtain ⟨b, e, r⟩ := p4 p Y V hp ok W s u χ O (N + 2) φ c h t inferInstance Subgroup.FiniteIndex.index_ne_zero (fun γ m => hu χ t1 t2 γ (u1 m))
      ((Subgroup.map_subgroupOf_eq_of_le u2).symm ▸ o)
    refine ⟨χ, f, c, b, e, t2, fun γ => d γ _ (f2 γ), fun γ => finsum_eq_sum_of_fintype (α := V.toSubgroup ⧸ O) (M := Y.k⟦X⟧) _ ▸ r γ, f1, fun γ m => ?_⟩
    obtain ⟨g, g1, g2⟩ := n2 W s h γ m
    rw [g2 0 φ c (by simpa using o)]
    exact p5_e1 h (g1 1)
  refine ⟨U.toOpenSubgroup, u2, fun W s W' s' σ c h h' ev n m P e i j z => ?_⟩
  obtain ⟨χ, f, a, b, y, c1, c2, c3, c4, c5⟩ := loc W s h
  obtain ⟨χ', f', a', b', y', d1, d2, d3, d4, d5⟩ := loc W' s' h'
  obtain ⟨m₀, k1, k2⟩ := nz W' s' h'
  choose g g1 g2 using fun m : Y.M V => m1.ge m.2
  have w : ∀ (γ : V.toSubgroup) (q : V.toSubgroup ⧸ O), a' ((γ • q).out⁻¹ * γ * q.out).1 = c * σ.toRingHom (a ((γ • q).out⁻¹ * γ * q.out).1) := fun γ q => by
    have : (γ • q).out⁻¹ * γ * q.out ∈ O := by
      rw [mul_assoc, ← QuotientGroup.eq, QuotientGroup.out_eq']
      exact (MulAction.Quotient.coe_smul_out O γ q).symm
    exact value_at_place_unique h'.1 (d5 _ this) (ev _ (n1.le ⟨_, this, rfl⟩) _ (c5 _ this))
  simp only [w] at d3
  obtain ⟨θ, t, t1, t2, t3⟩ := p5_ps σ.toRingHom c b y b' y' c1 d1 c2 d2 c3 d3 (δ := ⟨g ⟨m₀, k1⟩, g1 _⟩) fun o => by
    have := p5_e1 h' (d4 ⟨g ⟨m₀, k1⟩, g1 _⟩ 1)
    rw [coeff_zero_eq_constantCoeff, o, CharPTower.HasValueAtPlace₈, map_zero, sub_zero, g2] at this
    exact this.ne k2
  have := ht σ.toRingHom (fun P e j z o => ?_) _ e (j.rename_isHomogeneous (f := fun l => ⟨m l, i l⟩)) (by rw [MvPolynomial.aeval_rename]; exact z)
  · rw [MvPolynomial.map_rename, MvPolynomial.aeval_rename] at this
    exact this
  have r := p5_iff h.1 h.2.2.1 (p5_s0 h) (p5_ev h.1 h.2.2.1 (fun l : Y.M V => p5_tr (p5_s0 h) (c4 ⟨g l, g1 l⟩ (N + 1)) (by rw [sub_self]; exact dvd_zero _)) P)
  have r' := p5_iff h'.1 h'.2.2.1 (p5_s0 h') (p5_ev h'.1 h'.2.2.1 (fun l : Y.M V => p5_tr (p5_s0 h') (d4 ⟨g l, g1 l⟩ (N + 1)) (t3 _)) (P.map σ.toRingHom))
  simp only [g2, div_eq_inv_mul _ (Y.d _), p5_hom j, p5_hom (j.map _)] at r r'
  have x : θ (MvPolynomial.aeval (fun l => f ⟨g l, g1 l⟩) P) = MvPolynomial.aeval (fun l => θ (f ⟨g l, g1 l⟩)) (P.map σ.toRingHom) := by
    rw [MvPolynomial.map_aeval, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, show θ.comp (algebraMap _ _) = (algebraMap _ _).comp σ.toRingHom from RingHom.ext t1]
    rfl
  have := map_dvd θ (r.1 (by rw [z]; simp))
  rw [map_pow, x] at this
  have := r'.2 (((pow_dvd_pow_of_dvd t2 _).trans this).mul_left _)
  have m0 : m₀ / Y.d s' ≠ 0 := fun o => by simp [o] at k2
  have k3 : (m₀ / Y.d s')⁻¹ ∈ W' := by rw [← W'.valuation_le_one_iff, map_inv₀, k2, inv_one]
  obtain ⟨m3, m4⟩ := div_ne_zero_iff.1 m0
  refine (div_eq_zero_iff.1 (bd _ o m₀ k1 W' s' h' ?_)).resolve_right (pow_ne_zero _ m3)
  convert mul_mem (pow_mem k3 e) this using 1
  rw [inv_div, div_pow, inv_pow]
  field_simp
end ProPGrothendieck.CurveTowers.S
