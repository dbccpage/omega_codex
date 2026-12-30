import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.KodairaSpencer.Injectivity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.Derivation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.SplittingTransfer

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles Polynomial
open scoped Pointwise
section
open NormedSpace
variable {p : ℕ} [Fact p.Prime]
theorem exists_invariant_pow_prime_pow_mul_eq_one (ex : PadicExponential) (hp : p ≠ 2) {E G : Type} [NormedCommRing E] [NormedAlgebra ℚ_[p] E] [IsUltrametricDist E] [CompleteSpace E] [Group G] [MulSemiringAction G E]
    (o : ‖(1 : E)‖ ≤ 1) (iso : ∀ (s : G) (x : E), ‖s • x‖ = ‖x‖) (N : ℕ) {z : E} (h : ‖z - 1‖ * p ^ (N + 2) ≤ 1) :
    ∃ g : E, g ^ p ^ N * z = 1 ∧ ‖g - 1‖ * p ^ 2 ≤ 1 ∧ ∀ s : G, s • z = z → s • g = g := by
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have p0 : (p : ℚ_[p]) ^ N ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have lo : ∀ {r : ℝ} {n : ℕ}, 0 ≤ r → r * p ^ (n + 2) ≤ 1 → r ≤ (p : ℝ)⁻¹ := fun r0 b => by
    rw [← one_div, le_div_iff₀ (by positivity)]; exact (mul_le_mul_of_nonneg_left (le_self_pow₀ p1.le (by omega)) r0).trans b
  obtain ⟨x, nx, e⟩ := (ex p E hp o).2 z (lo (norm_nonneg _) h)
  set y := -(((p : ℚ_[p]) ^ N)⁻¹ • x) with hy
  have n2 : ‖y‖ * p ^ (0 + 2) ≤ 1 := by
    rw [← e, exp_norm ex hp o nx] at h
    rw [hy, norm_neg, norm_smul, norm_inv, norm_pow, Padic.norm_p, inv_pow, inv_inv]
    exact le_trans (le_of_eq (by ring)) h
  have ny := lo (norm_nonneg _) n2
  have pw : ∀ n : ℕ, exp y ^ n = exp (n • y) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, succ_nsmul, ((ex p E hp o).1 _ _ ((IsUltrametricDist.norm_nsmul_le y n).trans ny) ny).2.2 (Commute.all _ _)]
  refine ⟨exp y, ?_, by rwa [exp_norm ex hp o ny], fun s hs => ?_⟩
  · have : p ^ N • y = -x := by rw [hy, smul_neg, ← Nat.cast_smul_eq_nsmul ℚ_[p], Nat.cast_pow, smul_inv_smul₀ p0]
    rw [pw, this, ← e, ← ((ex p E hp o).1 _ _ (by rwa [norm_neg]) nx).2.2 (Commute.all _ _)]; simp
  · have := ((ex p E hp o).1 _ _ ((iso s x).trans_le nx) nx).2.1
    rw [← act_exp ex hp o iso s nx, e, hs, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero] at this
    rw [act_exp ex hp o iso s ny, hy, smul_neg, act_smul iso, this]
variable {X : ClosedCurveField p}
theorem exists_eq_zeta_pow_of_pow_eq_one (N : ℕ) {x : ℂ_[p]} (h : x ^ p ^ N = 1) : ∃ n < p ^ N, x = (X.ζ N ^ n : Qb p) := by
  have := NeZero.mk (prime_pow_ne_zero₂ (p := p) N)
  obtain ⟨n, a, b⟩ := ((X.ep N).1.map_of_injective (algebraMap (Qb p) ℂ_[p]).injective).eq_pow_of_pow_eq_one h
  exact ⟨n, a, by rw [← b, coe_Qb_eq_algebraMap, map_pow]⟩
theorem exists_polynomial_norm_zC_add_eval_sub_le (N : ℕ) : ∃ P : ℂ_[p][X], ∀ (x y : ℂ_[p]) (a : ℤ_[p]), y ^ p ^ N = 1 → (rootOfUnityPadicPow X N a : Qb p) * y = x → ‖zC p a + (P.eval y - P.eval x)‖ ≤ (p : ℝ) ^ (-N : ℤ) := by
  classical
  have := NeZero.mk (prime_pow_ne_zero₂ (p := p) N)
  have z := (X.ep N).1.map_of_injective (algebraMap (Qb p) ℂ_[p]).injective
  let P : ℂ_[p][X] := Lagrange.interpolate (Finset.range (p ^ N)) (fun i => algebraMap (Qb p) ℂ_[p] (X.ζ N) ^ i) fun i => (i : ℂ_[p])
  have hP : ∀ a : ℤ_[p], P.eval ((rootOfUnityPadicPow X N a : Qb p) : ℂ_[p]) = zC p (PadicInt.toZModPow N a).val := fun a => by
    rw [map_natCast, coe_Qb_eq_algebraMap, rootOfUnityPadicPow, map_pow]
    exact Lagrange.eval_interpolate_at_node _ z.injOn_pow (Finset.mem_range.2 (ZMod.val_lt _))
  refine ⟨P, fun x y a hy e => ?_⟩
  obtain ⟨n, l, rfl⟩ := exists_eq_zeta_pow_of_pow_eq_one (X := X) N hy
  have : X.ζ N ^ n = rootOfUnityPadicPow X N n := by rw [rootOfUnityPadicPow, map_natCast, ZMod.val_natCast_of_lt l]
  rw [← e, this, ← coe_Qb_mul, ← k1_e_add, hP, hP, ← map_sub, ← map_add, norm_zC₂, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
  simp
theorem norm_eval_eq_of_ne_zero_on_sphere {Q : (Qb p)[X]} (h : ∀ z, ‖z‖ = 1 → Q.eval z ≠ 0) {z z' : Qb p} (a : ‖z‖ = 1) (b : ‖z'‖ = 1) : ‖Q.eval z‖ = ‖Q.eval z'‖ := by
  have k : ∀ s : Multiset (Qb p), (∀ r ∈ s, ‖r‖ ≠ 1) → ‖(s.map (z - ·)).prod‖ = ‖(s.map (z' - ·)).prod‖ := fun s => by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons r s ih =>
      intro m
      have := m r (by simp)
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, norm_mul, norm_mul, ih fun r m' => m r (by simp [m']),
        norm_sub_eq_max_of_norm_ne_norm (a ▸ this.symm), norm_sub_eq_max_of_norm_ne_norm (b ▸ this.symm), a, b]
  rw [(IsAlgClosed.splits Q).eval_eq_prod_roots, (IsAlgClosed.splits Q).eval_eq_prod_roots, norm_mul, norm_mul, k _ fun r m e => h r e (isRoot_of_mem_roots m)]
theorem norm_ev_sub_le_mul_norm_ev_sub (ev : PlaceValuesAndConjugacy) (ig : SmallDerivativeBound) (hp : p ≠ 2) {c : AnnulusChart X} (g : c.g = Polynomial.X) {f : X.Ω} (r : f ∈ (Qb p)⟮c.τ 0⟯) (m : ∀ W ∈ c.Y, f ∈ W ∧ ‖X.ev W f‖ = 1)
    {D : Derivation (Qb p) X.Ω X.Ω} (d : D (c.τ 0) = 1) {δ : ℝ} (b : ∀ W ∈ c.Y, ‖X.ev W (c.τ 0 * D f / f)‖ ≤ δ) {W W' : X.ValuationRings} (y : W ∈ c.Y) (y' : W' ∈ c.Y)
    (n : ‖X.ev W (c.τ 0) - X.ev W' (c.τ 0)‖ * p ^ 2 ≤ 1) : ‖X.ev W f - X.ev W' f‖ ≤ δ * ‖X.ev W (c.τ 0) - X.ev W' (c.τ 0)‖ := by
  obtain ⟨P, Q, q, co, rfl⟩ := exists_monic_coprime_aeval_div c.tr r
  have Q0 := aeval_ne_zero_of_transcendental c.tr q.ne_zero
  have nz : ∀ W ∈ c.Y, Q.eval (X.ev W (c.τ 0)) ≠ 0 := fun W y => denom_eval_ne_zero_of_mem_place c.tr y.1 y.2.1 q.ne_zero co (m W y).1
  have ex : ∀ z : Qb p, ‖z‖ = 1 → ∃ W ∈ c.Y, X.ev W (c.τ 0) = z := fun z h => (placesOver_point_nonempty (c := c) ev hp z).imp fun W k => ⟨PP_mono (by simpa [chart_domain_eq_unit_circle c g] using h) k, k.2.2⟩
  have k : ∀ z : Qb p, ‖z‖ = 1 → Q.eval z ≠ 0 ∧ ‖P.eval z‖ = ‖Q.eval z‖ ∧ ‖(derivative P * Q - P * derivative Q).eval z‖ ≤ δ * (‖Q.eval z‖ * ‖Q.eval z‖) := fun z h => by
    obtain ⟨W, y, rfl⟩ := ex z h
    have a := (m W y).2
    have q0 := norm_pos_iff.2 (nz W y)
    rw [(value_aeval_div y.1 y.2.1 P (nz W y)).2, norm_div, div_eq_one_iff_eq q0.ne'] at a
    have p0 : P.eval (X.ev W (c.τ 0)) ≠ 0 := norm_pos_iff.1 (a ▸ q0)
    have P0 := aeval_ne_zero_of_transcendental c.tr (Q := P) fun e => p0 (by simp [e])
    have e : c.τ 0 * D (aeval (c.τ 0) P / aeval (c.τ 0) Q) / (aeval (c.τ 0) P / aeval (c.τ 0) Q) =
        aeval (c.τ 0) (Polynomial.X * (derivative P * Q - P * derivative Q)) / aeval (c.τ 0) (P * Q) := by
      rw [Derivation.leibniz_div, Derivation.map_aeval, Derivation.map_aeval, d]
      simp only [map_mul, map_sub, aeval_X, smul_eq_mul]
      field_simp
    have := b W y
    rw [e, (value_aeval_div y.1 y.2.1 _ (by rw [eval_mul]; exact mul_ne_zero p0 (nz W y))).2, eval_mul, eval_X, eval_mul, norm_div, norm_mul, norm_mul, h, one_mul, a,
      div_le_iff₀ (by positivity)] at this
    exact ⟨nz W y, a, this⟩
  set z' := X.ev W' (c.τ 0)
  have u : ‖z'‖ = 1 := by simpa [chart_domain_eq_unit_circle c g] using y'.2.2
  have q0 : Q.eval z' ≠ 0 := nz W' y'
  have := ig p (C (Q.eval z')⁻¹ * P.comp (Polynomial.X + C z')) (C (Q.eval z')⁻¹ * Q.comp (Polynomial.X + C z')) δ (fun x hx => by
    have h : ‖x + z'‖ = 1 := by rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (u ▸ hx.ne), u, max_eq_right hx.le]
    obtain ⟨-, a1, a2⟩ := k _ h
    rw [norm_eval_eq_of_ne_zero_on_sphere (fun z h => (k z h).1) h u] at a1 a2
    have q1 := norm_pos_iff.2 q0
    refine ⟨by simp [a1, q0], by simp [norm_eval_eq_of_ne_zero_on_sphere (fun z h => (k z h).1) h u, q0], ?_⟩
    rw [← div_le_iff₀ (by positivity), ← norm_mul, ← norm_div] at a2
    refine le_of_eq_of_le (congrArg norm ?_) a2
    simp [derivative_comp]
    field_simp) _ n
  rw [(value_aeval_div y.1 y.2.1 P (nz W y)).2, (value_aeval_div y'.1 y'.2.1 P q0).2]
  simpa [div_div_div_cancel_right₀ q0, q0, inv_mul_eq_div] using this
end
theorem ks_of_w0_re_sg_cz_ig_k1_k2 : W0 → RestrictionSmallCharts → LevelZeroOnSheet → CornerReadOnSheet → SmallDerivativeBound → K1 → K2 → LevelsSplitOnDisc := by
  intro w _ sg cz ig k1 k2 p _ X hp c M t B J V ρ b ε l g ci rc z0 N
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨e, f, ne, he, rf, b1, b2, f0, nf⟩ := k1 p X hp c M t B J V ρ b ε l g ci rc N
  obtain ⟨D, hD⟩ := exists_derivation_parameter_eq_one w.ev hp c.tr
  obtain ⟨r, k, u, r0, hr, hβ, gβ, hk⟩ := k2 p X hp c M f D g rf b1 b2 f0 hD
  obtain ⟨o, cc⟩ := k1_cc (M := M) w.ev hp ci.1 rc
  set β₀ := M.j (c.τ 0 * D f / f)
  have fR : f ∈ c.Rb := r0 ▸ (hr 0).2.1
  have fR' : f⁻¹ ∈ c.Rb := r0 ▸ (hr 0).2.2
  have rp : ∀ m, r m ^ p ^ m = f := fun m => by
    induction m with
    | zero => simpa using r0
    | succ m ih => rw [pow_succ', pow_mul, (hr m).1, ih]
  have ie := (k1_idem ci).eq
  have ip : ε ^ p ^ N = ε := (k1_idem ci).pow_eq (prime_pow_ne_zero₂ N)
  have se : ∀ s : c.G, s.1 ∈ J → s • ε = ε := fun s m => M.inj fun W => by
    by_cases q : W.1 ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b
    · rw [(eval_smul_idempotent_eq_one_or_zero ci s W).1 (smul_mem_sheet_of_mem_sheetGroup ci.1 (inv_mem m) q), (ci.2 W).1 q]
    · rw [(eval_smul_idempotent_eq_one_or_zero ci s W).2 fun q' => q (by simpa using smul_mem_sheet_of_mem_sheetGroup ci.1 m q'), (ci.2 W).2 q]
  set v := e * M.j (r N)⁻¹ with hv
  have sv : ∀ s : c.G, s.1 ∈ J → ε * (M.k (rootOfUnityPadicPow X N (l s + k s)) * s • v) = ε * v := fun s m => by
    have a : M.k (rootOfUnityPadicPow X N (k s)) * s • M.j (r N)⁻¹ = M.j (r N)⁻¹ := by
      rw [smul_j_eq_j_apply M s (hr N).2.2, ← boundedUnramifiedMap_c, ← boundedUnramifiedMap_mul M (const_mem_Rb _) (boundedUnramifiedSubring_smul s.2 (hr N).2.2), map_inv₀, (hk s (o.1 m).2).1 N, ← map_pow, mul_inv,
        ← mul_assoc, ← map_inv₀, ← map_mul]
      exact congrArg M.j (by rw [← rootOfUnityPadicPow, mul_inv_cancel₀ (rootOfUnityPadicPow_ne N _), map_one, one_mul])
    rw [k1_e_add, coe_Qb_mul, map_mul, hv, smul_mul', mul_mul_mul_comm, a, ← mul_assoc, ← mul_assoc ε e.1]
    exact congrArg (· * _) (he s m)
  have vq : v ^ p ^ N = e ^ p ^ N * M.j f⁻¹ := by rw [hv, mul_pow, ← boundedUnramifiedMap_pow M (hr N).2.2, inv_pow, rp]
  obtain ⟨γ, g1, -, g3⟩ := exists_invariant_pow_prime_pow_mul_eq_one w.ex hp (norm_one_completion M).le (norm_G_smul_eq M) N (z := 1 + ε * (v ^ p ^ N - 1)) (by
    rw [add_sub_cancel_left, vq, ← boundedUnramifiedMap_inv M fR fR' f0, ← sub_mul, ← mul_assoc]
    refine le_trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ((boundedUnramifiedMap_norm M fR').2 b2))) (pow_le_pow_right₀ p1.le (by omega)) (by positivity) (norm_nonneg _)) nf)
  have sγ : ∀ s : c.G, s.1 ∈ J → s • γ = γ := fun s m => g3 s (by
    have := congrArg (· ^ p ^ N) (sv s m)
    simp only [mul_pow, ip, coe_Qb_eq_algebraMap, ← map_pow, k1_e_pow, map_one, one_mul] at this
    rw [smul_add, smul_one, smul_mul', se s m, smul_sub, smul_one, smul_pow', mul_sub, this, mul_sub])
  obtain ⟨P, hP⟩ := exists_polynomial_norm_zC_add_eval_sub_le (X := X) N
  set ν := P.eval₂ M.k (v * γ) with hν
  have eν : ∀ W x, M.e W (P.eval₂ M.k x) = P.eval (M.e W x) := fun W x => by
    rw [hom_eval₂, show (M.e W).comp M.k = RingHom.id _ from RingHom.ext (M.ek W), eval₂_id]
  have sν : ∀ s : c.G, s.1 ∈ J → s • ν = P.eval₂ M.k (s • v * γ) := fun s m => by
    have := hom_eval₂ P M.k (MulSemiringAction.toRingHom c.G M.A s) (v * γ)
    rw [show (MulSemiringAction.toRingHom c.G M.A s).comp M.k = M.k from RingHom.ext (smul_k_eq_of_mem_fx_Cs M (o.1 m).2)] at this
    simpa [sγ s m] using this
  let κ : c.G → M.A := fun s => M.k (zC p (l s)) + (s • (u + ν) - (u + ν) + (c.κ s : ℚ_[p]) • β₀)
  obtain ⟨a, β, -, nβ, gβ', q⟩ := ((sg p X hp c M t B J V ρ b).2 ε ci).2.1 κ ((p : ℝ) ^ (-N : ℤ)) ⟨fun s s' m m' => by
      have : κ (s * s') = s • κ s' + κ s := by
        simp only [κ, Subgroup.coe_mul, k1_add rc m m', kummer_kappa_mul c s.2 s'.2, chi_eq_one_of_mem_Fx_Cs (o.1 m).2, map_add, smul_add, smul_sub, mul_smul, smul_k_eq_of_mem_fx_Cs M (o.1 m).2, G_smul_padic_smul_comm,
          gβ s (o.1 m).2, Units.val_one, one_mul, PadicInt.coe_add, add_smul]
        abel
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, this], fun δ d => by
      obtain ⟨S, s1, f1, c1⟩ := cc.2 δ d
      obtain ⟨U, s2, f2, c2⟩ := exists_finite_norm_smul_sub_le M (u + ν) d
      obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt p (show 0 < δ / (‖β₀‖ + 1) by positivity)
      refine ⟨insert (c.τ m) (S ∪ U), Set.insert_subset (tau_mem_unramified w.ev hp m) (Set.union_subset s1 s2), (f1.union f2).insert _, fun s hs i j => ?_⟩
      obtain ⟨x, y⟩ := mem_Fx_insert_iff.1 hs.2
      rw [Fx_union_eq_inf] at y
      have n3 : ‖(c.κ s : ℚ_[p]) • β₀‖ ≤ δ := by
        have : ‖(c.κ s : ℚ_[p])‖ ≤ _ := ((PadicInt.norm_le_pow_iff_mem_span_pow _ m).2 (Ideal.mem_span_singleton.2 ((apply_tau_eq_iff_pow_dvd (kummerCocycle_spec c s.2) m).1 x))).trans hm.le
        rw [le_div_iff₀ (by positivity)] at this
        rw [norm_smul]; nlinarith [norm_nonneg (c.κ s : ℚ_[p])]
      have : ‖κ s‖ ≤ δ := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simpa using c1 s ⟨hs.1, y.1⟩ 0 1) ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (c2 s y.2) n3)))
      fin_cases i <;> fin_cases j <;> simp [this, d.le]⟩ fun s m => (M.nm _ _).2 fun W => by
      by_cases y : W.1 ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b
      · have e1 := (ci.2 W).1 y
        have a1 := congrArg (M.e W) (sv s m)
        have a2 := congrArg (M.e W) g1
        simp only [map_mul, e1, one_mul, M.ek, map_add, map_sub, map_one, map_pow, add_sub_cancel] at a1 a2
        have : κ s = M.k (zC p (l s + k s)) + (s • ν - ν) := by simp only [κ, map_add, (hk s (o.1 m).2).2, smul_add]; abel
        rw [map_mul, e1, one_mul, this, map_add, M.ek, map_sub, sν s m, hν, eν, eν]
        refine hP _ _ _ ?_ (by rw [map_mul, map_mul, ← mul_assoc, a1])
        rw [← a1, mul_pow, coe_Qb_eq_algebraMap, ← map_pow (algebraMap (Qb p) ℂ_[p]), k1_e_pow, map_one, one_mul] at a2
        rw [map_mul, mul_pow, mul_comm, a2]
      · simp [(ci.2 W).2 y]
  have zz := cz p X hp c M t B J V ρ b ε l g ci rc (a - (u + ν)) (β - β₀) ((galoisFixedSubring M).sub_mem gβ' gβ) fun s m => by
    have := q s m
    simp only [κ, smul_sub] at this ⊢
    linear_combination this
  have nb : ∀ W ∈ c.Y, ‖X.ev W (c.τ 0 * D f / f)‖ ≤ p ^ 6 * (p : ℝ) ^ (-N : ℤ) := fun W y => by
    obtain ⟨s, m⟩ := exists_inv_smul_mem_sheet w.ev hp ci.1 ⟨W, y⟩
    let W' : c.Y := ⟨_, smul_mem_Y_of_mem_G (inv_mem s.1.2) y⟩
    have := zz W' m (z0 _ (chartPlaces_subset_placesOver_compl ci.1 W'.2))
    rw [map_sub, sub_eq_zero, ← e_smul_eq_of_mem_fx_Cs M s.2 W' ⟨W, y⟩ (by simp [W']) β₀, gβ s.1 s.2, M.ej _ hβ] at this
    rw [← UniformSpace.Completion.norm_coe, ← this]
    exact (norm_e_le_norm M _ _).trans nβ
  have n1 : ∀ W ∈ c.Y, f ∈ W ∧ ‖X.ev W f‖ = 1 := fun W y => ⟨(b1 W y).1, (b1 W y).2.antisymm (by
    have := congrArg norm (place_ev_mul y.1 (b1 W y).1 (b2 W y).1)
    rw [mul_inv_cancel₀ f0, placeValue_one y.1, norm_one, norm_mul] at this
    exact this.trans_le (mul_le_of_le_one_right (norm_nonneg _) (b2 W y).2))⟩
  refine ⟨e, ne, he, fun W W' y y' d => ?_⟩
  have c1 : ∀ W : c.Y, W.1 ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b → ‖M.e W e ^ p ^ N - X.ev W f‖ ≤ 1 / p ^ (N + 2) := fun W y => by
    have := norm_e_le_norm M W (ε * (e ^ p ^ N - M.j f))
    rw [map_mul, (ci.2 W).1 y, one_mul, map_sub, map_pow, M.ej _ fR] at this
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul this (pow_le_pow_right₀ p1.le (by omega)) (by positivity) (norm_nonneg _)).trans nf
  have c2 : ‖(X.ev W f : ℂ_[p]) - X.ev W' f‖ ≤ 1 / p ^ (N + 2) := by
    rw [← coe_Qb_sub, UniformSpace.Completion.norm_coe]
    refine (norm_ev_sub_le_mul_norm_ev_sub w.ev ig hp g rf n1 hD nb W.2 W'.2 ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p1.le (by omega)) (norm_nonneg _)).trans d)).trans ?_
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) d
    rw [zpow_neg, zpow_natCast]; field_simp; ring
  have e0 : M.e W' e ≠ 0 := norm_pos_iff.1 (ne W' ▸ one_pos)
  obtain ⟨x, x1, x2, -⟩ := exists_invariant_pow_prime_pow_mul_eq_one w.ex hp norm_one.le (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.norm_padicAbsGalois_smul (p := p)) N (z := (M.e W e / M.e W' e) ^ p ^ N) (by
    rw [div_pow, div_sub_one (pow_ne_zero _ e0), norm_div, norm_pow, ne, one_pow, div_one, ← le_div_iff₀ (by positivity),
      show M.e W e ^ p ^ N - M.e W' e ^ p ^ N = M.e W e ^ p ^ N - X.ev W f + ((X.ev W f : ℂ_[p]) - X.ev W' f - (M.e W' e ^ p ^ N - X.ev W' f)) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (c1 W y) ((h1_sub _ _).trans (max_le c2 (c1 W' y')))))
  obtain ⟨n, -, hn⟩ := exists_eq_zeta_pow_of_pow_eq_one (X := X) N ((mul_pow _ _ _).trans x1)
  refine ⟨n, ?_⟩
  rwa [← hn, mul_assoc, div_mul_cancel₀ _ e0, ← one_sub_mul, norm_mul, ne, mul_one, norm_sub_rev]
end ProPGrothendieck.SurfaceActionWeightCriterion
