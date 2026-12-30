import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise Topology
theorem twisted_invariant_eq_zero {G R C Z ι : Type} [CommRing R] [Field C] [CharZero C] [Fintype ι] (o : ι) (σ : G → ι ≃ ι) (T : G → R →+* R) (k : C →+* R) (E : Z → R →+* C)
    (u : G → R) (x w : ι → R) (β : R) (hk : ∀ s c, T s (k c) = k c) (ek : ∀ W c, E W (k c) = c) (xw : ∀ q, x q * w q = 1) (hx : ∀ s q, u s * T s (x q) = x (σ s q))
    (hβ : ∀ s, u s * T s β = β) (z : ∀ W, E W β = 0) (red : ∀ a, (∀ s, T s a = a) → (∀ W, E W a = 0) → a = 0) (F : Finset Z)
    (fin : ∀ W, ∃ W' ∈ F, ∀ a, (∀ s, T s a = a) → E W a = E W' a) (sep : ∀ W q, E W (x q) ^ Fintype.card ι = E W (x o) ^ Fintype.card ι → E W (x q) = E W (x o)) : β = 0 := by
  classical
  set n := Fintype.card ι with hn
  have hw : ∀ s q, T s (w q) = u s * w (σ s q) := fun s q => by
    have := congrArg (T s) (xw q)
    rw [map_mul, map_one] at this
    linear_combination (-T s (w q)) * xw (σ s q) - T s (w q) * w (σ s q) * hx s q + u s * w (σ s q) * this
  have hN : ∀ s, u s ^ n * T s (∏ q, x q) = ∏ q, x q := fun s => by
    rw [map_prod, hn, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    simp only [hx]
    exact (σ s).prod_comp x
  have hN' : ∀ s, T s (∏ q, w q) = u s ^ n * ∏ q, w q := fun s => by
    rw [map_prod]
    simp only [hw]
    rw [Finset.prod_mul_distrib, (σ s).prod_comp w, Finset.prod_const, Finset.card_univ]
  obtain ⟨y, hy⟩ : ∃ y : ι → R, ∀ q, y q = x q ^ n * ∏ q, w q := ⟨_, fun _ => rfl⟩
  have ty : ∀ s q, T s (y q) = y (σ s q) := fun s q => by rw [hy, hy, map_mul, map_pow, hN', ← hx]; ring
  have ex : ∀ W q, E W (x q) * E W (w q) = 1 := fun W q => by rw [← map_mul, xw, map_one]
  have key : ∀ W, ∃ i, (∀ s, T s i = i) ∧ β * i = 0 ∧ E W i ≠ 0 := fun W => by
    let S := Finset.univ.filter fun r => E W (x r) ≠ E W (x o)
    obtain ⟨P, hP⟩ : ∃ P, P = ∑ q, w q * ∏ r ∈ S, (y q - k (E W (y r))) := ⟨_, rfl⟩
    have tP : ∀ s, T s P = u s * P := fun s => by
      rw [hP, map_sum, Finset.mul_sum, ← (σ s).sum_comp fun q => u s * (w q * ∏ r ∈ S, (y q - k (E W (y r))))]
      simp only [map_mul, map_prod, map_sub, hw, ty, hk, mul_assoc]
    have bP : β * P = 0 := red _ (fun s => by rw [map_mul, tP]; linear_combination P * hβ s) fun W => by rw [map_mul, z, zero_mul]
    have n0 : n ≠ 0 := (Fintype.card_pos_iff.2 ⟨o⟩).ne'
    have w0 : ∀ q, E W (w q) ≠ 0 := fun q => right_ne_zero_of_mul_eq_one (ex W q)
    have eP : E W P = (Finset.univ.filter fun r => E W (x r) = E W (x o)).card * (E W (w o) * ∏ r ∈ S, (E W (y o) - E W (y r))) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter, hP, map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [map_mul, map_prod, map_sub, ek]
      split_ifs with h
      · rw [show E W (w q) = E W (w o) from mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (ex W q)) (by rw [ex, h, ex]),
          show E W (y q) = E W (y o) by rw [hy, hy, map_mul, map_mul, map_pow, map_pow, h]]
      · rw [Finset.prod_eq_zero (i := q) (by simpa [S] using h) (sub_self _), mul_zero]
    refine ⟨P ^ n * ∏ q, x q, fun s => by rw [map_mul, map_pow, tP]; linear_combination P ^ n * hN s, ?_, ?_⟩
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero n0
      rw [hm, pow_succ]; linear_combination (P ^ m * ∏ q, x q) * bP
    · rw [map_mul, map_pow, map_prod, eP]
      refine mul_ne_zero (pow_ne_zero _ (mul_ne_zero (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨o, by simp⟩)) (mul_ne_zero (w0 o) (Finset.prod_ne_zero_iff.2 fun r hr e => ?_))))
        (Finset.prod_ne_zero_iff.2 fun q _ => left_ne_zero_of_mul_eq_one (ex W q))
      rw [sub_eq_zero, hy, hy, map_mul, map_mul, map_pow, map_pow] at e
      exact (Finset.mem_filter.1 hr).2 (sep W r (mul_right_cancel₀ (by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun q _ => w0 q) e).symm)
  choose i i1 i2 i3 using key
  have h0 : ∏ W ∈ F, (k (E W (i W)) - i W) = 0 := red _ (fun s => by simp only [map_prod, map_sub, hk, i1]) fun W => by
    obtain ⟨W', m, e⟩ := fin W
    rw [map_prod]
    exact Finset.prod_eq_zero m (by rw [map_sub, ek, e _ (i1 W'), sub_self])
  have h1 : ∀ F : Finset Z, β * ∏ W ∈ F, (k (E W (i W)) - i W) = β * k (∏ W ∈ F, E W (i W)) := fun F => by
    induction F using Finset.induction_on with
    | empty => simp
    | insert a F n ih =>
      rw [Finset.prod_insert n, Finset.prod_insert n, map_mul]
      linear_combination (k (E a (i a)) - i a) * ih - k (∏ W ∈ F, E W (i W)) * i2 a
  have h2 := h1 F
  rw [h0, mul_zero] at h2
  exact (((Finset.prod_ne_zero_iff.2 fun W _ => i3 W).isUnit.map k).mul_left_eq_zero).1 h2.symm
section
variable {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
include hp
theorem eq_of_pow_eq_of_norm_sub_one_le {u v : ℂ_[p]} (hu : ‖u - 1‖ ≤ (p : ℝ)⁻¹) (hv : ‖v - 1‖ ≤ (p : ℝ)⁻¹) {n : ℕ} (n0 : n ≠ 0) (e : u ^ n = v ^ n) : u = v := by
  obtain ⟨e1, e2⟩ := ex_holds₂ p ℂ_[p] hp (by simp)
  have sm : ∀ (a : ℂ_[p]) (m : ℕ), ‖a‖ ≤ (p : ℝ)⁻¹ → ‖m * a‖ ≤ (p : ℝ)⁻¹ := fun a m h => by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ m)).trans h
  have pw : ∀ (a : ℂ_[p]) (m : ℕ), ‖a‖ ≤ (p : ℝ)⁻¹ → exp (m * a) = exp a ^ m := fun a m h => by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, (e1 _ _ (sm a m h) h).2.2 (Commute.all _ _), ih, pow_succ]
  obtain ⟨a, ha, rfl⟩ := e2 u hu
  obtain ⟨b, hb, rfl⟩ := e2 v hv
  have := (e1 _ _ (sm a n ha) (sm b n hb)).2.1
  rw [pw a n ha, pw b n hb, e, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero] at this
  rw [mul_left_cancel₀ (Nat.cast_ne_zero.2 n0) this]
variable {X : ClosedCurveField p} {k : AnnulusChart X} (M : CompletedChartRing k) {f : X.Ω} (fR : f ∈ k.Rb) (f0 : f ≠ 0)
include fR f0
theorem dvd_exp_entry_sub_one {x : Matrix (Fin 1) (Fin 1) M.A} (h : ∀ i j, ‖x i j‖ ≤ (p : ℝ)⁻¹) (d : M.j f ∣ x 0 0) : M.j f ∣ exp x 0 0 - 1 := by
  have n := (Mx.le_iff (n := Fin 1) x (by positivity)).2 h
  have s := ((ex_holds₂ p (Mx (Fin 1) M.A) hp (Mx.one_le (norm_one_completion M).le)).1 x x n n).1.tendsto_sum_nat
  have c : Continuous fun y : Mx (Fin 1) M.A => y 0 0 - 1 := by
    show Continuous fun y : Matrix (Fin 1) (Fin 1) M.A => y 0 0 - 1
    fun_prop
  refine (isClosed_setOf_chartElement_dvd ev_holds₂ chart_maximumPrinciple_holds hp M fR f0).mem_of_tendsto ((c.tendsto _).comp (s.comp (tendsto_add_atTop_nat 1))) (.of_forall fun m => ?_)
  show M.j f ∣ (∑ i ∈ Finset.range (m + 1), ((i.factorial : ℚ_[p])⁻¹ • x ^ i : Matrix _ _ _)) 0 0 - 1
  rw [Finset.sum_range_succ', Matrix.add_apply, Matrix.sum_apply]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, Matrix.one_apply_eq, add_sub_cancel_right]
  refine Finset.dvd_sum fun i _ => ?_
  rw [Matrix.smul_apply, pow_succ, Matrix.mul_apply, Fin.sum_univ_one, Algebra.smul_def]
  exact (d.mul_left _).mul_left _
theorem dvd_of_invariant_mod_of_vanishing_at_zeros {J : Subgroup X.Au} (o : IsOpenUnramifiedOnChart J k) (fx : ∀ s ∈ J, s f = f) (un : ∀ W : k.Y, X.ev W f = 0 → PadicSimpsonCocycles.IsUniformiserIn X {x | ∀ s ∈ J, s x = x} W f)
    (a : M.A) (h : ∀ s : k.G, s.1 ∈ J → M.j f ∣ s • a - a) (z : ∀ W : k.Y, X.ev W f = 0 → M.e W a = 0) : M.j f ∣ a := by
  choose! c hc using h
  obtain ⟨D1, D2⟩ := dv_holds p X hp k M J o f fR f0 fx
  have sf : ∀ s : k.G, s.1 ∈ J → s • M.j f = M.j f := fun s h => by rw [smul_j_eq_j_apply M s fR, fx _ h]
  obtain ⟨C, C0, lo⟩ := exists_norm_le_mul_norm_chartElement_mul padicSimpson_w0 p X hp k M f fR f0
  obtain ⟨b, hb⟩ := D1 c a ⟨fun s s' h h' => by
      have : c (s * s') = s • c s' + c s := by
        refine mul_left_cancel_j_of_mem_rb ev_holds₂ (normOffFiniteFibres_of_hypothesis padicSimpson_w0) hp M fR f0 ?_
        rw [← hc _ (mul_mem h h'), mul_add, ← hc s h]
        conv_rhs => rw [← sf s h, ← smul_mul', ← hc s' h']
        rw [mul_smul, smul_sub]; ring
      simp only [this]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply], fun δ hδ => by
      obtain ⟨S, s1, s2, s3⟩ := exists_finite_norm_smul_sub_le M a (ε := δ / (C + 1)) (by positivity)
      refine ⟨S, s1, s2, fun s h i j => ?_⟩
      have : ‖c s‖ ≤ δ := by
        refine (lo _).trans ?_
        rw [← hc s h.1]
        calc _ ≤ (C + 1) * (δ / (C + 1)) := by gcongr; exacts [by linarith, s3 s h.2]
          _ = δ := by field_simp
      fin_cases i <;> fin_cases j <;> simp [hδ.le, this]⟩ fun s h => (hc s h).symm
  have := D2 (a - M.j f * b) (fun s h => by
    rw [smul_sub, smul_mul' s (M.j f), sf s h]
    linear_combination (M.j f) * hb s h + hc s h) fun W e => ⟨by rw [map_sub, z W e, map_mul, M.ej _ fR, e]; simp, un W e⟩
  simpa using dvd_add this (dvd_mul_right (M.j f) b)
theorem dvd_of_twisted_invariant_of_vanishing {J : Subgroup X.Au} (o : IsOpenUnramifiedOnChart J k) (fx : ∀ s ∈ J, s f = f) (un : ∀ W : k.Y, X.ev W f = 0 → PadicSimpsonCocycles.IsUniformiserIn X {x | ∀ s ∈ J, s x = x} W f)
    (ψ : X.Au → ℂ_[p]) (mu : ∀ s ∈ J, ∀ s' ∈ J, ψ (s * s') = ψ s * ψ s') (nr : ∀ s ∈ J, ‖ψ s - 1‖ ≤ (p : ℝ)⁻¹) {d d' : M.A} (dd : d * d' = 1) (nd : ‖d - 1‖ ≤ (p : ℝ)⁻¹)
    {T : Set X.Ω} (fT : T.Finite) (hd : ∀ s : k.G, s.1 ∈ J ⊓ X.PointwiseFixingSubgroup T → M.j f ∣ M.k (ψ s) * s • d - d)
    (β : M.A) (h : ∀ s : k.G, s.1 ∈ J → M.j f ∣ M.k (ψ s) * s • β - β) (z : ∀ W : k.Y, X.ev W f = 0 → M.e W β = 0) : M.j f ∣ β := by
  classical
  have le : J ≤ k.G := o.1.trans inf_le_left
  have p1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have := finiteIndex_Fx_subgroupOf ev_holds₂ hp k.tr le fT
  have := Fintype.ofFinite (J ⧸ (X.PointwiseFixingSubgroup T).subgroupOf J)
  let i := Subgroup.inclusion le
  let I : Ideal M.A := Ideal.span {M.j f}
  let m := Ideal.Quotient.mk I
  have me : ∀ a b, m a = m b ↔ M.j f ∣ a - b := fun a b => Ideal.Quotient.eq.trans Ideal.mem_span_singleton
  have sk : ∀ (s : J) c, i s • M.k c = M.k c := fun s c => smul_k_eq_of_mem_fx_Cs M (o.1 s.2).2 c
  let τ : J → M.A ⧸ I →+* M.A ⧸ I := fun s => Ideal.quotientMap I (MulSemiringAction.toRingHom k.G M.A (i s)) (Ideal.span_le.2 (by
    rintro _ rfl
    show i s • M.j f ∈ I
    rw [smul_j_eq_j_apply M _ fR, show (i s).1 f = f from fx _ s.2]
    exact Ideal.mem_span_singleton_self _))
  have τm : ∀ s a, τ s (m a) = m (i s • a) := fun s a => rfl
  let E : {W : k.Y // X.ev W f = 0} → M.A ⧸ I →+* ℂ_[p] := fun W => Ideal.Quotient.lift I (M.e W.1) fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
    rw [map_mul, M.ej _ fR, W.2]; simp
  have Em : ∀ W a, E W (m a) = M.e W.1 a := fun W a => rfl
  have ψ0 : ∀ s ∈ J, ψ s ≠ 0 := fun s h e => ((nr s h).trans_lt p1).ne (by simp [e])
  obtain ⟨F, hF⟩ : ∃ F : J → M.A ⧸ I, ∀ g, F g = m (M.k (ψ g) * i g • d) := ⟨_, fun _ => rfl⟩
  have F1 : ∀ s g : J, m (M.k (ψ s)) * τ s (F g) = F (s * g) := fun s g => by
    rw [hF, hF, τm, ← map_mul, smul_mul', sk, map_mul i, mul_smul, Subgroup.coe_mul, mu _ s.2 _ g.2, map_mul M.k, mul_assoc]
  have F2 : ∀ g n : J, n.1 ∈ X.PointwiseFixingSubgroup T → F (g * n) = F g := fun g n hn => by
    rw [← F1, (hF n).trans ((me _ _).2 (hd (i n) ⟨n.2, hn⟩)), τm, hF, map_mul]
  have F3 : ∀ W g, ‖E W (F g) - 1‖ ≤ (p : ℝ)⁻¹ := fun W g => by
    have a := (norm_e_le_norm M W.1 _).trans ((norm_G_smul_le M (i g) _).trans nd)
    rw [smul_sub, smul_one, map_sub, map_one] at a
    rw [hF, Em, map_mul, M.ek, show ∀ x y : ℂ_[p], x * y - 1 = (x - 1) * (y - 1) + ((x - 1) + (y - 1)) from fun x y => by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (nr _ g.2) a)))
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((nr _ g.2).trans p1.le)).trans a
  obtain ⟨Z, fZ, hZ⟩ := exists_finite_orbits_cover_zeros ev_holds₂ hp o f0
  have fZ' : {W : {W : k.Y // X.ev W f = 0} | W.1.1 ∈ Z}.Finite := fZ.preimage (Subtype.val_injective.comp Subtype.val_injective).injOn
  rw [← sub_zero β, ← me, map_zero]
  refine twisted_invariant_eq_zero (ι := J ⧸ (X.PointwiseFixingSubgroup T).subgroupOf J) (QuotientGroup.mk 1) (fun s => MulAction.toPerm s) τ (m.comp M.k) E (fun s => m (M.k (ψ s))) (fun q => F q.out)
    (fun q => m (M.k (ψ q.out)⁻¹ * i q.out • d')) _ (fun s c => (τm _ _).trans (congrArg m (sk s c))) (fun W c => M.ek _ _) (fun q => ?_) (fun s q => ?_) (fun s => ?_)
    (fun W => z W.1 W.2) (fun a ha za => ?_) fZ'.toFinset (fun W => ?_) fun W q e => eq_of_pow_eq_of_norm_sub_one_le hp (F3 _ _) (F3 _ _) Fintype.card_ne_zero e
  · rw [hF, ← map_mul, mul_mul_mul_comm, ← smul_mul', dd, smul_one, ← map_mul, mul_inv_cancel₀ (ψ0 _ q.out.2)]; simp
  · obtain ⟨n, e⟩ := QuotientGroup.mk_out_eq_mul ((X.PointwiseFixingSubgroup T).subgroupOf J) (s * q.out)
    rw [F1, ← F2 _ n n.2, ← e, MulAction.toPerm_apply, ← smul_eq_mul, MulAction.Quotient.coe_smul_out]
  · rw [τm, ← map_mul, me]; exact h (i s) s.2
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (dvd_of_invariant_mod_of_vanishing_at_zeros hp M fR f0 o fx un a (fun s hs => (me _ _).1 (ha ⟨s, hs⟩)) fun W e => za ⟨W, e⟩))
  · obtain ⟨_, w, s, hs, rfl⟩ := hZ W.1 W.1.2 W.2
    have e : X.ev (s • W.1.1) f = 0 := (congrArg _ (fx s hs).symm).trans ((ev_smul_apply_of_fixes_c W.1.2.1 (mem_Fx_Cs_iff.1 (o.1 hs).2) (mem_valuationSubring_of_mem_Rb fR W.1)).trans W.2)
    refine ⟨⟨⟨_, smul_mem_Y_of_mem_G (le hs) W.1.2⟩, e⟩, fZ'.mem_toFinset.2 w, fun a ha => ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    conv_rhs => rw [← ha ⟨s, hs⟩]
    exact (e_smul_eq_of_mem_fx_Cs M (s := i ⟨s, hs⟩) (o.1 hs).2 _ _ rfl a).symm
end
end ProPGrothendieck.HyperbolicCurves
