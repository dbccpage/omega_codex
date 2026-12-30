import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.CommonKernel.LayerHomology

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology Module ProPGrothendieck.MarkedExtensions₂.B IsUltrametricDist
variable {p : ℕ} [Fact p.Prime]
section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℚ_[p] X] [IsUltrametricDist X]
theorem isUltrametricDist_continuousLinearMap₃ : IsUltrametricDist (X →L[ℚ_[p]] X) := isUltrametricDist_of_forall_norm_add_le_max_norm fun a b => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v =>
  (norm_add_le_max _ _).trans (max_le ((a.le_opNorm v).trans (by gcongr; exact le_max_left _ _)) ((b.le_opNorm v).trans (by gcongr; exact le_max_right _ _)))
variable [FiniteDimensional ℚ_[p] X] {a b : End ℚ_[p] X} (ha : ∀ v, ‖a v - v‖ ≤ (p : ℝ)⁻¹ ^ 2 * ‖v‖)
include ha
theorem c6_op : ‖End.toContinuousLinearMap X a - 1‖ ≤ (p : ℝ)⁻¹ ^ 2 := ContinuousLinearMap.opNorm_le_bound _ (by positivity) ha
theorem eq_of_pow_eq_pow_of_near_one (hb : ∀ v, ‖b v - v‖ ≤ (p : ℝ)⁻¹ ^ 2 * ‖v‖) {m : ℕ} (m0 : m ≠ 0) (e : a ^ m = b ^ m) : a = b := by
  have := isUltrametricDist_continuousLinearMap₃ (p := p) (X := X)
  obtain ⟨A, u⟩ := exists_isLog_of_norm_sub_one_le (c6_op ha)
  obtain ⟨B, v⟩ := exists_isLog_of_norm_sub_one_le (c6_op hb)
  have w := isLog_pow u m
  rw [← map_pow, e, map_pow] at w
  have k := tendsto_nhds_unique w (isLog_pow v m)
  simp only [← Nat.cast_smul_eq_nsmul ℚ_[p]] at k
  obtain rfl := smul_right_injective _ (Nat.cast_ne_zero.2 m0) k
  have := norm_log_sub_log_sub_le_half (c6_op ha) (c6_op hb) u v
  rw [sub_self, zero_sub, norm_neg] at this
  exact (End.toContinuousLinearMap X).injective (sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith)))
theorem apply_eq_self_of_log_tendsto_zero {v} (h : Tendsto (fun k : ℕ => ((p : ℚ_[p]) ^ k)⁻¹ • ((a ^ p ^ k) v - v)) atTop (𝓝 0)) : a v = v := by
  have := isUltrametricDist_continuousLinearMap₃ (p := p) (X := X)
  obtain ⟨A, u⟩ := exists_isLog_of_norm_sub_one_le (c6_op ha)
  let S : NonUnitalSubalgebra ℚ_[p] (X →L[ℚ_[p]] X) :=
    { carrier := {B | B v = 0}
      add_mem' := fun {s t} (i : _ = _) (j : _ = _) => show s v + t v = 0 by rw [i, j, add_zero]
      zero_mem' := rfl
      mul_mem' := fun {s t} _ (j : _ = _) => show s (t v) = 0 by rw [j, map_zero]
      smul_mem' := fun t s (j : _ = _) => show t • s v = 0 by rw [j, smul_zero] }
  exact sub_eq_zero.1 (sub_one_mem_of_log_mem S (c6_op ha) u (tendsto_nhds_unique (((ContinuousLinearMap.apply ℚ_[p] X v).continuous.tendsto _).comp u) (h.congr fun k => by rw [Function.comp, ← map_pow]; rfl)))
end
variable {M G : Type} [NormedRing M] [Group G] {ρ : G →* M} (b1 : ∀ e, ‖ρ e‖ ≤ 1)
section
include b1
theorem norm_conj_sub_one_le (c x) : ‖ρ (c⁻¹ * x * c) - 1‖ ≤ ‖ρ x - 1‖ := by
  rw [show ρ (c⁻¹ * x * c) - 1 = ρ c⁻¹ * (ρ x - 1) * ρ c by rw [mul_sub, sub_mul, mul_one, ← map_mul, ← map_mul, ← map_mul, inv_mul_cancel, map_one]]
  simpa using norm_mul_le_mul_of_le (norm_mul_le_mul_of_le (b1 _) le_rfl) (b1 c)
theorem norm_inv_sub_one_le₂ (x) : ‖ρ x⁻¹ - 1‖ ≤ ‖ρ x - 1‖ := by
  rw [norm_sub_rev, show 1 - ρ x⁻¹ = ρ x⁻¹ * (ρ x - 1) by rw [mul_sub, mul_one, ← map_mul, inv_mul_cancel, map_one]]
  simpa using norm_mul_le_mul_of_le (b1 _) le_rfl
variable [IsUltrametricDist M]
theorem norm_mul_sub_one_le₃ {x y a} (u : ‖ρ x - 1‖ ≤ a) (v : ‖ρ y - 1‖ ≤ a) : ‖ρ (x * y) - 1‖ ≤ a := by
  rw [show ρ (x * y) - 1 = (ρ x - 1) * ρ y + (ρ y - 1) by rw [map_mul]; noncomm_ring]
  exact norm_add_le_of_le_ultrametric₃ (by simpa using norm_mul_le_mul_of_le u (b1 y)) v
variable [NormedAlgebra ℚ_[p] M]
theorem c6_add {P : Type} [NormedAddCommGroup P] [NormedSpace ℚ_[p] P] [IsUltrametricDist P] (sm : ∀ e, ‖ρ e - 1‖ ≤ (p : ℝ)⁻¹ ^ 2) (l : G → P) (l1 : l 1 = 0) (cj : ∀ c e, l (c⁻¹ * e * c) = l e) (pw : ∀ e, l (e ^ p) = p • l e)
    (i : ∀ x y a b, b ≤ a → a ≤ (p : ℝ)⁻¹ ^ 2 → ‖ρ x - 1‖ ≤ a → ‖ρ y - 1‖ ≤ b → ‖l (x * y) - l x - l y‖ ≤ p * (a * b)) (x y) : l (x * y) = l x + l y := by
  obtain ⟨r0, r1, r2⟩ := inv_prime_pos_and_le_half (p := p)
  have ad : ∀ {u v : P} {t}, ‖u‖ ≤ t → ‖v‖ ≤ t → ‖u + v‖ ≤ t := fun a b => (norm_add_le_max _ _).trans (max_le a b)
  have H : ∀ k : ℕ, ∀ x y a b, b ≤ a → a ≤ (p : ℝ)⁻¹ ^ 2 → ‖ρ x - 1‖ ≤ a → ‖ρ y - 1‖ ≤ b → ‖l (x * y) - l x - l y‖ ≤ (p : ℝ)⁻¹ ^ k * p * (a * b) := fun k => by
    induction k with
    | zero => simpa using i
    | succ k i =>
      intro x y a b ba ar hx hy
      have c0 : 0 ≤ (p : ℝ)⁻¹ ^ k * p := by positivity
      rw [pow_succ', mul_assoc, mul_assoc, ← mul_assoc _ (p : ℝ)]
      generalize (p : ℝ)⁻¹ ^ k * p = c at *
      have b0 := (norm_nonneg _).trans hy
      have a0 := b0.trans ba
      have a1 : a ≤ 1 := by nlinarith
      have ab : a * b ≤ a := by nlinarith
      have w : ∀ n : ℕ, ∃ w, (x * y) ^ n = x ^ n * y ^ n * w ∧ ‖ρ w - 1‖ ≤ a * b ∧ ‖l w‖ ≤ c * (a * (a * b)) := fun n => by
        induction n with
        | zero => exact ⟨1, by simp, by simp; positivity, by simp [l1]; positivity⟩
        | succ n j =>
          obtain ⟨w, e, u, v⟩ := j
          have yn : ‖ρ (y ^ n) - 1‖ ≤ b := map_pow ρ y n ▸ norm_pow_sub_one_le₆ hy (ba.trans a1) n
          have d : ‖ρ ((x * y ^ n)⁻¹ * (y ^ n * x)) - 1‖ ≤ a * b := by
            rw [show ρ ((x * y ^ n)⁻¹ * (y ^ n * x)) - 1 = ρ (x * y ^ n)⁻¹ * ((ρ (y ^ n) - 1) * (ρ x - 1) - (ρ x - 1) * (ρ (y ^ n) - 1)) by
              rw [show ∀ s t : M, (s - 1) * (t - 1) - (t - 1) * (s - 1) = s * t - t * s from fun _ _ => by noncomm_ring, mul_sub, ← map_mul, ← map_mul, ← map_mul, ← map_mul, inv_mul_cancel, map_one]]
            exact (norm_mul_le_mul_of_le (b1 _) (norm_sub_le_of_le_ultrametric ((norm_mul_le_mul_of_le yn hx).trans_eq (mul_comm _ _)) (norm_mul_le_mul_of_le hx yn))).trans_eq (one_mul _)
          have d' := i _ _ a _ ab ar (yn.trans ba) d
          rw [show y ^ n * ((x * y ^ n)⁻¹ * (y ^ n * x)) = x⁻¹ * y ^ n * x by group, cj, sub_self, zero_sub, norm_neg] at d'
          have u' := (norm_conj_sub_one_le b1 x w).trans u
          refine ⟨y⁻¹ * ((x * y ^ n)⁻¹ * (y ^ n * x) * (x⁻¹ * w * x)) * y, by rw [pow_succ, e]; group, (norm_conj_sub_one_le b1 _ _).trans (norm_mul_sub_one_le₃ b1 d u'), ?_⟩
          rw [cj]
          exact le_of_eq_of_le (congrArg _ (by abel)) (ad (ad (i _ _ a _ ab ar (d.trans ab) u') ((cj x w).symm ▸ v : ‖l (x⁻¹ * w * x)‖ ≤ _)) d')
      obtain ⟨w, e, u, v⟩ := w p
      have t : ∀ z s, s ≤ a → ‖ρ z - 1‖ ≤ s → ‖ρ (z ^ p) - 1‖ ≤ (p : ℝ)⁻¹ * s := fun z s o h => by
        simpa using (norm_pow_prime_pow_sub_le₃ (p := p) (v := 1) h (by simpa using (norm_nonneg _).trans h) (by nlinarith) 1).trans (mul_le_mul_of_nonneg_left h (by positivity))
      have q : c * (a * (a * b)) ≤ (p : ℝ)⁻¹ * ((p : ℝ)⁻¹ * (c * (a * b))) := by nlinarith [mul_nonneg c0 (mul_nonneg a0 b0)]
      have z := ad (ad ((i _ _ a _ ab ar (norm_mul_sub_one_le₃ b1 ((t x a le_rfl hx).trans (by nlinarith)) ((t y b ba hy).trans (by nlinarith))) u).trans q)
        ((i _ _ _ _ (by gcongr) (by nlinarith) (t x a le_rfl hx) (t y b ba hy)).trans_eq (by ring))) (v.trans q)
      rw [← e, pw, pw, pw, show ∀ s t u v w : P, s - t - u + (t - v - w) + u = s - v - w from fun _ _ _ _ _ => by abel, ← nsmul_sub, ← nsmul_sub, ← Nat.cast_smul_eq_nsmul ℚ_[p], norm_smul, Padic.norm_p] at z
      exact le_of_mul_le_mul_left z r0
  rw [← sub_eq_zero, ← sub_sub, ← norm_le_zero_iff]
  exact ge_of_tendsto' (by simpa only [zero_mul] using ((tendsto_pow_atTop_nhds_zero_of_lt_one r0.le (by linarith)).mul_const _).mul_const _) fun k => H k x y _ _ le_rfl le_rfl (sm x) (sm y)
end
variable [NormedAlgebra ℚ_[p] M]
theorem c6_lc {x A} (y : G) (a : laL p (ρ x) A) : laL p (ρ (y * x * y⁻¹)) (ρ y * A * ρ y⁻¹) := ((Tendsto.const_mul (ρ y) a).mul_const (ρ y⁻¹)).congr fun k => by
  rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, ← map_mul, mul_inv_cancel, map_one, ← map_pow, ← map_pow, conj_pow, map_mul, map_mul]
include b1
theorem c6_ad {x A} (a : laL p (ρ x) A) (B : M) : Tendsto (fun k : ℕ => ((p : ℚ_[p]) ^ k)⁻¹ • (ρ (x ^ p ^ k) * B * ρ (x ^ p ^ k)⁻¹ - B)) atTop (𝓝 (A * B - B * A)) := by
  have i : Tendsto (fun n : ℕ => ρ (x ^ p ^ n)⁻¹) atTop (𝓝 1) := tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => (norm_inv_sub_one_le₂ b1 _).trans_eq (by rw [map_pow])) (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_pow_prime_pow_one_of_isLog a)))
  rw [← mul_one (_ - _)]
  refine (((Tendsto.mul_const B a).sub (Tendsto.const_mul B a)).mul i).congr fun n => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_mul_assoc, ← map_pow, show ∀ u v : M, ((u - 1) * B - B * (u - 1)) * v = u * B * v - B * (u * v) from fun u v => by noncomm_ring, ← map_mul, mul_inv_cancel, map_one, mul_one]
theorem c6_abs [IsUltrametricDist M] [FiniteDimensional ℚ_[p] M] [TopologicalSpace G] [IsTopologicalGroup G] (c : Continuous ρ) (T : Submodule ℚ_[p] M) (st : ∀ e, ∀ B ∈ T, ρ e * B * ρ e⁻¹ ∈ T) :
    ∃ (n : ℕ) (ν : G →* Matrix (Fin n) (Fin n) ℚ_[p]), Continuous ν ∧ (∀ e, ∀ A ∈ T, ‖ρ e - 1‖ ≤ (p : ℝ)⁻¹ ^ 2 → laL p (ρ e) A → ν e = 1) ∧ ∀ s s', ∀ m ≠ 0, ‖ρ s - 1‖ ≤ (p : ℝ)⁻¹ ^ 2 → ‖ρ s' - 1‖ ≤ (p : ℝ)⁻¹ ^ 2 →
      ν (s ^ (m : ℕ)) = ν (s' ^ m) → ∃ A ∈ T, laL p (ρ (s * (s' * s⁻¹) * s⁻¹ * (s' * s⁻¹)⁻¹)) A := by
  obtain ⟨r0, r1, r2⟩ := inv_prime_pos_and_le_half (p := p)
  have : IsClosed (T : Set M) := T.closed_of_finiteDimensional
  have : IsUltrametricDist (M ⧸ T) := isUltrametricDist_of_forall_norm_add_le_max_norm fun u v => le_of_forall_pos_le_add fun ε e => by
    obtain ⟨a, rfl, a'⟩ := Submodule.Quotient.norm_mk_lt u e
    obtain ⟨b, rfl, b'⟩ := Submodule.Quotient.norm_mk_lt v e
    exact (Submodule.Quotient.norm_mk_le T (a + b)).trans (norm_add_le_of_le_ultrametric₃ (a'.le.trans (by gcongr; exact le_max_left _ _)) (b'.le.trans (by gcongr; exact le_max_right _ _)))
  let μ : G →* End ℚ_[p] (M ⧸ T) := ⟨⟨fun e => T.mapQ T (LinearMap.mulLeftRight _ (ρ e, ρ e⁻¹)) (st e), by ext; simp⟩, fun _ _ => by ext; exact congrArg T.mkQ (by simp [mul_assoc])⟩
  have mk : ∀ e B, μ e (T.mkQ B) = T.mkQ (ρ e * B * ρ e⁻¹) := fun _ _ => rfl
  have pb : ∀ e, ‖ρ e - 1‖ ≤ (p : ℝ)⁻¹ ^ 2 → ∀ v, ‖μ e v - v‖ ≤ (p : ℝ)⁻¹ ^ 2 * ‖v‖ := fun e h v => le_of_forall_pos_le_add fun ε o => by
    obtain ⟨B, rfl, a⟩ := Submodule.Quotient.norm_mk_lt v o
    refine (Submodule.Quotient.norm_mk_le T (ρ e * B * ρ e⁻¹ - B)).trans ?_
    rw [show ρ e * B * ρ e⁻¹ - B = ((ρ e - 1) * B - B * (ρ e - 1)) * ρ e⁻¹ by rw [show ∀ u v : M, ((u - 1) * B - B * (u - 1)) * v = u * B * v - B * (u * v) from fun u v => by noncomm_ring, ← map_mul, mul_inv_cancel, map_one, mul_one]]
    refine (norm_mul_le_mul_of_le (norm_sub_le_of_le_ultrametric (norm_mul_le_mul_of_le h a.le) ((norm_mul_le_mul_of_le a.le h).trans_eq (mul_comm _ _))) (b1 _)).trans ?_
    have : (p : ℝ)⁻¹ ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have aq : ∀ {x A}, laL p (ρ x) A → ∀ B, Tendsto (fun k : ℕ => ((p : ℚ_[p]) ^ k)⁻¹ • ((μ x ^ p ^ k) (T.mkQ B) - T.mkQ B)) atTop (𝓝 (T.mkQ (A * B - B * A))) := fun a B =>
    ((T.mkQ.continuous_of_finiteDimensional.tendsto _).comp (c6_ad b1 a B)).congr fun k => by rw [← map_pow μ, mk, Function.comp, map_smul, map_sub]
  have sy : ∀ {x y A B}, laL p (ρ x) A → laL p (ρ y) B → ‖ρ y - 1‖ ≤ (p : ℝ)⁻¹ ^ 2 → μ x (T.mkQ B) = T.mkQ B → μ y (T.mkQ A) = T.mkQ A := fun {x y A B} a b h e => apply_eq_self_of_log_tendsto_zero (pb y h) (by
    have : T.mkQ (A * B - B * A) = 0 := tendsto_nhds_unique (aq a B) (tendsto_const_nhds.congr fun k => by rw [End.pow_apply, Function.iterate_fixed e, sub_self, smul_zero])
    have t := aq b A
    rwa [← neg_sub, map_neg, this, neg_zero] at t)
  let V : Submodule ℚ_[p] (M ⧸ T) := ⟨⟨⟨{v | ∀ e, ∀ A ∈ T, ‖ρ e - 1‖ ≤ (p : ℝ)⁻¹ ^ 2 → laL p (ρ e) A → μ e v = v}, fun u v e A m h a => by rw [map_add, u e A m h a, v e A m h a]⟩, fun _ _ _ _ _ => map_zero _⟩,
    fun t _ u e A m h a => by rw [map_smul, u e A m h a]⟩
  let r : G →* End ℚ_[p] V := ⟨⟨fun g => (μ g).restrict fun v u e A m h a => by
    have := u (g⁻¹ * e * g) _ (st g⁻¹ A m) ((norm_conj_sub_one_le b1 _ _).trans h) (by simpa only [inv_inv] using c6_lc g⁻¹ a)
    rw [← End.mul_apply, ← map_mul, show e * g = g * (g⁻¹ * e * g) by group, map_mul, End.mul_apply, this], by ext; simp⟩, fun _ _ => by ext; simp⟩
  have rv : ∀ g (v : V), (r g v).1 = μ g v := fun _ _ => rfl
  let β := finBasis ℚ_[p] V
  refine ⟨_, (LinearMap.toMatrixAlgEquiv β).toMonoidHom.comp r, continuous_matrix fun i j => ?_, fun e A m h a => (congrArg (LinearMap.toMatrixAlgEquiv β) (show r e = 1 from LinearMap.ext fun v => Subtype.ext (v.2 e A m h a))).trans (map_one _),
    fun s s' m m0 h h' e => ?_⟩
  · obtain ⟨B, hB⟩ := T.mkQ_surjective (β j)
    refine (((β.coord i).continuous_of_finiteDimensional).comp (f := fun e => r e (β j)) (continuous_induced_rng.2 ((T.mkQ.continuous_of_finiteDimensional.comp (f := fun e => ρ e * B * ρ e⁻¹) (by fun_prop)).congr fun e => ?_))).congr
      fun e => (LinearMap.toMatrixAlgEquiv_apply β (r e) i j).symm
    exact (mk e B).symm.trans (congrArg _ hB)
  replace e : r s = r s' := eq_of_pow_eq_pow_of_near_one (fun v => pb s h v) (fun v => pb s' h' v) m0 (by rw [← map_pow, ← map_pow]; exact (LinearMap.toMatrixAlgEquiv β).injective e)
  choose! L hL using fun u : M => exists_isLog_of_norm_sub_one_le (p := p) (u := u)
  have lv : ∀ x, ‖ρ x - 1‖ ≤ (p : ℝ)⁻¹ ^ 2 → T.mkQ (L (ρ x)) ∈ V := fun x o y A m u a => sy (hL _ o) a u (by rw [show T.mkQ A = 0 from (Submodule.Quotient.mk_eq_zero T).2 m, map_zero])
  let K : Subgroup G := ⟨⟨⟨{x | ‖ρ x - 1‖ ≤ (p : ℝ)⁻¹ ^ 2 ∧ x ∈ r.ker}, fun u v => ⟨norm_mul_sub_one_le₃ b1 u.1 v.1, mul_mem u.2 v.2⟩⟩, by simp, one_mem _⟩, fun u => ⟨(norm_inv_sub_one_le₂ b1 _).trans u.1, inv_mem u.2⟩⟩
  have lc : ∀ g x, ‖ρ x - 1‖ ≤ (p : ℝ)⁻¹ ^ 2 → T.mkQ (L (ρ (g * x * g⁻¹))) = μ g (T.mkQ (L (ρ x))) := fun g x o =>
    congrArg T.mkQ (tendsto_nhds_unique (hL _ (by simpa only [inv_inv] using (norm_conj_sub_one_le b1 g⁻¹ x).trans o)) (c6_lc g (hL _ o)))
  have kv : ∀ g ∈ K, ∀ v ∈ V, μ g v = v := fun g u v w => congrArg Subtype.val (LinearMap.congr_fun u.2 ⟨v, w⟩)
  have t : s' * s⁻¹ ∈ K := ⟨norm_mul_sub_one_le₃ b1 h' ((norm_inv_sub_one_le₂ b1 _).trans h), show r _ = 1 by rw [map_mul, ← e, ← map_mul, mul_inv_cancel, map_one]⟩
  generalize s' * s⁻¹ = τ at t
  have u : s * τ * s⁻¹ * τ⁻¹ ∈ K := mul_mem ⟨by simpa only [inv_inv] using (norm_conj_sub_one_le b1 s⁻¹ τ).trans t.1, r.normal_ker.conj_mem _ t.2 s⟩ (inv_mem t)
  have w := c6_add (ρ := ρ.comp K.subtype) (fun e => b1 e) (fun e => e.2.1) (fun e => T.mkQ (L (ρ e))) (congrArg T.mkQ (tendsto_nhds_unique (hL _ (one_mem K).1) (show laL p (ρ 1) 0 by rw [map_one]; exact log_one_eq_zero)))
    (fun g x => show T.mkQ (L (ρ (g.1⁻¹ * x * g))) = _ by simpa only [inv_inv] using (lc g.1⁻¹ x x.2.1).trans (kv _ (inv_mem g.2) _ (lv _ x.2.1)))
    (fun x => congrArg T.mkQ (tendsto_nhds_unique (hL _ (x ^ p).2.1) (map_pow ρ x.1 p ▸ isLog_pow (hL _ x.2.1) p))) (fun x y a b ba ar (hx : ‖ρ x - 1‖ ≤ a) (hy : ‖ρ y - 1‖ ≤ b) => by
      have b0 := (norm_nonneg _).trans hy
      have a0 := b0.trans ba
      refine (Submodule.Quotient.norm_mk_le T (L (ρ (x * y)) - L (ρ x) - L (ρ y))).trans ?_
      have e1 := lipschitz_norm_log_sub_log_sub_le (norm_mul_sub_one_le₃ b1 hx (hy.trans ba)) hx (by nlinarith) (hL _ (x * y).2.1) (hL _ x.2.1)
      have e2 := lipschitz_norm_log_sub_log_sub_le (hy.trans ba) (v := 1) (by simpa using a0) (by nlinarith) (hL _ y.2.1) log_one_eq_zero
      have e3 : ‖ρ (x * y) - ρ x‖ ≤ b := by simpa [mul_sub] using norm_mul_le_mul_of_le (b1 x) hy
      have := norm_add_le_of_le_ultrametric₃ (norm_sub_le_of_le_ultrametric (e1.trans (show _ ≤ p * (a * b) by rw [mul_assoc]; gcongr)) (e2.trans (by rw [mul_assoc]; gcongr))) ((norm_mul_le_mul_of_le hx hy).trans (le_mul_of_one_le_left (by positivity) (by nlinarith)))
      exact le_of_eq_of_le (congrArg _ (by rw [map_mul ρ x.1]; noncomm_ring)) this) ⟨_, u⟩ ⟨_, t⟩
  change T.mkQ (L (ρ (s * τ * s⁻¹ * τ⁻¹ * τ))) = T.mkQ (L (ρ (s * τ * s⁻¹ * τ⁻¹))) + T.mkQ (L (ρ τ)) at w
  rw [inv_mul_cancel_right, lc s τ t.1, sy (hL _ t.1) (hL _ h) h (kv _ t _ (lv s h)), right_eq_add] at w
  exact ⟨_, (Submodule.Quotient.mk_eq_zero T).1 w, hL _ u.1⟩
end ProPGrothendieck.SO.F
