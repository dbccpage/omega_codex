import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.LocalEulerCharacteristic.CocycleCount
noncomputable section
namespace ArtinSoluble.LocEuler
open Filter Topology Function IsUltrametricDist
variable {L Γ : Type} [NormedField L] [IsUltrametricDist L] {p ℓ : ℕ} [hℓ : Fact ℓ.Prime]

theorem norm_add_le_of_le_of_le₄ {E : Type} [SeminormedAddGroup E] [IsUltrametricDist E] {x y : E} {r : ℝ} (a : ‖x‖ ≤ r) (b : ‖y‖ ≤ r) :
    ‖x + y‖ ≤ r := (norm_add_le_max _ _).trans (max_le a b)

theorem norm_eq_one {w : L} (h : ‖w - 1‖ < 1) : ‖w‖ = 1 := by
  simpa [h.le] using norm_add_eq_max_of_norm_ne_norm (x := w - 1) (y := 1) (by simpa using h.ne)

theorem pow_approx {w : L} (h : ‖w - 1‖ < 1) (n : ℕ) : ‖n * (w - 1) - (w ^ n - 1)‖ ≤ ‖w - 1‖ * ‖w - 1‖ := by
  induction n with
  | zero => simp; positivity
  | succ n ih =>
    rw [show (n + 1 : ℕ) * (w - 1) - (w ^ (n + 1) - 1) = w * (n * (w - 1) - (w ^ n - 1)) + -n * ((w - 1) * (w - 1)) by
      push_cast; ring]
    refine norm_add_le_of_le_of_le₄ (by rwa [norm_mul, norm_eq_one h, one_mul]) ?_
    rw [norm_mul, norm_mul, norm_neg]
    exact mul_le_of_le_one_left (by positivity) (norm_natCast_le_one L n)

theorem eq_one_of_pow {w : L} (h : ‖w - 1‖ < ‖(p : L)‖) (e : w ^ p = 1) : w = 1 := by
  have := pow_approx (h.trans_le (norm_natCast_le_one L p)) p
  rw [e, sub_self, sub_zero, norm_mul] at this
  by_contra ne
  exact h.not_ge (le_of_mul_le_mul_right this (norm_pos_iff.2 (sub_ne_zero.2 ne)))

open Polynomial in
theorem exists_root [IsAlgClosed L] (p0 : p ≠ 0) (u : L) : ∃ w : L, w ^ p = u ∧ ‖(p : L)‖ * ‖w - 1‖ ≤ ‖u - 1‖ := by
  by_cases h : u = 1
  · exact ⟨1, by simp [h]⟩
  have s := IsAlgClosed.splits (X ^ p - C u)
  obtain ⟨w, hw, k⟩ := exists_norm_multiset_sum_le (X ^ p - C u).roots (f := fun z => 1 / (1 - z))
  rw [← s.eval_derivative_div_eval_of_ne_zero (by simpa [sub_eq_zero] using Ne.symm h)] at k
  have e : w ^ p = u := by simpa [sub_eq_zero] using isRoot_of_mem_roots (hw (s.roots_ne_zero (by simpa)))
  have w1 : w ≠ 1 := fun k => h (by simp [← e, k])
  have k : ‖(p : L)‖ / ‖u - 1‖ ≤ 1 / ‖w - 1‖ := by simpa [derivative_X_pow, norm_sub_rev] using k
  rw [div_le_div_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 h)) (norm_pos_iff.2 (sub_ne_zero.2 w1)), one_mul] at k
  exact ⟨w, e, k⟩

variable [Group Γ] [Fintype Γ] [MulSemiringAction Γ L]

structure Coord (Φ : L →+ Γ → ℚ_[ℓ]) (a b : ℝ) : Prop where
  a_pos : 0 < a
  b_pos : 0 < b
  equiv : ∀ g x h, Φ (g • x) h = Φ x (g⁻¹ * h)
  lower : ∀ x, ‖x‖ ≤ a * ‖Φ x‖
  upper : ∀ x, ‖Φ x‖ ≤ b * ‖x‖
  dense : ∀ f : Γ → ℚ, ∃ x, ∀ g, Φ x g = f g

theorem exists_coord [FaithfulSMul Γ L] (iso : ∀ (g : Γ) (x : L), ‖g • x‖ = ‖x‖) (j : FixedPoints.subfield Γ L →+* ℚ_[ℓ])
    (hj : ∀ x, ‖j x‖ = ‖(x : L)‖) : ∃ (Φ : L →+ Γ → ℚ_[ℓ]) (a b : ℝ), Coord Φ a b := by
  classical
  let e := FixedPoints.toAlgAutMulEquiv Γ L
  obtain ⟨B, θ, hB⟩ : ∃ (B : Module.Basis Γ (FixedPoints.subfield Γ L) L) (θ : L), ∀ g, B g = g • θ :=
    ⟨(IsGalois.normalBasis _ L).reindex e.toEquiv.symm, _, fun g =>
      (Module.Basis.reindex_apply _ _ _).trans (IsGalois.normalBasis_apply _)⟩
  choose y hy using fun g => ((Algebra.traceForm (FixedPoints.subfield Γ L) L).toDual (traceForm_nondegenerate _ _)).surjective (B.coord g)
  refine ⟨.mk' (fun x g => j (B.repr x g)) fun _ _ => by ext; simp, ‖θ‖ + 1, ‖y‖ + 1, by positivity, by positivity,
    fun g x h => congrArg j ?_, fun x => ?_, fun x => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun g => ?_, fun f => ?_⟩
  · have : B.coord h ∘ₗ (e g).toLinearMap = B.coord (g⁻¹ * h) := B.ext fun i => by
      have : e g (B i) = B (g * i) := by rw [hB, hB, mul_smul]; rfl
      simp [this, Finsupp.single_apply, eq_inv_mul_iff_mul_eq]
    exact congr($this x)
  · conv_lhs => rw [← B.sum_repr x]
    refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun g _ => ?_
    change ‖(B.repr x g : L) * B g‖ ≤ _
    rw [norm_mul, hB, iso, ← hj, mul_comm]
    exact mul_le_mul (by simp) (norm_le_pi_norm (fun g => j (B.repr x g)) g) (by positivity) (by positivity)
  · have : Algebra.trace _ L (y g * x) = B.repr x g := congr($(hy g) x)
    rw [AddMonoidHom.mk'_apply, hj, ← this]
    refine (congrArg norm (trace_eq_sum_automorphisms (K := FixedPoints.subfield Γ L) (y g * x))).trans_le
      (norm_sum_le_of_forall_le_of_nonneg (by positivity) (e.surjective.forall.2 fun s _ => (iso s _).trans_le ?_))
    rw [norm_mul]; gcongr; linarith [norm_le_pi_norm y g]
  · obtain ⟨x, hx⟩ := B.equivFun.surjective fun g => f g
    exact ⟨x, fun g => (congrArg j (congrFun hx g)).trans (map_ratCast j _)⟩

variable {Φ : L →+ Γ → ℚ_[ℓ]} {a b : ℝ}

omit [IsUltrametricDist L] in
theorem Coord.small (c : Coord Φ a b) {ε : ℝ} (h : 0 < ε) :
    ∃ (Φ : L →+ Γ → ℚ_[ℓ]) (a b : ℝ), Coord Φ a b ∧ a < ε ∧ b * (a * a) ≤ ε := by
  have := c.a_pos; have := c.b_pos
  obtain ⟨q, q0, hq⟩ : ∃ q : ℚ, q ≠ 0 ∧ ‖(q : ℚ_[ℓ])‖ < min (ε / a) (ε / (b * (a * a))) := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (x := min (ε / a) (ε / (b * (a * a)))) (by positivity) (Padic.norm_p_lt_one (p := ℓ))
    exact ⟨ℓ ^ n, by simp [hℓ.1.ne_zero], by rwa [Rat.cast_pow, Rat.cast_natCast, norm_pow]⟩
  have q1 : 0 < ‖(q : ℚ_[ℓ])‖ := norm_pos_iff.2 (by simpa)
  rw [lt_min_iff, lt_div_iff₀ (by positivity), lt_div_iff₀ (by positivity)] at hq
  refine ⟨(q : ℚ_[ℓ])⁻¹ • Φ, ‖(q : ℚ_[ℓ])‖ * a, ‖(q : ℚ_[ℓ])‖⁻¹ * b, ⟨by positivity, by positivity, by simp [c.equiv],
    fun x => (c.lower x).trans_eq ?_, fun x => ?_, fun f => (c.dense fun g => q * f g).imp fun x h g => by simp [h, q0]⟩,
    hq.1, le_trans (le_of_eq (by field_simp)) hq.2.le⟩
  · rw [AddMonoidHom.smul_apply, norm_smul, norm_inv]; field_simp
  · rw [AddMonoidHom.smul_apply, norm_smul, norm_inv, mul_assoc]; gcongr; exact c.upper x

theorem exists_red (ℓ d : ℕ) [Fact ℓ.Prime] : ∃ r : ℚ_[ℓ] → ZMod (ℓ ^ d), (∀ n : ℕ, r n = n) ∧
    (∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → r (x + y) = r x + r y) ∧ ∀ x, ‖x‖ ≤ 1 → (r x = 0 ↔ ‖x‖ ≤ (ℓ : ℝ) ^ (-d : ℤ)) := by
  obtain ⟨r, h⟩ : ∃ r : ℚ_[ℓ] → ZMod (ℓ ^ d), ∀ x : ℤ_[ℓ], r x = PadicInt.toZModPow d x :=
    ⟨fun x => if h : ‖x‖ ≤ 1 then PadicInt.toZModPow d ⟨x, h⟩ else 0, fun x => dif_pos x.2⟩
  have l {x : ℚ_[ℓ]} (h : ‖x‖ ≤ 1) : ∃ y : ℤ_[ℓ], y = x := ⟨⟨x, h⟩, rfl⟩
  refine ⟨r, fun n => by simpa using h n, fun x y a b => ?_, fun x a => ?_⟩
  · obtain ⟨x, rfl⟩ := l a; obtain ⟨y, rfl⟩ := l b
    rw [← PadicInt.coe_add, h, h, h, map_add]
  · obtain ⟨x, rfl⟩ := l a
    rw [h, ← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]; rfl

theorem Coord.unitData (c : Coord Φ a b) (hn : ∀ n : ℕ, ‖(n : L)‖ = ‖(n : ℚ_[ℓ])‖) (ha : a < ‖(p : L)‖)
    (hb : b * (a * a) ≤ ‖(p : L)‖) {d : ℕ} (hd : ‖(p : L)‖ = (ℓ : ℝ) ^ (-d : ℤ))
    (root : ∀ u : L, ‖u - 1‖ ≤ a * ‖(p : L)‖ → ∃ w, w ^ p = u ∧ ‖w - 1‖ ≤ a) :
    ∃ U ϖ lg, UnitData p (Act.units Γ L) (reg (ZMod (ℓ ^ d))) U ϖ lg := by
  have a0 := c.a_pos; have b0 := c.b_pos
  have p1 := norm_natCast_le_one L p
  have sm {x} (h : ‖Φ x‖ ≤ 1) : ‖x‖ ≤ a := (c.lower x).trans (mul_le_of_le_one_right a0.le h)
  have one {w : L} (h : ‖w - 1‖ ≤ a) : ‖w‖ = 1 := norm_eq_one (by linarith)
  have un {w : L} (h : ‖w - 1‖ ≤ a) : ∃ u : Additive Lˣ, u.toMul = w :=
    ⟨.ofMul (.mk0 w (norm_ne_zero_iff.1 (by simp [one h]))), rfl⟩
  have err {x y z : L} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ a) (h : ‖z‖ ≤ ‖x‖ * ‖y‖) : ‖Φ z‖ ≤ ‖(p : L)‖ :=
    ((c.upper z).trans (mul_le_mul_of_nonneg_left (h.trans (by gcongr)) b0.le)).trans hb
  have mul (u v : Additive Lˣ) : Φ ((u + v).toMul - 1) =
      Φ (u.toMul - 1) + Φ (v.toMul - 1) + Φ ((u.toMul - 1) * (v.toMul - 1)) := by
    rw [← map_add, ← map_add, toMul_add, Units.val_mul]; congr 1; ring
  let U : AddSubgroup (Additive Lˣ) :=
    { carrier := {u | ‖Φ (u.toMul - 1)‖ ≤ 1}
      zero_mem' := by simp
      add_mem' := fun {u v} hu hv => (congrArg norm (mul u v)).trans_le
        (norm_add_le_of_le_of_le₄ (norm_add_le_of_le_of_le₄ hu hv) ((err (sm hu) (sm hv) (norm_mul_le _ _)).trans p1))
      neg_mem' := fun {u} hu => by
        have : ((-u).toMul - 1 : L) = -(u.toMul - 1) + (u.toMul - 1) * (u.toMul - 1) / u.toMul := by
          rw [toMul_neg, Units.val_inv_eq_inv_val]; field_simp; ring
        rw [Set.mem_setOf_eq, this, map_add, map_neg]
        exact norm_add_le_of_le_of_le₄ ((norm_neg _).trans_le hu) ((err (sm hu) (sm hu) (by simp [one (sm hu)])).trans p1) }
  obtain ⟨r, r0, r1, r2⟩ := exists_red ℓ d
  rw [← hd] at r2
  have co {f : Γ → ℚ_[ℓ]} {t} (h : ‖f‖ ≤ t) (g) : ‖f g‖ ≤ t := (norm_le_pi_norm f g).trans h
  have l0 : 0 < ‖(ℓ : L)‖ := by rw [hn, norm_pos_iff]; exact_mod_cast hℓ.1.ne_zero
  obtain ⟨ϖ, hϖ⟩ : ∃ u : Additive Lˣ, (u.toMul : L) = (ℓ : L)⁻¹ := ⟨.ofMul (.mk0 _ (inv_ne_zero (norm_pos_iff.1 l0))), rfl⟩
  have l1 : 1 < ‖(ϖ.toMul : L)‖ := by rw [hϖ, norm_inv, one_lt_inv₀ l0, hn]; exact Padic.norm_p_lt_one
  have eq (g u h) : Φ ((Act.units Γ L g u).toMul - 1) h = Φ (u.toMul - 1) (g⁻¹ * h) := by
    rw [← c.equiv, smul_sub, smul_one]; rfl
  have ext {u v : Additive Lˣ} (h : (u.toMul : L) = v.toMul) : u = v := Units.ext h
  refine ⟨U, ϖ, fun u g => r (Φ (u.toMul - 1) g), fun g u hu => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun h => ?_,
    fun g u _ => funext fun h => congrArg r (eq g u h), fun u hu v hv => funext fun g => ?_, fun f => ?_, fun u hu e => ?_,
    fun u hu e => ext (eq_one_of_pow ((sm hu).trans_lt ha) congr((Additive.toMul $e).1)), fun g => ext ?_, fun n h => ?_, ?_⟩
  · rw [eq]; exact co hu _
  · have := co (err (sm hu) (sm hv) (norm_mul_le _ _)) g
    simp only [mul, Pi.add_apply]
    rw [r1 _ _ (norm_add_le_of_le_of_le₄ (co hu g) (co hv g)) (this.trans p1), r1 _ _ (co hu g) (co hv g), (r2 _ (this.trans p1)).2 this, add_zero]
  · obtain ⟨x, hx⟩ := c.dense fun g => (f g).val
    simp only [Rat.cast_natCast] at hx
    rw [← add_sub_cancel_right x 1] at hx
    have : ‖Φ (x + 1 - 1)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun g => hx g ▸ norm_natCast_le_one _ _
    obtain ⟨u, hu⟩ := un (sm this)
    rw [← hu] at this hx
    exact ⟨u, this, funext fun g => by simp only [hx, r0, ZMod.natCast_zmod_val]⟩
  · have h : ‖Φ (u.toMul - 1)‖ ≤ ‖(p : L)‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun g => (r2 _ (co hu g)).1 (congrFun e g)
    obtain ⟨w, w1, w2⟩ := root u.toMul ((c.lower _).trans (by gcongr))
    have := norm_add_le_of_le_of_le₄ (err w2 w2 (pow_approx (by linarith) p)) h
    rw [← map_add, w1, sub_add_cancel, ← nsmul_eq_mul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[ℓ], norm_smul, ← hn,
      mul_le_iff_le_one_right (a0.trans ha)] at this
    obtain ⟨w, rfl⟩ := un w2
    exact ⟨w, this, ext w1⟩
  · rw [Act.units_apply, hϖ]
    change MulSemiringAction.toRingHom Γ L g _ = _
    rw [map_inv₀, map_natCast]
  · exact (zpow_eq_one_iff_right₀ (norm_nonneg _) l1.ne').1 (by simpa using one (sm h))
  · let A : Set (Additive Lˣ) := {u | 1 ≤ ‖(u.toMul : L)‖ ∧ ‖(u.toMul : L)‖ ≤ ‖(ϖ.toMul : L)‖}
    have : TotallyBounded ((fun u : Additive Lˣ => Φ u.toMul) '' A) :=
      (isCompact_closedBall (0 : Γ → ℚ_[ℓ]) (b * ‖(ϖ.toMul : L)‖)).totallyBounded.subset <| Set.image_subset_iff.2 fun u h =>
        Set.mem_preimage.2 <| mem_closedBall_zero_iff.2 ((c.upper _).trans (mul_le_mul_of_nonneg_left h.2 b0.le))
    obtain ⟨t, tA, ft, ht⟩ := Set.exists_subset_image_finite_and.1
      (Metric.finite_approx_of_totallyBounded this (b * a)⁻¹ (by positivity))
    refine ⟨t, ft, fun x => ?_⟩
    obtain ⟨n, n1, n2⟩ := exists_mem_Ico_zpow (Units.norm_pos x.toMul) l1
    have pos := zpow_pos (Units.norm_pos ϖ.toMul) n
    rw [add_comm, zpow_one_add₀ (Units.norm_pos _).ne'] at n2
    have : x - n • ϖ ∈ A := by simpa [A, one_le_div pos, div_le_iff₀ pos] using ⟨n1, n2.le⟩
    obtain ⟨_, ⟨y, hy, rfl⟩, k⟩ := Set.mem_iUnion₂.1 (ht ⟨_, this, rfl⟩)
    refine ⟨y, hy, n, (c.upper _).trans ?_⟩
    generalize x - n • ϖ = z at k
    rw [mem_ball_iff_norm, ← map_sub] at k
    rw [toMul_sub, Units.val_div_eq_div_val, div_sub_one (Units.ne_zero _), norm_div]
    calc _ ≤ b * (a * (b * a)⁻¹) := by
          gcongr; exact (div_le_self (norm_nonneg _) (tA hy).1).trans ((c.lower _).trans (mul_le_mul_of_nonneg_left k.le a0.le))
      _ = 1 := by field_simp

end ArtinSoluble.LocEuler
