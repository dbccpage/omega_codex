import Gln.GaussianModel.AllRanks.AmbientModel.ResidueFields.Defs

noncomputable section
namespace Grand.Residue
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Planes Filter Topology
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Motives.Fields (layer layer_mono exists_mem_layer)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {p : Nat.Primes} {α : Type} {S : Finset α} {s s' : α → Qbar} {ψ : α → ℝ} {w : ℝ} {c c' : Qbar}
  {num : Qbar →+* PadicAlgCl p} {x y : deepScale τ p → Qbar}

theorem uniform {s : τ → Set Qbar} {B : ℕ → τ → Set Qbar} (mono : Monotone B) (h : ∀ x : τ → Qbar, (∀ᶠ i in τ.𝒰, x i ∈ s i) → ∃ n, ∀ᶠ i in τ.𝒰, x i ∈ B n i) :
    ∃ n, ∀ᶠ i in τ.𝒰, s i ⊆ B n i := by
  by_contra no
  obtain ⟨n, far, bad⟩ := τ.exists_slow fun n => τ.𝒰.eventually_not.2 (not_exists.1 no n)
  obtain ⟨x, k⟩ := (bad.mono fun _ => Set.not_subset.1).choice
  obtain ⟨m, l⟩ := h x (k.mono fun _ h => h.1)
  obtain ⟨i, a, b, c⟩ := (k.and (l.and (far.eventually_ge_atTop m))).exists
  exact a.2 (mono c i b)

theorem tendsto_deep {f : deepScale τ p → α} {l} (h : ∀ m, Tendsto (fun i => f (m, i)) τ.𝒰 l) : Tendsto f (deepScale τ p).𝒰 l :=
  fun U s => show ∀ᶠ i in (deepScale τ p).𝒰, f i ∈ U from Scale.eventually_stretch.2 (.of_forall (h · s))

theorem tendsto_level : Tendsto (fun i : deepScale τ p => (i.1 : ℝ)) (deepScale τ p).𝒰 atTop := tendsto_natCast_atTop_atTop.comp fun U s =>
  show ∀ᶠ i : deepScale τ p in (deepScale τ p).𝒰, i.1 ∈ U from Scale.eventually_stretch.2 (Eventually.mono (Nat.hyperfilter_le_atTop s) fun _ h => .of_forall fun _ => h)

theorem Moderate.eventually (h : Moderate τ num x) : ∀ᶠ n : ℕ in atTop, ∀ᶠ i in (deepScale τ p).𝒰, x i ∈ layer n ∧ ‖num (x i)‖ ≤ Real.exp (n * τ.N i.2) := by
  obtain ⟨m, C, h⟩ := h
  filter_upwards [eventually_ge_atTop m, tendsto_natCast_atTop_atTop.eventually_ge_atTop C] with n a b
  exact h.mono fun _ h => ⟨layer_mono a h.1, by grw [h.2, b]⟩

theorem moderate_uniform {s : deepScale τ p → Set Qbar} (h : ∀ x, (∀ᶠ i in (deepScale τ p).𝒰, x i ∈ s i) → Moderate τ num x) :
    ∃ n : ℕ, ∀ᶠ i in (deepScale τ p).𝒰, ∀ c ∈ s i, c ∈ layer n ∧ ‖num c‖ ≤ Real.exp (n * τ.N i.2) :=
  uniform (B := fun n (i : deepScale τ p) => {c | c ∈ layer n ∧ ‖num c‖ ≤ Real.exp (n * τ.N i.2)})
    (fun _ _ l _ _ h => ⟨layer_mono l h.1, by grw [h.2, l]⟩) fun x m => (h x m).eventually.exists

theorem null_uniform {s : deepScale τ p → Set Qbar} (h : ∀ x, (∀ᶠ i in (deepScale τ p).𝒰, x i ∈ s i) → Null τ num x) (C : ℝ) :
    ∀ᶠ i in (deepScale τ p).𝒰, ∀ c ∈ s i, ‖num c‖ ≤ Real.exp (C * τ.N i.2) :=
  (uniform (B := fun _ (i : deepScale τ p) => {c | ‖num c‖ ≤ Real.exp (C * τ.N i.2)}) monotone_const fun x m => ⟨0, (h x m).2 C⟩).choose_spec

theorem moderate_int (x : deepScale τ p → ℤ) : Moderate τ num fun i => x i := ⟨0, 0, .of_forall fun _ => by simp [IsUltrametricDist.norm_intCast_le_one]⟩

instance : PolyClosed (Moderate τ num) where
  congr := fun ⟨n, C, h⟩ e => ⟨n, C, (h.and e).mono fun _ h => h.2 ▸ h.1⟩
  neg h := by simpa [Moderate] using h
  long_sum {_ s f} _ h :=
    let ⟨n, h⟩ := moderate_uniform (s := fun i => {c | ∃ u ∈ s i, f i u = c}) h
    ⟨n, n, h.mono fun i h => ⟨sum_mem fun u m => (h _ ⟨u, m, rfl⟩).1, by
      rw [map_sum]; exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_nonneg _) fun u m => (h _ ⟨u, m, rfl⟩).2⟩⟩
  one := by simpa using moderate_int (τ := τ) (num := num) 1
  mul h k :=
    let ⟨n, h, k⟩ := (h.eventually.and k.eventually).exists
    ⟨n, n + n, (h.and k).mono fun _ h => ⟨mul_mem h.1.1 h.2.1, by grw [map_mul, norm_mul, h.1.2, h.2.2, add_mul, Real.exp_add]⟩⟩
  choose {n} _ k := by simpa using moderate_int (num := num) fun i => (n i).choose (k i)

instance : SumClosed (Null τ num) where
  congr h e := ⟨SumClosed.congr h.1 e, fun C => ((h.2 C).and e).mono fun _ h => h.2 ▸ h.1⟩
  neg h := ⟨SumClosed.neg h.1, by simpa using h.2⟩
  long_sum {_ s f} o h := ⟨SumClosed.long_sum o fun x m => (h x m).1, fun C => (null_uniform (s := fun i => {c | ∃ u ∈ s i, f i u = c}) h C).mono fun i h => by
    rw [map_sum]; exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_nonneg _) fun u m => h _ ⟨u, m, rfl⟩⟩

theorem eventually_le_exp (b : ℝ) : ∀ᶠ i : deepScale τ p in (deepScale τ p).𝒰, b ≤ Real.exp (1 * τ.N i.2) :=
  tendsto_deep (f := fun i => Real.exp (1 * τ.N i.2)) (fun _ => by simpa using τ.tendsto_cast) (eventually_ge_atTop b)

theorem moderate_const (c : Qbar) : Moderate τ num fun _ => c := (exists_mem_layer c).imp fun _ m => ⟨1, (eventually_le_exp _).mono fun _ h => ⟨m, h⟩⟩

theorem moderate_pow (h : ‖num c‖ ≤ 1) (n : deepScale τ p → ℕ) : Moderate τ num fun i => c ^ n i :=
  (exists_mem_layer c).imp fun _ m => ⟨0, .of_forall fun _ => ⟨pow_mem m _, by simpa using pow_le_one₀ (norm_nonneg _) h⟩⟩

theorem powers_of_norm (h : ‖num c‖ ≤ 1) : Powers (Moderate τ num) c := fun n _ => moderate_pow h n

theorem distinct_of_norm (h : ‖num (c - c')‖ = 1) : Distinct (Moderate τ num) c c' :=
  ⟨fun e => by simp [e] at h, powers_of_norm (by rw [map_inv₀, norm_inv, h, inv_one])⟩

theorem Null.mul (h : Null τ num x) (k : Moderate τ num y) : Null τ num fun i => x i * y i := ⟨RingClosed.mul h.1 k, fun C => by
  obtain ⟨_, D, k⟩ := k
  filter_upwards [h.2 (C - D), k] with i h k
  grw [map_mul, norm_mul, h, k.2, ← Real.exp_add, ← add_mul, sub_add_cancel]⟩

theorem null_pow (h : ‖num c‖ < 1) {n : deepScale τ p → ℕ} (far : Tendsto (fun i => (n i / τ.N i.2 : ℝ)) (deepScale τ p).𝒰 atTop) :
    Null τ num fun i => c ^ n i := ⟨moderate_pow h.le n, fun C => by
  obtain ⟨r, a, b⟩ := exists_between h
  have z := (norm_nonneg _).trans_lt a
  filter_upwards [(far.atTop_mul_const_of_neg (Real.log_neg z b)).eventually_le_atBot C] with i l
  grw [map_pow, norm_pow, a, ← l, mul_right_comm, div_mul_cancel₀ _ (mod_cast (τ.N_pos _).ne'), Real.exp_nat_mul, Real.exp_log z]⟩

theorem norm_prime_lt : ‖num (p : ℕ)‖ < 1 := by
  rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']; exact Padic.norm_p_lt_one

theorem null_of_dvd {x : deepScale τ p → ℤ} (h : ∀ᶠ i in (deepScale τ p).𝒰, (p : ℤ) ^ (i.1 * τ.N i.2) ∣ x i) : Null τ num fun i => x i := by
  obtain ⟨y, e⟩ := h.choice
  exact SumClosed.congr ((null_pow (n := fun i => i.1 * τ.N i.2) norm_prime_lt (tendsto_level.congr (by simp [(τ.N_pos _).ne']))).mul (moderate_int y))
    (e.mono fun _ e => by simp [e])

variable (𝕜 : Residue W p) {Q Q' : Width (deepScale τ p)}

theorem kills (F : 𝕜.ordinary.Frame Q) {d} (h : Null τ 𝕜.num d) : F.Kills d := ⟨h.1, (F.act_eq (.scalar h.1)).trans (𝕜.act_null _ (.scalar h))⟩

variable [Q.Linear] [Q'.Linear]

theorem null_pow_len (h : ‖num c‖ < 1) (pos : 0 < Q.scale) {θ : ℝ} (z : 0 < θ) : Null τ num fun i => c ^ Q.len θ i := by
  refine null_pow h (tendsto_atTop_mono (fun i => ?_) (Tendsto.pos_mul_atTop (mul_pos z pos) (Q.ratio_N (Q.ratio_len z.le)) tendsto_level))
  have := p.2.pos
  have e : ((Width.N (deepScale τ p)) i : ℝ) = (p ^ i.1 : ℕ) * τ.N i.2 := Nat.cast_mul ..
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Nat.lt_pow_self p.2.one_lt).le) (by positivity)).trans_eq ?_
  rw [e]; field_simp

private theorem eq_of_near {X Y : 𝕜.k.Sub Unit} {b : ℝ} (h : ∀ θ > 0, dist X Y ≤ 2 * θ * b) : X = Y :=
  eq_of_forall_dist_le fun _ e => let ⟨θ, z, _⟩ := exists_pos_mul_lt e (2 * b); by linarith [h θ z]

private theorem norm_le_one (h : ‖num c'‖ ≤ 1) (k : ‖num (c' - c)‖ < 1) : ‖num c‖ ≤ 1 := by
  simpa using (IsUltrametricDist.norm_add_le_max (num c') (-num (c' - c))).trans (max_le h ((norm_neg _).trans_le k.le))

theorem motion (F : 𝕜.ordinary.Frame Q) (pos : 0 < Q.scale) (h : ∀ t ∈ S, ‖𝕜.num (s' t)‖ ≤ 1 ∧ ‖𝕜.num (s' t - s t)‖ < 1) :
    F.model w S s ψ = F.model w S s' ψ := .symm <| 𝕜.eq_of_near fun _ z =>
  F.motion (fun t m => powers_of_norm (h t m).1) (fun t m => powers_of_norm (norm_le_one (h t m).1 (h t m).2)) z.le fun t m => 𝕜.kills F (null_pow_len (h t m).2 pos z)

theorem lucas {F : 𝕜.ordinary.Frame Q} {F' : 𝕜.ordinary.Frame Q'} {n : ℕ} (c : F.Coarser F'.toActs (p ^ n)) (pos : 0 < Q.scale)
    (h : ∀ t ∈ S, ‖𝕜.num (s' t)‖ ≤ 1 ∧ ‖𝕜.num (s' t ^ (p : ℕ) ^ n - s t)‖ < 1) : F.model w S s ψ = F'.model w S s' ψ :=
  (𝕜.motion F pos fun t m => ⟨by simpa using pow_le_one₀ (norm_nonneg _) (h t m).1, (h t m).2⟩).trans <| 𝕜.eq_of_near fun _ z =>
    c.lucas p.2 z.le (𝕜.kills F' (null_pow_len norm_prime_lt pos z)) fun t m => ⟨powers_of_norm (h t m).1, 0, by simp⟩

end Grand.Residue
