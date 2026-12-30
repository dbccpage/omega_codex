import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPartStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open MvPowerSeries IsUltrametricDist
section
variable {p : ℕ} [hp : Fact p.Prime]
theorem padicAlgCl_norm_prime_pos : 0 < ‖(p : PadicAlgCl p)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.out.ne_zero)
theorem padicAlgCl_norm_prime_lt_one₃ : ‖(p : PadicAlgCl p)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap']
  exact Padic.norm_p_lt_one
theorem padicAlgCl_norm_eq_one_of_norm_sub_one_lt {u : PadicAlgCl p} (h : ‖u - 1‖ < 1) : ‖u‖ = 1 := by
  have := norm_add_eq_max_of_norm_ne_norm (x := u - 1) (y := 1) (by simpa using h.ne)
  rwa [sub_add_cancel, norm_one, max_eq_right h.le] at this
theorem norm_one_add_pow_sub_quadratic_le_cube (t : PadicAlgCl p) (h : ‖t‖ ≤ 1) (n : ℕ) : ‖(1 + t) ^ n - 1 - n * t - n.choose 2 * t ^ 2‖ ≤ ‖t‖ ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : (1 + t) ^ (n + 1) - 1 - (n + 1 : ℕ) * t - (n + 1).choose 2 * t ^ 2 =
        (1 + t) * ((1 + t) ^ n - 1 - n * t - n.choose 2 * t ^ 2) + n.choose 2 * t ^ 3 := by
      rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right]; push_cast; ring
    rw [this]
    refine (norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
    · exact (mul_le_of_le_one_left (norm_nonneg _) ((norm_add_le_max _ _).trans (max_le norm_one.le h))).trans ih
    · rw [norm_pow]; exact mul_le_of_le_one_left (by positivity) (norm_natCast_le_one _ _)
theorem norm_pow_sub_one_eq_norm_natCast_mul {u : PadicAlgCl p} (h : ‖u - 1‖ ≤ ‖(p : PadicAlgCl p)‖) (n : ℕ) (h1 : ‖(p : PadicAlgCl p)‖ ≤ ‖(n : PadicAlgCl p)‖)
    (h2 : ‖(n.choose 2 : PadicAlgCl p)‖ ≤ ‖(n : PadicAlgCl p)‖) : ‖u ^ n - 1‖ = ‖(n : PadicAlgCl p)‖ * ‖u - 1‖ := by
  obtain ⟨t, rfl⟩ : ∃ t, u = 1 + t := ⟨u - 1, by ring⟩
  rw [add_sub_cancel_left] at h ⊢
  have t1 := h.trans_lt padicAlgCl_norm_prime_lt_one₃
  have n0 := padicAlgCl_norm_prime_pos.trans_le h1
  rcases (norm_nonneg t).eq_or_lt with t0 | t0
  · simp [norm_eq_zero.1 t0.symm]
  have e : ‖(1 + t) ^ n - 1 - n * t‖ < ‖n * t‖ := by
    rw [← sub_add_cancel ((1 + t) ^ n - 1 - n * t) (n.choose 2 * t ^ 2), norm_mul]
    refine (norm_add_le_max _ _).trans_lt (max_lt ((norm_one_add_pow_sub_quadratic_le_cube t t1.le n).trans_lt ?_) ?_)
    · rw [pow_succ]; refine mul_lt_mul_of_pos_right ?_ t0; nlinarith
    · rw [norm_mul, norm_pow, pow_two, ← mul_assoc]; refine mul_lt_mul_of_pos_right ?_ t0; nlinarith
  have := norm_add_eq_max_of_norm_ne_norm e.ne
  rwa [sub_add_cancel, max_eq_right e.le, norm_mul] at this
theorem norm_pow_prime_pow_sub_one_eq (o : p ≠ 2) {u : PadicAlgCl p} (h : ‖u - 1‖ ≤ ‖(p : PadicAlgCl p)‖) (r : ℕ) : ‖u ^ p ^ r - 1‖ = ‖(p : PadicAlgCl p)‖ ^ r * ‖u - 1‖ := by
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨c, hc⟩ := hp.out.dvd_choose_self two_ne_zero (hp.out.two_le.lt_of_ne o.symm)
    rw [pow_succ, pow_mul, norm_pow_sub_one_eq_norm_natCast_mul _ p le_rfl, ih, pow_succ', mul_assoc]
    · rw [hc, Nat.cast_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_natCast_le_one _ _)
    · rw [ih]; exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ padicAlgCl_norm_prime_pos.le padicAlgCl_norm_prime_lt_one₃.le)).trans h
theorem eq_one_of_isOfFinOrder_of_norm_sub_one_le (o : p ≠ 2) {u : PadicAlgCl p} (h : ‖u - 1‖ ≤ ‖(p : PadicAlgCl p)‖) (f : IsOfFinOrder u) : u = 1 := by
  obtain ⟨N, N0, hN⟩ := f.exists_pow_eq_one
  obtain ⟨r, s, hs, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd N0.ne' p hp.out.ne_one
  have s1 : ‖(s : PadicAlgCl p)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap', Padic.norm_natCast_eq_one_iff]
    exact hp.out.coprime_iff_not_dvd.2 hs
  have a := norm_pow_sub_one_eq_norm_natCast_mul h s (s1 ▸ padicAlgCl_norm_prime_lt_one₃.le) (s1 ▸ norm_natCast_le_one _ _)
  rw [s1, one_mul] at a
  have b := norm_pow_prime_pow_sub_one_eq o (a.trans_le h) r
  rw [← pow_mul, mul_comm s, hN, sub_self, norm_zero, a, eq_comm, mul_eq_zero, norm_eq_zero, sub_eq_zero] at b
  exact b.resolve_left (pow_pos padicAlgCl_norm_prime_pos _).ne'
theorem eq_one_of_isOfFinOrder_of_norm_mul_sub_le (o : p ≠ 2) {u v : PadicAlgCl p} (v1 : ‖v‖ = 1) (h : ‖u * v - v‖ ≤ ‖(p : PadicAlgCl p)‖) (f : IsOfFinOrder u) : u = 1 :=
  eq_one_of_isOfFinOrder_of_norm_sub_one_le o (by rwa [← sub_one_mul, norm_mul, v1, mul_one] at h) f
theorem eq_of_pow_prime_pow_eq_one_of_norm_sub_le (o : p ≠ 2) {u v : PadicAlgCl p} {n : ℕ} (hu : u ^ p ^ n = 1) (hv : v ^ p ^ n = 1) (h : ‖u - v‖ ≤ ‖(p : PadicAlgCl p)‖) : u = v := by
  have n0 : 0 < p ^ n := pow_pos hp.out.pos n
  have v1 : ‖v‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) n0.ne').1 (by rw [← norm_pow, hv, norm_one])
  have v0 : v ≠ 0 := norm_ne_zero_iff.1 (v1 ▸ one_ne_zero)
  exact (div_eq_one_iff_eq v0).1 (eq_one_of_isOfFinOrder_of_norm_mul_sub_le o v1 (by rwa [div_mul_cancel₀ _ v0]) (isOfFinOrder_iff_pow_eq_one.2 ⟨_, n0, by rw [div_pow, hu, hv, div_one]⟩))
theorem norm_sum_le_of_pow_dvd_index_stabilizer {H A : Type} [Group H] [Fintype A] [MulAction H A] (f : A → PadicAlgCl p) (N : ℕ) (h1 : ∀ t, ‖f t‖ ≤ 1) (h2 : ∀ (u : H) t, f (u • t) = f t)
    (h3 : ∀ t, f t ≠ 0 → p ^ N ∣ (MulAction.stabilizer H t).index) : ‖∑ t, f t‖ ≤ ‖(p : PadicAlgCl p)‖ ^ N := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (Quotient.mk (MulAction.orbitRel H A))]
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun q _ => ?_
  obtain ⟨t, rfl⟩ := q.exists_rep
  have e : (Finset.univ.filter fun s => Quotient.mk (MulAction.orbitRel H A) s = Quotient.mk _ t) = (MulAction.orbit H t).toFinset := by
    ext s; simpa using Quotient.eq.trans MulAction.orbitRel_apply
  rw [e, Finset.sum_congr rfl (g := fun _ => f t) fun s hs => by
    obtain ⟨u, rfl⟩ := Set.mem_toFinset.1 hs
    exact h2 u t, Finset.sum_const, ← Set.ncard_eq_toFinset_card', ← MulAction.index_stabilizer, nsmul_eq_mul]
  by_cases h : f t = 0
  · rw [h, mul_zero, norm_zero]; positivity
  obtain ⟨c, hc⟩ := h3 t h
  rw [hc, Nat.cast_mul, Nat.cast_pow, mul_assoc, norm_mul, norm_pow, norm_mul]
  exact mul_le_of_le_one_right (by positivity) (mul_le_one₀ (norm_natCast_le_one _ _) (norm_nonneg _) (h1 t))
theorem eq_of_forall_character_padicAlgCl_eq {A : Type} [CommGroup A] [Finite A] {s t : A} (h : ∀ χ : A →* (PadicAlgCl p)ˣ, (χ s).1 = χ t) : s = t := by
  have : NeZero ((Monoid.exponent A : ℕ) : PadicAlgCl p) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  by_contra n
  obtain ⟨χ, e⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity A (PadicAlgCl p) (div_ne_one.2 n)
  exact e (by rw [map_div, Units.ext (h χ), div_self'])
theorem eq_of_sum_mul_character_eq {A : Type} [CommGroup A] [Fintype A] {c c' : A → PadicAlgCl p} (h : ∀ χ : A →* (PadicAlgCl p)ˣ, ∑ t, c t * χ t = ∑ t, c' t * χ t) : c = c' := by
  have := (linearIndependent_monoidHom (A →* (PadicAlgCl p)ˣ) (PadicAlgCl p)).comp (fun t : A => (Units.coeHom _).comp (MonoidHom.eval t))
    fun s t e => eq_of_forall_character_padicAlgCl_eq fun χ => DFunLike.congr_fun e χ
  funext t
  refine Fintype.linearIndependent_iffₛ.1 this c c' (funext fun χ => ?_) t
  simpa using h χ
end
theorem mem_ideal_of_constantCoeff_eq_zero {I R : Type} [Finite I] [CommRing R] (J : Ideal (MvPowerSeries I R)) (h : ∀ i, X i ∈ J) (f) (f0 : constantCoeff f = 0) : f ∈ J := by
  classical
  have := Fintype.ofFinite I
  have k (d : I →₀ ℕ) (h : d ≠ 0) : ∃ i, d i ≠ 0 := by
    by_contra! n
    exact h (Finsupp.ext n)
  choose ι hι using k
  let g : I → MvPowerSeries I R := fun i d => if h : d ≠ 0 then if ι d h = i then coeff d f else 0 else 0
  have cg i d : coeff d (g i) = if h : d ≠ 0 then if ι d h = i then coeff d f else 0 else 0 := rfl
  have : f = ∑ i, g i := by
    ext d
    by_cases h : d = 0
    · simp only [map_sum, cg]; simpa [h] using f0
    · simp [cg, h]
  rw [this]
  refine J.sum_mem fun i _ => J.mem_of_dvd (X_dvd_iff.2 fun d e => ?_) (h i)
  rw [cg]
  split_ifs with a b
  · exact absurd (b ▸ e) (hι d a)
  all_goals rfl
theorem twisted_iterate_unipotent_on_ideal_pow {R : Type} [CommRing R] {p : ℕ} (hp : p.Prime) (γ : R →+* R) (s : Set R) (h0 : ∀ f, γ f - f ∈ Ideal.span s)
    (h1 : ∀ f ∈ s, γ f - f ∈ Ideal.span s ^ 2) (u : R) (hu : u - 1 ∈ Ideal.span s) (n : ℕ) (f : R) :
    ∃ g ∈ Ideal.span s ^ p ^ n, ∃ w, (fun z => u * γ z)^[p ^ n] f = f + g + p * w := by
  set J := Ideal.span s
  have l a b : γ (a * b) - a * b = γ a * (γ b - b) + (γ a - a) * b := by rw [map_mul]; ring
  have l' a b : γ (a + b) - (a + b) = (γ a - a) + (γ b - b) := by rw [map_add]; ring
  have a1 : ∀ f ∈ J, γ f - f ∈ J ^ 2 := fun f hf => by
    induction hf using Submodule.span_induction with
    | mem x h => exact h1 x h
    | zero => simp
    | add x y _ _ a b => rw [l']; exact add_mem a b
    | smul a x hx b =>
      rw [smul_eq_mul, l]
      exact add_mem (Ideal.mul_mem_left _ _ b) (pow_two J ▸ Ideal.mul_mem_mul (h0 a) hx)
  have a2 k : ∀ f ∈ J ^ k, γ f - f ∈ J ^ (k + 1) := by
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      intro f hf
      rw [pow_succ] at hf
      refine Submodule.mul_induction_on hf (fun a ha b hb => ?_) fun a b ha hb => l' a b ▸ add_mem ha hb
      rw [l]
      refine add_mem ?_ (pow_succ J (k + 1) ▸ Ideal.mul_mem_mul (ih a ha) hb)
      rw [add_assoc, pow_add]
      refine Ideal.mul_mem_mul ?_ (a1 b hb)
      simpa using add_mem (Ideal.pow_le_pow_right k.le_succ (ih a ha)) ha
  let S : AddMonoid.End R := (AddMonoidHom.mulLeft u).comp γ.toAddMonoidHom
  have a3 k : ((S - 1) ^ k) f ∈ J ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' (S - 1)]
      show u * γ (((S - 1) ^ k) f) - ((S - 1) ^ k) f ∈ _
      generalize ((S - 1) ^ k) f = z at ih
      rw [show u * γ z - z = u * (γ z - z) + z * (u - 1) by ring]
      exact add_mem (Ideal.mul_mem_left _ _ (a2 k z ih)) (pow_succ J k ▸ Ideal.mul_mem_mul ih hu)
  obtain ⟨r, hr⟩ := (Commute.one_left (S - 1)).exists_add_pow_prime_pow_eq hp n
  refine ⟨_, a3 _, ((S - 1) * r) f, ?_⟩
  rw [add_sub_cancel, one_pow, mul_one, mul_assoc] at hr
  have := DFunLike.congr_fun hr f
  rw [AddMonoid.End.coe_pow] at this
  rw [← nsmul_eq_mul]
  exact this
theorem norm_le_of_mem_span_pow {R K : Type} [CommRing R] [NormedField K] [IsUltrametricDist K] (b : R →+* K) (h : ∀ f, ‖b f‖ ≤ 1) (s : Set R) (N : ℕ) (N0 : N ≠ 0) (c : ℝ) (c0 : 0 ≤ c)
    (hs : ∀ f ∈ s, ‖b f‖ ^ N ≤ c) : ∀ f ∈ Ideal.span s ^ N, ‖b f‖ ≤ c := by
  have ad (x y : R) (e : ℝ) (hx : ‖b x‖ ^ N ≤ e) (hy : ‖b y‖ ^ N ≤ e) : ‖b (x + y)‖ ^ N ≤ e := by
    rw [map_add]
    rcases le_max_iff.1 (norm_add_le_max (b x) (b y)) with l | l
    exacts [(pow_le_pow_left₀ (norm_nonneg _) l N).trans hx, (pow_le_pow_left₀ (norm_nonneg _) l N).trans hy]
  have a1 : ∀ f ∈ Ideal.span s, ‖b f‖ ^ N ≤ c := fun f hf => by
    induction hf using Submodule.span_induction with
    | mem x h => exact hs x h
    | zero => simpa [N0] using c0
    | add x y _ _ hx hy => exact ad x y c hx hy
    | smul a x _ hx =>
      rw [smul_eq_mul, map_mul, norm_mul, mul_pow]
      exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) (h a))).trans hx
  have a2 k : ∀ f ∈ Ideal.span s ^ k, ‖b f‖ ^ N ≤ c ^ k := by
    induction k with
    | zero => exact fun f _ => (pow_zero c).symm ▸ pow_le_one₀ (norm_nonneg _) (h f)
    | succ k ih =>
      intro f hf
      rw [pow_succ] at hf
      refine Submodule.mul_induction_on hf (fun x hx y hy => ?_) fun x y => ad x y _
      rw [map_mul, norm_mul, mul_pow, pow_succ]
      exact mul_le_mul (ih x hx) (a1 y hy) (by positivity) (by positivity)
  exact fun f hf => (pow_le_pow_iff_left₀ (norm_nonneg _) c0 N0).1 (a2 N f hf)
end ProPGrothendieck.MarkedExtensions₂.B
