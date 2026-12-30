import Gln.GaussianModel.FiniteCovers.CostFunction.Markings.CarriesRareEvents
import Gln.GaussianModel.FiniteCovers.CostFunction.Markings.Entropy
import Gln.GaussianModel.FiniteCovers.CostFunction.Boxes.Main

noncomputable section
namespace FiniteCoverTheory.Cost.Marks
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Set Plane.Band Entropy Filter ProbabilityTheory Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {G : Gauss P.c.C} {Ω S I J : Type} {a n n₀ t k : ℕ} {c : ℝ}

def coordForm (ζ : ℂ) (c : Coord a) : Arr a →ₗ[ℝ] ℝ := .proj c ∘ₗ coord.toLinearMap ∘ₗ .mulLeft ℝ (monom ζ⁻¹)

theorem sized_coord {ζ} (t : Tame a k ζ) (l : k < n) (c : Coord a) : Sized n (coordForm ζ c) := by
  obtain ⟨j, b⟩ := c
  have up : Below k (monom ζ j) := ⟨(norm_le_pi_norm _ j).trans t.up.1⟩
  have both (b') : ∃ d, |coordForm ζ (j, b) (ofInt (Pi.single d 1))| = |coord (monom ζ⁻¹) (j, b')| :=
    ⟨(j, b ^^ b'), by cases b <;> cases b' <;> simp [coordForm, ofInt_single]⟩
  by_contra no
  have small (b') : Below (-n) (coord (monom ζ⁻¹) (j, b')) := by
    obtain ⟨d, e⟩ := both b'
    exact ⟨le_of_not_ge fun h => no ⟨d, e ▸ h, ⟨e.trans_le ((t.down.coord _).mono (f := n)).abs⟩⟩⟩
  have lt : |(monom ζ⁻¹ j).re| < 2 ^ (-n : ℤ) := by
    obtain ⟨d, e⟩ := both false
    exact lt_of_not_ge fun h => no ⟨d, e ▸ h, ⟨e.trans_le ((t.down.coord _).mono (f := n)).abs⟩⟩
  have := ((Complex.norm_le_abs_re_add_abs_im _).trans_lt (add_lt_add_of_lt_of_le lt (small true).abs)).trans_le
    (((Below.zpow (-n)).add (.zpow (-n))).mono (f := -k)).le'
  have := mul_lt_mul' up.1 this (norm_nonneg _) (by positivity)
  rw [← norm_mul, ← Pi.mul_apply (monom ζ), monom_mul_inv t.ne] at this; simp at this

section
variable [Fintype Ω] [Nonempty Ω] [Fintype I] [Fintype S] [Nonempty S]

theorem d2_words [Fintype J] (N : Model G (Ω × S)) (l : Lens Ω (I → DigitLevel a n)) {f : J → Arr a →ₗ[ℝ] ℝ} (sized : ∀ j, Sized n (f j))
    (card : Fintype.card J ≤ dim a) {q : S → I → Move a} (e : ℕ) (le : t ≤ n ∧ dim a ≤ n ∧ dim a + t + 6 ≤ e ∧ e ≤ 18 * n) (p : 0 ≤ c)
    (unit : c ^ 2 * Fintype.card I ≤ 1)
    (h : ∀ i, Rare (-4 * e - 1) fun s => ¬(Below (100 * n) (amount n (q s i)) ∧ ∀ j, Close (-5 * e - t) (f j (amount n (q s i)))))
    {y : L.SubspaceFlag} (eq : y = c • (N.restrict .fst).flag fun x i j => word t (f j (value (l.get x i)))) :
    d2 (N.gate (controlledGate fun s => adds l (q s)) • y) y ≤ 2 ^ (2 - e : ℤ) := by
  classical
  have card : Below (dim a) (Fintype.card J : ℝ) := .of_le (by positivity) ((Nat.cast_le.2 card).trans (le_two_pow _))
  rw [eq]
  refine d2_rare N p unit ((card.mul (.of_le (by positivity) (le_two_pow t))).congr (by simp [logb_pow])).le' fun i =>
    (rare_prod (f := -4 * e - 1) (h i) fun s g => ?_).mono
  rw [not_not] at g
  have := rare_exists card.le' fun j => rare_word (e := -5 * e) (sized j) le.1 le.2.1 g.1 (g.2 j) (by omega)
  rw [Rare, ← (l.trans (.apply i)).uniform.prob_comp_eq] at this
  exact this.imp fun x h => by simpa [Function.ne_iff] using h

def boxFlag (M : Model G Ω) (l : Lens Ω (I → DigitLevel a n)) (t : ℕ) (ζ : ℂ) : L.SubspaceFlag := M.flag fun x i => box t ζ (l.get x i)

variable [Linear Z] [Fact (G.sites ⊆ P.sitesᶜ)] {T : Target P} {M : Model G Ω} {ζ : Z → ℂ}

theorem Ready.of_imitates (R : Pair Ω I a n n₀) {x r cost b : ℝ} {F Y} (h : T.Imitates x r F Y) (cheap : T.FunctionalBoundedBy cost Y) (size : Size b Y) (one : 1 ≤ b)
    (eq : ∀ y ∈ T.zone r, Rounds a k n (T.χ y) (ζ y) ∧ F y = c • boxFlag M R.top t (ζ y)) (wide : 1 ≤ r) (p : 0 ≤ c)
    (unit : c ^ 2 * Fintype.card I ≤ 1) (scale : x ∈ Ioc 0 (2 ^ k)) (le : 100 * (k + 1) ≤ n₀ ∧ t ≤ 2 * n₀ ∧ 2 * n₀ ≤ n) : Ready T M R x cost b Y := by
  have zone {z} (o : T.B.ψ z ≠ 0) : z ∈ T.zone r := (mem_target o).imp_right (·.trans wide)
  have d := (eq 1 ⟨one_mem _, by simpa using zero_le_one.trans wide⟩).1.1.dim
  have := scale.1
  have uses : (M.restrict R.top).Uses Y := fun g s => dist_le_zero.1 ((h.moves_le le_rfl fun z _ y m => by
    rw [(eq y m).2, boxFlag, ← M.flag_restrict R.top fun v i => box t (ζ y) (v i), aut_smul, (s z).flag]; simp).trans_eq (mul_zero _))
  refine ⟨uses.of_restrict, cheap, size, .mono ?_ (le_mul_of_one_le_left (by positivity) one),
    fun e ⟨lo, hi⟩ => .mono ?_ le_rfl (le_mul_of_one_le_left (by positivity) one), .of_uses uses R.avoids (by positivity)⟩
  · rintro S _ _ N rfl q fine harmless
    refine h.harmless (g := fun p => Marks.shift N (adds R.top) (fine p).1) (fun p _ => (fine p).comp fun q => N.gate (controlledGate fun s => adds R.top (q s))) fun ℓ m z o y my ⟨ϖ, e⟩ =>
      (d2_words (t := t) (q := q ℓ z) N R.top (sized_coord (eq y my).1.2 (by omega)) card_coord.le (18 * n₀) (by omega) p unit (fun i =>
        Marks.rare (prob_not_le_of_forall (by positivity) fun s => ?_)) (eq y my).2).trans ?_
    · obtain ⟨big, v, mem, near⟩ := harmless ℓ m z o s i
      have ry := (eq y my).1; have rz := (eq z (zone o)).1
      have int := smul_monom_mem (a := a) (p := ℓ) (ζ := (T.χ y)⁻¹ * T.χ z) («π» := ϖ) (by rw [mul_left_comm, e, inv_mul_cancel_left₀ ry.1.ne])
      refine ⟨big, close_of_lattice (ω := monom (ζ y)⁻¹ * _) (mul_mem int mem) ((((ry.1.down.mul rz.1.up).mul near).sub (ry.near.mul big)).congr ?_)⟩
      simp only [Algebra.smul_def, monom_mul, Nat.cast_pow]
      linear_combination (-monom (T.χ y)⁻¹ * amount n (q ℓ z s i)) * monom_mul_inv (a := a) rz.1.ne
    · grw [scale.2, inv_pow, ← pow_mul, ← zpow_natCast, ← zpow_neg]; exact two_le_two
  · rintro S _ _ N rfl q step few
    refine (h.moves_le (g := Marks.shift N (adds R.top) step) (η := 2 ^ (-3 * e : ℤ)) (by positivity) fun z o y my =>
      (d2_words (t := t) (q := q z) N R.top (sized_coord (eq y my).1.2 (by omega)) card_coord.le (15 * e) (by omega) p unit (fun i => ?_) (eq y my).2).trans ?_).trans ?_
    · exact (Marks.rare ((few z o i).trans_eq (zpow_one_add₀ two_ne_zero _).symm)).imp fun s => mt fun (e : _ = 0) => by simp [e, Below.close]
    · rw [← zpow_natCast, ← zpow_mul]; exact two_le_two
    · grw [scale.2, ← pow_mul, ← zpow_natCast, ← two_add]; exact two_le_two

variable [Nonempty I] {δ : ℝ}

theorem le_loss (a k : ℕ) : (k + 8 : ℝ) ≤ loss a k := by
  have : (1 : ℝ) ≤ dim a := mod_cast dim_pos a
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) this); nlinarith [k.cast_nonneg (α := ℝ)]

theorem law_box (M : Model G Ω) (l : Lens Ω (I → DigitLevel a n)) {ζ} (tame : Tame a k ζ) (le : t ∈ Icc 2 n) (p : 0 ≤ δ) (long : loss a k ≤ δ * t) :
    ∃ v, ((√(Fintype.card I * (dim a * t)))⁻¹ • boxFlag M l t ζ).law = gaussianReal 0 v ∧ |(v : ℝ) - 1| ≤ δ := by
  classical
  obtain ⟨two, le⟩ := le
  have d : (1 : ℝ) ≤ dim a := mod_cast dim_pos a
  have lo := le_ent_box (l := l) (t := t) (n₀ := n - 1) tame (by omega) (by omega) fun _ => get_adds l _
  have hi := ent_box_le fun x i => box t ζ (l.get x i)
  have u : (0 : ℝ) < Fintype.card I * (dim a * t) := by positivity
  refine ⟨_, by rw [smul_eq (h := by positivity), law_comp, boxFlag, M.law_flag, gaussianReal_map_const_mul, mul_zero], ?_⟩
  rw [NNReal.coe_mul, NNReal.coe_mk, coe_toNNReal _ (ent_nonneg _), inv_pow, sq_sqrt u.le, inv_mul_eq_div, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.2 (div_le_one_of_le₀ hi u.le)), sub_le_comm, le_div_iff₀ u]
  have : loss a k ≤ δ * (dim a * t) := by grw [long, ← d, one_mul]
  grw [← lo, this]; apply le_of_eq; ring

theorem d2_box (M : Model G Ω) (l : Lens Ω (I → DigitLevel a n)) {r : ℕ} (h : ∀ y ∈ T.zone r, Rounds a k n (T.χ y) (ζ y)) (le : t ≤ n ∧ k < n ∧ 4 * r * (2 * a) ≤ k)
    (p : 0 ≤ δ) (long : 16 * loss a k ≤ δ ^ 2 * t) {y z} (my : y ∈ T.zone r) (mz : z ∈ T.zone r) {ϖ : GaussianInt} (e : T.χ z = T.χ y * ϖ) :
    d2 ((√(Fintype.card I * (dim a * t)))⁻¹ • boxFlag M l t (ζ y)) ((√(Fintype.card I * (dim a * t)))⁻¹ • boxFlag M l t (ζ z)) ≤ δ := by
  obtain ⟨q, norm⟩ := Int.eq_ofNat_of_zero_le (GaussianInt.norm_nonneg ϖ)
  have nr : (q : ℝ) = Complex.normSq ϖ := by rw [← GaussianInt.intCast_real_norm, norm, Int.cast_natCast]
  have size : (q : ℝ) = exp (Z.pos z - Z.pos y) := by
    rw [exp_sub, eq_div_iff (exp_ne_zero _), nr, Complex.normSq_eq_norm_sq, ← Flow.exp, ← Flow.exp, ← T.norm my.1, ← T.norm mz.1, e, norm_mul]; ring
  have bound : (q : ℝ) ≤ 2 ^ (4 * r) := by
    rw [size, ← le_log_iff_exp_le (by positivity), Real.log_pow]; push_cast
    nlinarith [(abs_le.1 my.2).1, (abs_le.1 mz.2).2, log_two_gt_d9, r.cast_nonneg (α := ℝ)]
  refine d2_gap M (add_le_add
    (given_pi fun i => given_box_le (X := (l.get · i)) (p := 1) (ϖ := ϖ) (fun _ _ e => congrFun e i) (h z mz) (h y my) one_pos
      ((Below.zpow 0).congr (by simp)) (by simpa) le.1 le.2.1)
    (given_pi fun i => given_box_le (X := (l.get · i)) (p := q) (ϖ := star ϖ) (fun _ _ e => congrFun e i) (h y my) (h z mz)
      (Nat.cast_pos.1 (size ▸ exp_pos _)) (.of_le (by positivity) ?_) ?_ le.1 le.2.1)) p ?_
  · grw [bound, ← pow_mul, zpow_natCast]; exact pow_le_pow_right₀ one_le_two le.2.2
  · rw [← Complex.ofReal_natCast, nr, ← Complex.mul_conj, e, GaussianInt.toComplex_star]; ring
  · have : 4 * (4 * k + 9) ≤ δ ^ 2 * t := by linarith [le_loss a k]
    linear_combination (Fintype.card I * dim a : ℝ) * this

end

theorem unit_le {m : ℕ} {t : ℝ} (h : 1 ≤ t) : (√(m * t))⁻¹ ^ 2 * m ≤ 1 := by
  rw [inv_pow, sq_sqrt (by positivity)]; exact inv_mul_le_one_of_le₀ (le_mul_of_one_le_right (by positivity) h) (by positivity)

variable [Linear Z] [Fact (G.sites ⊆ P.sitesᶜ)] (T : Target P) (G a)

structure Long (B t n y j : ℕ) (ε : ℝ) : Prop where
  mem : ε ∈ Ioc 0 (1 / 2)
  level : 2 * t ≤ n
  scale : B * n ^ 2 ≤ y
  digits : y < 2 ^ j
  long : (B * (j + 1) : ℕ) ≤ (ε ^ 100) ^ 2 * t

theorem Long.mono {B B' y j ε} (h : Long B t n y j ε) (l : B' ≤ B) : Long B' t n y j ε :=
  { h with scale := by grw [l, h.scale], long := by grw [l, h.long] }

theorem Long.le {B y j ε} (h : Long B t n y j ε) {i : ℕ} (l : i ≤ 200) : (B * (j + 1) : ℕ) ≤ ε ^ i * t := by
  grw [h.long, ← pow_mul, pow_le_pow_of_le_one h.mem.1.le (h.mem.2.trans (by norm_num)) l]

theorem Long.chain {B y j ε} (h : Long B t n y j ε) (p : 0 < B) : B ≤ B * (j + 1) ∧ B * (j + 1) ≤ t ∧ 2 * t ≤ n ∧ n ≤ B * n ∧ B * n ≤ y :=
  ⟨by nlinarith, Nat.cast_le.1 ((h.le (i := 0) (by simp)).trans_eq (by simp)), h.level, by nlinarith, by grw [← h.scale, ← Nat.le_self_pow two_ne_zero]⟩

theorem exists_ready : ∃ B, ∀ {t n y j ε}, Long B t n y j ε → ∃ k ζ, Stepwise ζ ∧ (∀ z, T.B.ψ z ≠ 0 → Rounds a k n (T.χ z) (ζ z)) ∧
    49 * loss a k ≤ ε ^ 2 * t ∧ ∀ {Ω I : Type} [Fintype Ω] [Nonempty Ω] [Fintype I] [Nonempty I] (M : Model G Ω) (R : Pair Ω I a n t),
      ∃ Y, Ready T M R (y ^ 20) (dim a * ε) t Y ∧
        d2 Y (T.B.cells fun z => (√(Fintype.card I * (2 * t : ℕ)))⁻¹ • boxFlag M R.top (2 * t) (ζ z)) ≤ dim a * ε := by
  obtain ⟨A, rounds⟩ := exists_rounds T a
  obtain ⟨x₀, boxes⟩ := eventually_atTop.1 (T.eventually_scale.and T.exists_box)
  obtain ⟨r, hr⟩ : ∃ r, r = T.reach * 20 + 1 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = A * r + 4 * r * (2 * a) + 20 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = dim a * (dim a * (K + 11) + (K + 6)) := ⟨_, rfl⟩
  obtain ⟨B, b₁, b₂, b₃, b₄⟩ : ∃ B, 49 * E ≤ B ∧ 100 * (K + 1) ≤ B ∧ ⌈x₀⌉₊ ≤ B ∧ dim a ≤ B := ⟨49 * E + 100 * (K + 1) + ⌈x₀⌉₊ + dim a, by omega⟩
  refine ⟨B, fun {t n y j ε} h => ?_⟩
  have chain := h.chain (by omega); have pε := h.mem.1
  have small : 100 * (K * (j + 1) + 1) ≤ t := by grw [← chain.2.1, ← b₂]; ring_nf; omega
  have hk : A * (r * (j + 1)) + 4 * (r * (j + 1)) * (2 * a) + 20 * (j + 1) = K * (j + 1) := by rw [hK]; ring
  have big : 501 * n ≤ y := (Nat.mul_le_mul_right n (by omega)).trans chain.2.2.2.2
  have long {i} (l : i ≤ 200) : 49 * loss a (K * (j + 1)) ≤ ε ^ i * t := by
    grw [← h.le l, ← b₁, hE, loss]; norm_cast; ring_nf; omega
  have l₀ := (le_loss a (K * (j + 1))).trans' (c := 0) (by positivity)
  have y₁ : (1 : ℝ) ≤ y := mod_cast (by omega : 1 ≤ y)
  have yx {m : ℕ} (l : m ≤ y) : (m : ℝ) ≤ y ^ 20 := (Nat.cast_le.2 l).trans (le_self_pow₀ y₁ (by simp))
  have xk : (y : ℝ) ^ 20 ≤ 2 ^ (j * 20) := by grw [h.digits.le]; simp [pow_mul]
  have tp : 0 < t := by omega
  have d₁ : (1 : ℝ) ≤ dim a := mod_cast dim_pos a
  have dt {i} (l : i ≤ 200) : dim a ≤ ε ^ i * t := (Nat.cast_le.2 (by omega)).trans (h.le l)
  have inv {i} (l : i ≤ 200) : (y ^ 20 : ℝ)⁻¹ ≤ ε ^ i := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]; grw [← yx (m := t) (by omega), ← dt l, ← d₁]
  obtain ⟨sc, boxes⟩ := boxes _ ((Nat.le_ceil _).trans (yx (by omega)))
  obtain ⟨ζ, fine, near⟩ := rounds (r * (j + 1)) n (by rw [hr]; positivity)
  replace near (z) (m : z ∈ T.zone (r * (j + 1) : ℕ)) := near (K * (j + 1)) (by omega) z m.1 m.2
  have wide : (1 : ℝ) ≤ (r * (j + 1) : ℕ) := Nat.one_le_cast.2 (show 0 < _ by rw [hr]; positivity)
  refine ⟨_, ζ, fine.1, fun z o => near z ((mem_target o).imp_right (·.trans wide)), long (by simp), fun {Ω I _ _ _ _} M R => ?_⟩
  obtain ⟨Y, cheap, close, im, size⟩ := boxes (r * (j + 1) : ℕ) ε _ (by
      grw [xk, Real.log_pow, log_two_lt_d9.le.trans (by norm_num : _ ≤ (1 : ℝ)), hr]; norm_cast; ring_nf; omega) h.mem (inv (by simp))
    ((fine.mono le_rfl (yx (by omega))).comp fun ζ => (√(Fintype.card I * (dim a * (2 * t : ℕ))))⁻¹ • boxFlag M R.top (2 * t) ζ)
    (fun _ => M.constW_flag _ _)
    (fun z m => law_box M R.top (near z m).2 ⟨by omega, h.level⟩ (by positivity) (by rw [Nat.cast_mul 2]; push_cast; linarith [long (i := 100) (by simp)]))
    fun y my z mz ⟨ϖ, e⟩ => d2_box M R.top near (by omega) (by positivity) (by push_cast; linarith [long le_rfl]) my mz e
  have root : √(dim a) ≤ dim a := sqrt_le_iff.2 ⟨by positivity, le_self_pow₀ d₁ two_ne_zero⟩
  refine ⟨_, ((Ready.of_imitates R im cheap size (one_le_pow₀ ((one_le_inv₀ pε).2 (by linarith [h.mem.2]))) (fun z m => ⟨near z m, rfl⟩) wide
    (by positivity) (unit_le (one_le_mul_of_one_le_of_one_le d₁ (Nat.one_le_cast.2 (by omega : 1 ≤ 2 * t))))
    ⟨by positivity, xk.trans (pow_le_pow_right₀ one_le_two (by omega))⟩ ⟨small, le_rfl, h.level⟩).smul (sqrt_nonneg (dim a))).mono sc
    (by grw [root, inv (i := 1) (by simp), pow_one]) (by grw [root, dt (i := 100) (by simp)]; apply le_of_eq; field_simp), ?_⟩
  refine le_trans (le_of_eq ?_) (mul_le_mul root close (d2_nonneg ..) (by positivity))
  unfold boxFlag
  rw [← d2_smul (h := sqrt_nonneg _), ← T.B.fibred.cellFlag_smul (toW (cellIn_flag fine.1 M _ fun ζ x i => box (2 * t) ζ (R.top.get x i)))]
  congr 2; ext1 z
  rw [GaussianFoundations.Flag.smul_smul (h := by positivity) (h' := by positivity), mul_left_comm _ (dim a : ℝ), sqrt_mul (dim a).cast_nonneg, mul_inv,
    mul_inv_cancel_left₀ (by positivity)]

end FiniteCoverTheory.Cost.Marks
