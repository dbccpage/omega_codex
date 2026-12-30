import Gln.GaussianModel.FormsAsCovers.Boundary.UnitHalves.Weights

noncomputable section
namespace FormsAsCovers.Boundary.Half
open Grand Grand.Limit Grand.𝔸 Set
open Grand.Chain (box)
variable {n D M : ℕ} {P : Type} [Divisors P] {c : P → Chain n} {w r : ℝ}

theorem abs_prod_sub_le {ι : Type} (s : Finset ι) {a b : ι → ℝ} (h : ∀ i, |a i| ≤ 1) (k : ∀ i, |b i| ≤ 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih =>
    have : |∏ i ∈ s, a i| ≤ 1 := (Finset.abs_prod ..).trans_le (Finset.prod_le_one₀ (by simp) fun i _ => h i)
    rw [Finset.prod_cons, Finset.prod_cons, Finset.sum_cons, ← sub_add_sub_cancel _ (b i * ∏ i ∈ s, a i), ← sub_mul, ← mul_sub]
    grw [abs_add_le, abs_mul, abs_mul, this, k, ih, mul_one, one_mul]

variable (n) in
theorem exists_tents (hr : 0 < r) : ∃ (x : (Fin n → ℤ) → Euc (Fin n)) (ω : (Fin n → ℤ) → Euc (Fin n) → ℝ) (K : ℝ), 0 ≤ K ∧
    (Summable fun m => ((1 + ‖x m‖) ^ (n + 2))⁻¹) ∧ (∀ m u, ω m u ∈ Icc 0 1) ∧ (∀ u, HasSum (ω · u) 1) ∧ (∀ m u, ω m u ≠ 0 → ‖u - x m‖ ≤ r) ∧
    ∀ m u v, |ω m u - ω m v| ≤ K * ‖u - v‖ := by
  obtain ⟨δ, hδ, rfl⟩ : ∃ δ > 0, (n + 1) * δ = r := ⟨r / (n + 1), by positivity, by field_simp⟩
  let t (y : ℝ) := max (1 - |y|) 0
  have mem (y : ℝ) : t y ∈ Icc 0 1 := by simp [t]
  have le (y : ℝ) : |t y| ≤ 1 := (abs_of_nonneg (mem y).1).trans_le (mem y).2
  have supp {y : ℝ} (h : t y ≠ 0) : |y| < 1 := by simpa [t] using h
  refine ⟨fun m => .toLp 2 fun i => m i * δ, fun m u => ∏ i, t (u i / δ - m i), n / δ, by positivity, summable_of_sum_le (c := 2 * (2 / δ + 1) ^ n)
    (fun _ => by dsimp; positivity) fun s => ?_, fun m u => ⟨Finset.prod_nonneg fun _ _ => (mem _).1,
    Finset.prod_le_one₀ (fun _ _ => (mem _).1) fun _ _ => (mem _).2⟩, fun u => ?_, fun m u h => ?_, fun m u v => ?_⟩
  · simpa using Entry.sum_le_of_apart (s := s) (p := fun m => .toLp 2 fun i => m i * δ) (d := n) (0 : Euc (Fin n)) (by simp) hδ fun a _ b _ z => by
      obtain ⟨i, z⟩ := Function.ne_iff.1 z
      grw [← PiLp.norm_apply_le _ i]
      simpa [← sub_mul, abs_of_pos hδ, hδ] using (mod_cast Int.one_le_abs (sub_ne_zero.2 z) : (1 : ℝ) ≤ |(a i : ℝ) - b i|)
  · convert hasSum_sum_of_ne_finset_zero (L := .unconditional _) (s := Fintype.piFinset fun i => {⌊u i / δ⌋, ⌊u i / δ⌋ + 1}) fun m => not_imp_comm.1 fun h => ?_
    · rw [← Finset.prod_univ_sum _ fun i (m : ℤ) => t (u i / δ - m), Finset.prod_eq_one fun i _ => ?_]
      have := Int.floor_le (u i / δ)
      have := Int.lt_floor_add_one (u i / δ)
      rw [Finset.sum_pair (by simp)]; push_cast
      generalize (⌊u i / δ⌋ : ℝ) = a at *; generalize u i / δ = b at *; dsimp only [t]; clear mem le supp; grind
    refine Fintype.mem_piFinset.2 fun i => ?_
    have := abs_lt.1 (supp (Finset.prod_ne_zero_iff.1 h i (by simp)))
    have a : ⌊u i / δ⌋ < m i + 1 := Int.floor_lt.2 (by push_cast; linarith)
    have b : m i - 1 ≤ ⌊u i / δ⌋ := Int.le_floor.2 (by push_cast; linarith)
    rw [Finset.mem_insert, Finset.mem_singleton]; omega
  · refine (Test.norm_le_sum_abs _).trans ((Finset.sum_le_card_nsmul _ _ δ fun i o => ?_).trans (by simp [add_mul, hδ.le]))
    have := (supp (Finset.prod_ne_zero_iff.1 h i o)).le
    rwa [div_sub' hδ.ne', abs_div, abs_of_pos hδ, div_le_one hδ, mul_comm] at this
  · refine (abs_prod_sub_le _ (fun _ => le _) fun _ => le _).trans ((Finset.sum_le_card_nsmul _ _ (‖u - v‖ / δ) fun i _ => ?_).trans_eq (by simp; ring))
    dsimp only [t]
    grw [abs_max_sub_max_le_abs, sub_sub_sub_cancel_left, abs_sub_comm, abs_abs_sub_abs_le, sub_sub_sub_cancel_right, ← sub_div, abs_div,
      abs_of_pos hδ, ← PiLp.norm_apply_le _ i]; rfl

theorem one_add_norm_le {u x : Euc (Fin n)} (h : ‖u - x‖ ≤ r) : 1 + ‖x‖ ≤ (1 + r) * (1 + ‖u‖) := by
  nlinarith [norm_le_norm_add_norm_sub u x, norm_nonneg u, norm_nonneg (u - x)]

theorem abs_sub_le_seminorm {φ : Test (Fin n) ℝ} (h : Test.HasLevel φ M) (k : ℕ) {u v : Fin n → 𝔸} {x : Euc (Fin n)} {d : ℝ} (m : u - v ∈ box d M)
    (a : ‖real u - x‖ ≤ r) (b : ‖real v - x‖ ≤ r) : |φ u - φ v| ≤ (1 + r) ^ k / (1 + ‖x‖) ^ k * φ.seminorm (k + 1) * d := by
  have := (norm_nonneg _).trans a
  have := φ.seminorm_nonneg (k + 1)
  rw [h.periodic (x := u) (y := vec (real u) (finite v)) rfl (by simpa using m.2)]
  grw [← m.1]
  refine (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := φ.slice (finite v)) (fun _ _ => SchwartzMap.differentiableAt _)
    (fun y o => ?_) (mem_closedBall_iff_norm.2 b) (mem_closedBall_iff_norm.2 a)
  rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity)]
  grw [one_add_norm_le (mem_closedBall_iff_norm.1 o), mul_pow, mul_assoc, ← φ.size_le_seminorm _ (finite v),
    ← Schwartz.le_size _ (Nat.le_add_left 1 k) y, norm_iteratedFDeriv_one]
  gcongr <;> simp

theorem AtomFamily.exists_series (C : AtomFamily c w r D M) (h : HasUnits c) (hw : 0 < w) : ∃ m : ℕ, ∀ {ι : Type} {x : ι → Euc (Fin n)} {ε : ι → ℝ} {K}
    {F : ι → (Fin n → 𝔸) → ℝ}, (∀ i, 0 ≤ ε i) → (Summable fun i => ε i * (1 + ‖x i‖) ^ m) → (∀ i v, F i v ∈ Icc 0 1) →
    (∀ i v, F i v ≠ 0 → ‖real v - x i‖ ≤ r / 4) → (∀ i u v d, u - v ∈ box d M → |F i u - F i v| ≤ K * d) →
    ∃ u : P → ℝ, (∀ p, HasSum (fun i => ε i * (F i (C.label (x i) p) * C.life (x i) p)) (u p)) ∧
      Nearly c fun p => u p - (∑' i, ε i) * cutTime (c p) w := by
  obtain ⟨m, A, life⟩ := C.exists_duration_le_pow_mul_majorant
  obtain ⟨H, hH, t⟩ := nearly_cutTime h hw
  have hr := C.radius_pos
  refine ⟨m, fun {ι x ε K F} pos sum mem supp lip => ?_⟩
  obtain ⟨B, W⟩ := C.exists_convex h 1 K
  obtain ⟨M₁, s₁⟩ := t.exists_size h
  have Z := (t.abs.mul 8).add (C.tiny.mul B)
  obtain ⟨M₂, s₂⟩ := Z.exists_size h
  obtain ⟨M₃, s₃⟩ := hH.exists_size
  choose V cV hV using fun i => W (s := {x i}) (b := C.life) (ω := fun p => F i (C.label (x i) p)) (u := C.life (x i)) (R := fun p => -H p)
    (E := fun p => |-cutTime (c p) w - H p|) rfl hH (by simpa using IsConvex.zero)
    ⟨(1 + ‖x i‖) ^ m * A + M₁, fun p => by grw [life, s₁.abs_le, add_mul]⟩ (C.duration_nonneg _) (fun _ => mem ..)
    (fun p q d _ e => lip i _ _ d (e _ (by simp)))
    (fun y e p => ⟨C.duration_nonneg .., by simp [Finset.mem_singleton.1 e], fun a l => (C.label_eq (by linarith)).2.symm⟩)
    (fun p o l y e => by
      obtain ⟨a, -, f, -⟩ := (C.duration_eq_zero_or_exists_atom (x i) p).resolve_left ((abs_nonneg _).trans_lt l).ne'
      exact ⟨a, Finset.mem_singleton.1 e ▸ f ▸ supp i _ o.ne'⟩)
    (fun p => le_of_eq (by rw [Finset.sum_singleton]; ring_nf))
  have small (i : ι) (p : P) : |F i (C.label (x i) p) * C.life (x i) p| ≤ (1 + ‖x i‖) ^ m * A * majorant p :=
    (abs_of_nonneg (mul_nonneg (mem ..).1 (C.duration_nonneg ..))).trans_le ((mul_le_of_le_one_left (C.duration_nonneg ..) (mem ..).2).trans (life ..))
  have S (p : P) := ((sum.mul_right (A * majorant p)).of_norm_bounded (f := fun i => ε i * (F i (C.label (x i) p) * C.life (x i) p)) fun i => by
    have := pos i; grw [Real.norm_eq_abs, abs_mul, small, abs_of_nonneg this]; exact le_of_eq (by ring)).hasSum
  have T := (sum.of_nonneg_of_le pos fun i => le_mul_of_one_le_right (pos i) (one_le_pow₀ (by simp))).hasSum
  have size (i : ι) : SizeLE (fun p => ε i * V i p) (ε i * (1 + ‖x i‖) ^ m * A + ε i * (M₂ + M₃)) :=
    (SizeLE.const_mul (M := (1 + ‖x i‖) ^ m * A + (M₂ + M₃)) (fun p => abs_le.2 (by
      constructor <;> linarith [abs_le.1 (hV i p), abs_le.1 (small i p), s₂.le p, s₃.le p, s₃.neg_le p])) (pos i)).mono (le_of_eq (by ring))
  have total := (sum.mul_right A).add (T.summable.mul_right (M₂ + M₃))
  refine ⟨_, S, _, .tsum (fun i => (cV i).const_mul (pos i)) size total, (((Z.mul (∑' i, ε i)).of_le fun p =>
    (((S p).add (T.mul_right (H p))).sub (SizeLE.summable size total p).hasSum).norm_le_of_bounded (T.mul_right _) fun i => ?_).add
    (t.mul (∑' i, ε i))).congr fun p => by ring⟩
  rw [← mul_add, ← mul_sub, norm_mul, Real.norm_of_nonneg (pos i)]
  exact mul_le_mul_of_nonneg_left (hV i p) (pos i)

theorem exists_nearly_half [HasField n] (h : HasUnits c) (f : ∀ p, (c p).IsFixed) (hw : 0 < w) (N : ℕ) [NeZero N] : ∃ (H : P → ℝ) (k : ℕ),
    ∀ φ : Test (Fin n) ℝ, φ.level ∣ N → (∀ v, (1 + ‖real v‖) ^ k * |φ v| ≤ 1) → Nearly c fun p => H p + half (c p) w φ := by
  obtain ⟨ρ, C⟩ := exists_atomFamily h f hw
  obtain ⟨C⟩ := C N N
  generalize ρ / N = r at C
  have hr := C.radius_pos
  obtain ⟨x, ω, K, hK, sum, mem, one, supp, lip⟩ := exists_tents n (r := r / 4) (by positivity)
  obtain ⟨m, W⟩ := C.exists_series h hw
  let ε (i : Fin n → ℤ) := (1 + r / 4) ^ (m + (n + 2)) / (1 + ‖x i‖) ^ (m + (n + 2))
  have pos (i : Fin n → ℤ) : 0 < ε i := by positivity
  refine ⟨fun p => ∑' i, ε i * (ω i (real (C.label (x i) p)) * C.life (x i) p) - (2 * ∑' i, ε i + 1) * cutTime (c p) w, m + (n + 2), fun φ d le => ?_⟩
  have L := Test.hasLevel_iff.2 ⟨NeZero.ne N, d⟩
  have small {i v} (z : ω i (real v) ≠ 0) : (1 + φ v / ε i) / 2 ∈ Icc 0 1 := by
    have : |φ v / ε i| ≤ 1 := by
      rw [abs_div, abs_of_pos (pos i), div_le_one (pos i), le_div_iff₀' (by positivity)]
      grw [one_add_norm_le (supp _ _ z), mul_pow, mul_assoc, le, mul_one]
    constructor <;> linarith [abs_le.1 this]
  obtain ⟨u, S, near⟩ := W (x := x) (K := K + φ.seminorm (m + (n + 2) + 1)) (F := fun i v => ω i (real v) * ((1 + φ v / ε i) / 2)) (fun i => (pos i).le)
    ((sum.mul_left ((1 + r / 4) ^ (m + (n + 2)))).congr fun i => by dsimp only [ε]; rw [pow_add (1 + ‖x i‖) m]; field_simp)
    (fun i v => by
      by_cases z : ω i (real v) = 0
      exacts [by simp [z], unitInterval.mul_mem (mem ..) (small z)])
    (fun i v z => supp _ _ (left_ne_zero_of_mul z)) fun i u v d b => by
      have l : |ω i (real u) - ω i (real v)| ≤ K * d := by grw [lip, ← map_sub, b.1]
      have o := mul_nonneg (φ.seminorm_nonneg (m + (n + 2) + 1)) ((norm_nonneg _).trans b.1)
      have e (y : ω i (real u) ≠ 0) (z : ω i (real v) ≠ 0) : |(1 + φ u / ε i) / 2 - (1 + φ v / ε i) / 2| ≤ φ.seminorm (m + (n + 2) + 1) * d := by
        rw [← sub_div, add_sub_add_left_eq_sub, ← sub_div, abs_div, abs_div, abs_two, abs_of_pos (pos i)]
        exact (half_le_self (by positivity)).trans ((div_le_iff₀' (pos i)).2 ((abs_sub_le_seminorm L _ b (supp _ _ y) (supp _ _ z)).trans_eq (mul_assoc ..)))
      have hu := @small i u
      have hv := @small i v
      have a := mem i (real u)
      have a' := mem i (real v)
      rw [add_mul]
      generalize (1 + φ u / ε i) / 2 = s, (1 + φ v / ε i) / 2 = t, ω i (real u) = y, ω i (real v) = z at l e hu hv a a'
      simp only [abs_le, mem_Icc] at l e hu hv a a' ⊢
      obtain rfl | hy := eq_or_ne y 0 <;> obtain rfl | hz := eq_or_ne z 0
      · constructor <;> linarith
      · have := hv hz; constructor <;> nlinarith only [this, l, a', o]
      · have := hu hy; constructor <;> nlinarith only [this, l, a, o]
      · have := hu hy; have e := e hy hz; constructor <;> nlinarith only [this, l, a', o, e]
  refine ((near.mul zero_le_two).add ((nearly_cutTime h hw).mul (r := 1 - φ 0) (by simpa using le_of_abs_le (by simpa using le 0)))).of_tiny
    ((C.sum (φ := φ) (fun _ => L.support) fun u v b => L.periodic (by simpa [sub_eq_zero] using b.1) (lattice_le_of_dvd C.dvd b.2)).congr fun p => ?_)
  have A : Summable fun a : C.Atom p => |φ (C.pos a)| * C.age a := by
    obtain ⟨j, A, H⟩ := C.growth
    refine ((summable_of_sum_le (fun a => div_nonneg (C.age_pos a).le (by positivity)) (H p)).mul_left (φ.seminorm j)).of_nonneg_of_le
      (fun a => mul_nonneg (abs_nonneg _) (C.age_pos a).le) fun a => ?_
    have := C.age_pos a
    grw [← φ.le_seminorm j (C.pos a), Real.norm_eq_abs]; exact le_of_eq (by field_simp)
  have B : Summable fun z : C.Atom p × (Fin n → ℤ) => ω z.2 (real (C.pos z.1)) * φ (C.pos z.1) * C.age z.1 := by
    have (a : C.Atom p) : HasSum (fun i => |ω i (real (C.pos a)) * φ (C.pos a) * C.age a|) (|φ (C.pos a)| * C.age a) := by
      simpa [abs_of_nonneg (mem ..).1, abs_of_pos (C.age_pos a), mul_assoc] using (one (real (C.pos a))).mul_right (|φ (C.pos a)| * C.age a)
    exact .of_abs ((summable_prod_of_nonneg fun _ => abs_nonneg _).2 ⟨fun a => (this a).summable, A.congr fun a => (this a).tsum_eq.symm⟩)
  have B₁ := B.hasSum.prod_fiberwise fun a => ((one (real (C.pos a))).mul_right (φ (C.pos a))).mul_right (C.age a)
  have B₂ := ((Equiv.prodComm ..).hasSum_iff.2 B.hasSum).prod_fiberwise fun i =>
    C.hasSum_local (F := fun v => ω i (real v) * φ v) (x := x i) (fun v z => by linarith [supp _ _ (left_ne_zero_of_mul z)]) p
  simp only [one_mul] at B₁ ⊢
  rw [B₁.tsum_eq, ((((S p).mul_left 2).sub B₂).congr_fun (g := fun i => ε i * (ω i (real (C.label (x i) p)) * C.life (x i) p))
    fun i => by have := pos i; field_simp; ring).tsum_eq]
  ring

end FormsAsCovers.Boundary.Half
