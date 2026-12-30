import Gln.GaussianModel.AllRanks.Growth.ResidueField
import Gln.GaussianModel.AllRanks.Growth.Stepanov

noncomputable section

namespace Grand.Growth

open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology 𝔸 Matrix Finset Real Function Far

variable {τ : Scale} {L Ω : Lin} [World L] [Tensor Ω] (W : AllFields τ L) {n N : ℕ} [HasField n] {p : Nat.Primes} {Y : FarRule L n Unit} {K : ℝ}

omit [HasField n] in
theorem exists_grid {m : ℕ} {J : Type} [Fintype J] {φ : J → (Fin m → ZMod p) → Fin n → ZMod p} {M : J → (Fin m → ZMod p) → Ω.Sub Unit} {P : J → ℕ → (Fin m → ZMod p) → Prop}
    {y : J → Fin m → ZMod p} {ℓ : ℕ} {l e : ℝ} (line : ∀ b x i, ∃ u v, ∀ c, u + c • v = φ b (update x i c))
    (large : Fintype.card J * #(cube n l) + ℓ ≤ p) (start : ∀ b, Separates l (φ b (y b)) ∧ P b 0 (y b))
    (step : ∀ b, ∀ j ≤ m, ∀ x i (C : Finset (ZMod p)), #C = ℓ → Separates l (φ b x) → P b j x → (∀ c ∈ C, Separates l (φ b (update x i c))) →
      ∀ Z, ∃ c, (c ∈ C ∧ P b (j + 1) (update x i c)) ∧ exc Z (M b x) ≤ exc Z (M b (update x i c)) + e) :
    ∃ (T : Finset _) (x : J → _), #T = ℓ ^ m ∧ (∀ b, x b ∈ T ∧ P b m (x b)) ∧
      rk (univ.inf fun b => M b (x b)) ≤ rk (univ.inf fun b => M b (y b)) + m * (Fintype.card J * e) := by
  have key (S : Finset (Fin m)) : ∃ (C : Fin m → Finset (ZMod p)) (x : J → Fin m → ZMod p), (∀ i ∈ S, #(C i) = ℓ ∧ ∀ b, x b i ∈ C i) ∧
      (∀ b, Separates l (φ b (x b)) ∧ P b #S (x b)) ∧ rk (univ.inf fun b => M b (x b)) ≤ rk (univ.inf fun b => M b (y b)) + #S * (Fintype.card J * e) := by
    induction S using Finset.cons_induction with
    | empty => exact ⟨fun _ => ∅, y, by simp [start]⟩
    | cons i S m ih =>
      obtain ⟨C, x, grid, ok, le⟩ := ih
      choose u v line using fun b => line b (x b) i
      obtain ⟨D, sub, card⟩ := exists_subset_card_eq (n := ℓ) (s := (image₂ (fun b (t : Fin n → ℤ) => -(u b ⬝ᵥ (t ·)) / v b ⬝ᵥ (t ·)) univ (cube n l))ᶜ)
        (by grw [card_compl, card_image₂_le, card_univ, ZMod.card]; omega)
      have sep (b) (c) (mem : c ∈ D) : Separates l (φ b (update (x b) i c)) := fun t k z => by
        rw [← line, add_dotProduct, smul_dotProduct, smul_eq_mul] at z
        by_cases zero : v b ⬝ᵥ (t ·) = 0
        · exact (ok b).1 t k (by rw [← update_eq_self i (x b), ← line]; simpa [zero] using z)
        · exact (mem_compl.1 (sub mem) (mem_image₂.2 ⟨b, mem_univ b, t, k, by field_simp; linear_combination -z⟩)).elim
      obtain ⟨c, h, le'⟩ := exists_replace univ fun b _ => step b #S (by simpa using S.card_le_univ) (x b) i D card (ok b).1 (ok b).2 (sep b)
      rw [card_cons]
      exact ⟨update C i D, fun b => update (x b) i (c b), (forall_mem_cons ..).2 ⟨by simp [card, h], fun k h => by simpa [ne_of_mem_of_not_mem h m] using grid k h⟩,
        fun b => ⟨sep b _ (h b (mem_univ b)).1, (h b (mem_univ b)).2⟩, by rw [card_univ] at le'; push_cast; linarith⟩
  obtain ⟨C, x, grid, ok, le⟩ := key univ
  rw [card_fin] at ok le
  exact ⟨Fintype.piFinset C, x, by simp [grid], fun b => ⟨by simp [grid], (ok b).2⟩, le⟩

structure Bounded (N : ℕ) (K : ℝ) (x : Pos × Cond n) : Prop where
  box : Boxed N K x.1 x.2.1
  level : HasLevel N x.2.1
  lipschitz {u v δ} : finite u = finite v → (∀ i, |real u i - real v i| ≤ δ) → |x.2.1 u - x.2.1 v| ≤ K * δ
  card_le : ∀ᶠ g in recedingFilter n, #(vectors g x.2.1) ≤ K * density g

theorem Rule.Lipschitz.exists_bounded [NeZero n] (h : Y.Lipschitz) : ∃ N K, N ≠ 0 ∧ 1 ≤ K ∧ ∀ x ∈ Y.labels, Bounded N K x := by
  obtain ⟨N, h, ne⟩ := ((Y.labels.eventually_all.2 fun x m => (eventually_boxed x.1 x.2.1).and (h x m).eventually).and divisible_ne_zero).exists
  refine ⟨N, ((eventually_ge_atTop 1).and (Y.labels.eventually_all.2 fun x m => ?_)).exists.imp fun _ => And.intro ne⟩
  obtain ⟨⟨C, lip, C0⟩, D, card⟩ := And.intro ((h x m).2.and (eventually_ge_atTop 0)).exists (Mirror.exists_card_le x.2.1.hasCompactSupport.isCompact)
  filter_upwards [(h x m).1, eventually_ge_atTop (C * √n), eventually_ge_atTop D] with K box a b
  refine ⟨box, ⟨box.finite_mem, fun u y m => ?_⟩, fun {u v δ} e le => (lip u v (by simp [e])).trans ?_, card.mono fun g le => ?_⟩
  · simpa [sub_eq_zero] using lip (u + 𝔸.vec 0 y) u (by simpa)
  · have z := (abs_nonneg _).trans (le 0)
    grw [EuclideanSpace.norm_eq, sum_le_sum (g := fun _ => δ ^ 2) fun i _ => pow_le_pow_left₀ (norm_nonneg _) (le i) 2, ← a]; simp [z, mul_assoc]
  · grw [← (div_le_iff₀ (density_pos g)).1 (le.trans b)]; gcongr; exact fun t m => (Set.Finite.mem_toFinset _).2 (subset_tsupport _ (mem_vectors.1 m))

section Numbers
omit [HasField n]

variable {U E : ℝ} (U1 : 1 ≤ U) (E1 : 1 ≤ E)
include U1 E1

theorem rounding_le {a b : ℝ} (z : 0 ≤ a) (l : a + b ≤ U) : (a + b * (U * U * E * (U ^ n / E))) / U ^ (n + 4) + 0 ≤ U⁻¹ := by
  rw [show U * U * E * (U ^ n / E) = U ^ (n + 2) by field_simp; ring]
  grw [le_mul_of_one_le_right z (one_le_pow₀ (n := n + 2) U1), ← add_mul, l]; exact le_of_eq (by field_simp; ring)

theorem orders_le (K1 : 1 ≤ K) (l : K ≤ U) (l' : 3 * (N * n * K + 1) ≤ U) : (3 * (N * n * (U ^ n / E) * K + 1)) ^ n * K ≤ U ^ ((n + 1) * n + 1) := by
  rw [pow_succ, pow_mul, pow_succ]; gcongr ?_ ^ _ * ?_
  grw [← E1, div_one]; nlinarith [one_le_pow₀ (n := n) U1]

theorem speed_le {C X h r : ℝ} {k p : ℕ} (X0 : 0 < X) (c : 8 * C ≤ U) (card : k ≤ U) (depth : U⁻¹ ≤ h) (size : p ≤ 3 * (U * (E * X) ^ n)) (dense : X ^ n ≤ r) :
    C * k * (p / r * U ^ ((n + 1) * n + 1) * E ^ n + 1) / h ^ 3 ≤ U ^ ((n + 1) * n + 7) * (E ^ n) ^ 2 / 2 := by
  have ⟨_, _⟩ := And.intro ((pow_pos X0 n).trans_le dense) (depth.trans_lt' (by positivity) : 0 < h)
  calc _ ≤ U / 8 * U * (3 * (U * (E * X) ^ n) / X ^ n * U ^ ((n + 1) * n + 1) * E ^ n + U ^ ((n + 1) * n + 2) * (E ^ n) ^ 2) / U⁻¹ ^ 3 := by
        gcongr; exacts [by linarith, one_le_mul_of_one_le_of_one_le (one_le_pow₀ U1) (one_le_pow₀ (one_le_pow₀ E1))]
    _ = _ := by field_simp; ring

end Numbers

variable (bd : ∀ x ∈ Y.labels, Bounded N K x) (K1 : 1 ≤ K)
include bd K1

theorem exists_lines [NeZero n] : ∃ C : ℝ, ∀ {ρ} (𝒞 : Counter Y ρ), 𝒞.IsFar W → 𝒞.depth ≤ 1 → ∀ R, ∀ᶠ l in atTop, ∀ {p} (𝕜 : Residue W p) {σ G Θ R' r}, Selects 𝕜 σ → IsSimple σ →
    HasAction G Θ → Coarse p R R' G → (N : ZMod p) ≠ 0 → r = density G * (p : ℕ) / (p : ℕ) ^ n →
    (∀ x ξ, cast _ Θ *ᵥ x = σ (gen n) • x → Separates l x → 𝒞.Low 𝕜.neutral (family 𝕜 N G r (exp ξ) x)) ∧
    ∀ {I : Type} [Fintype I] [Nonempty I] (F : Factors I Y.sites) {ξ : I → ℝ} {D κ a x k} {y : ZMod p → Fin n → ZMod p} {S : Finset (ZMod p)},
      (∃ u v, ∀ c, u + c • v = y c) → (∀ c, cast _ Θ *ᵥ y c = σ (gen n) • y c) → y k = x → (∀ i, exp (ξ i) ∈ Set.Icc 1 D) → 0 ≤ κ → κ * K ≤ r →
      (∀ x ∈ Y.labels, ∀ y : Fin n → ZMod p, order N G x.2.1 y ≤ κ) → C * Fintype.card I * ((p : ℕ) / r * κ * D + 1) / 𝒞.depth ^ 3 ≤ #S → Separates l x →
      (∀ c ∈ S, Separates l (y c)) → (∀ i, 𝒞.Regular 𝕜.neutral a (family 𝕜 N G r (exp (ξ i)) x)) → a ≤ 𝒞.slack →
      ∀ Z, ∃ c ∈ S, (∀ i, 𝒞.Regular 𝕜.neutral (a + 9) (family 𝕜 N G r (exp (ξ i)) (y c))) ∧ exc Z (F.kernel 𝕜.neutral fun i => family 𝕜 N G r (exp (ξ i)) x) ≤
        exc Z (F.kernel 𝕜.neutral fun i => family 𝕜 N G r (exp (ξ i)) (y c)) + 𝒞.step I := by
  obtain ⟨M', parallel⟩ := exists_parallel (fun x : Y.labels => x.1.2.1) fun x => (bd x x.2).level
  obtain ⟨M, M0, lM⟩ := ((eventually_gt_atTop 0).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (M' * K))).exists
  refine ⟨1152 * K * M ^ 2, fun 𝒞 far thin R => ?_⟩
  have h0 := 𝒞.depth_pos
  filter_upwards [eventually_crosses (far.eventually_low.and (parallel (𝒞.depth / 6 / K) ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩)) R,
    eventually_ge_atTop 1] with l recede l1 p 𝕜 σ G Θ R' r sel simple act coarse unit er
  have ⟨p0, _⟩ := And.intro p.2.pos (density_pos G)
  have r0 : 0 < r := er ▸ by positivity
  have key {x} (eigen : cast _ Θ *ᵥ x = σ (gen n) • x) (sep : Separates l x) :
      (∀ ξ, 𝒞.Low 𝕜.neutral (family 𝕜 N G r (exp ξ) x)) ∧ Parallel (fun x : Y.labels => order N G x.1.2.1) x (𝒞.depth / 6 / K * r) (M' * r) := by
    obtain ⟨g, α, c, stable, β, lin, lift⟩ := exists_crosses coarse.integral unit (fun z : x = 0 => sep.ne_zero l1 0 (congrFun z 0)) act simple eigen
    obtain ⟨low, parallel⟩ := recede coarse sep c
    rw [er, ← c.density_eq]
    exact ⟨fun ξ => ((Counter.Low.reduce 𝕜 fun m => by simpa using low stable _ lin _).congr (close_farModel 𝕜 sel lift (u := fun _ => 1) (fun x m => (bd x m).level) unit
      c.choose_spec.choose_spec.1.integral ξ fun _ => Lin.Map.isUnit_iff.1 isUnit_one)).congr (c.close_family 𝕜 (fun x m => (bd x m).level) unit (exp_pos ξ)), parallel c unit⟩
  refine ⟨fun x ξ eigen sep => (key eigen sep).1 ξ, fun {I _ _} F {ξ D κ a x k y S} ⟨u, v, line⟩ eigen eq range κ0 big le many sep seps reg slack Z => ?_⟩
  subst eq
  have D1 := (range (Classical.arbitrary I)).1.trans (range _).2
  have pencil (i) := isPencil_family (𝕜 := 𝕜) Y.labels (one_pos.trans_le K1) (fun x m => (bd x m).box.width) κ0 le r0 big (range i) (by positivity : 0 < 𝒞.depth / 6) M0 lM
    u v (Set.insert_nonempty k S) fun c m => line c ▸ (key (eigen c) (m.elim (fun e => by rwa [e]) (seps c))).2
  simp only [line, mul_div_cancel₀ _ (by norm_num : (6 : ℝ) ≠ 0)] at pencil
  obtain ⟨c, m, r, le⟩ := F.exists_mem (j := 𝕜.neutral) (T := fun c i => family 𝕜 N G r (exp (ξ i)) (y c)) reg slack (by positivity) (by positivity)
    pencil (fun c m i => (key (eigen c) (seps c m)).1 _) (many.trans' (by field_simp; nlinarith)) Z
  exact ⟨c, m, r, le.trans (add_le_add le_rfl (by have ⟨_, _⟩ := And.intro 𝒞.δ_pos (unit_pos I 𝒞.ρ_pos); unfold Counter.step; gcongr))⟩

theorem eventually_close (R : ℝ) : ∀ᶠ l in atTop, ∀ {p} (𝕜 : Residue W p) {G G' g α R' r d T t} {x : Fin n → ZMod p}, Crosses N G g α x → Separates l x → (N : ZMod p) ≠ 0 →
    Coarse p R R' G → Coarse p R R' G' → 0 ≤ R * R' → 0 < T → 0 < t → 0 < r → d = density G' * (p : ℕ) / (p : ℕ) ^ n → density g ∈ Set.Icc r (2 * r) → d ∈ Set.Icc r (2 * r) →
    |density g - d| ≤ T⁻¹ * r ∧ (∀ i j, |(realGL G').1 i j - (realGL G).1 i j| ≤ R / (p : ℕ) / T) ∧ (∀ i j, (finiteGL G').1 i j - (finiteGL G).1 i j ∈ multiples (N * N : ℕ)) →
      Close Y.labels ((2 + 4 * K ^ 3 + 4 * K ^ 4 * n ^ 2 * (R * R')) / T) (𝕜.farModel g α t) (family 𝕜 N G' d t x) := by
  filter_upwards [eventually_crosses (Y.labels.eventually_all.2 fun x m => (bd x m).card_le) R]
    with l card p 𝕜 G G' g α R' r d T t x c sep unit coarse coarse' R0 T0 t0 r0 ed range range' ⟨near, real, level⟩
  obtain ⟨g', c', h⟩ := c.move coarse'.integral level
  obtain rfl := ed.trans c'.density_eq.symm
  have p0 := p.2.pos
  refine ((close_near 𝕜 (K := K) (K' := 4 * K) (η' := K * (K * n ^ 2 * (R * R') / T)) t0 r0 range.1 range'.1 near (by positivity) fun y m =>
    ⟨(bd y m).box.width, (bd y m).box.abs_le, ?_, fun t => ?_⟩).trans (c'.close_family 𝕜 (fun x m => (bd x m).level) unit t0)).mono (le_of_eq (by ring))
  · grw [card coarse sep c y m, card coarse' sep c' y m, range.2, range'.2]; linarith
  by_cases! zero : y.2.1 (address g t) = 0 ∧ y.2.1 (address g' t) = 0
  · rw [zero.1, zero.2, sub_self, abs_zero]; positivity
  obtain ⟨fin, z, e', e⟩ := h t
  have le : ∀ i, |z i| ≤ n * ((p : ℕ) * R' * K) :=
    (not_or_of_imp zero).elim (fun ne => coarse.abs_le (e ▸ (bd y m).box.real_le ne)) fun ne => coarse'.abs_le (e' ▸ (bd y m).box.real_le ne)
  refine (bd y m).lipschitz fin.symm fun i => ?_
  rw [e, e', abs_sub_comm, ← Pi.sub_apply, ← sub_mulVec]
  exact (abs_dotProduct_le (real i) le).trans_eq (by field_simp)

def secondExp (n : ℕ) [HasField n] : ℕ := (n + 5) * (n * n + (n * n + n * n) + 1) + ((n + 1) * n + 7) * (frank n - 1)

theorem count_residue [NeZero n] (ne : N ≠ 0) : ∀ᶠ U : ℝ in atTop, ∀ {ρ} (𝒞 : Counter Y ρ) {I : Type} [Fintype I] [Nonempty I] (F : Factors I Y.sites) {ξ : I → ℝ} {A E : ℝ},
    𝒞.IsFar W → 𝒞.depth ∈ Set.Icc U⁻¹ 1 → 0 ≤ A → A + 2 + 9 * n ≤ 𝒞.slack → Fintype.card I ≤ U → 1 ≤ E → (∀ i, exp (ξ i) ∈ Set.Icc 1 (E ^ n)) → ∀ Λ : ℕ, ∀ᶠ X in atTop,
    ∀ {p} (𝕜 : Residue W p) {σ} {J : Type} [Fintype J] (g : J → _) (α : J → Fin n → ℤ), Selects 𝕜 σ → (∀ b, Lifts (g b) (α b) σ) → Fintype.card J ≤ Λ → ((p : ℕ) : ℝ) ∈ Set.Icc (U * (E * X) ^ n) (3 * (U * (E * X) ^ n)) →
      (∀ b, Shaped X (g b) ∧ Separates (E * X) (α b · : _ → ZMod p) ∧ ∀ i, 𝒞.Regular 𝕜.neutral A (𝕜.farModel (g b) (α b) (exp (ξ i)))) →
      1 - rk (univ.inf fun b => F.kernel 𝕜.neutral fun i => 𝕜.farModel (g b) (α b) (exp (ξ i))) ≤
        U ^ secondExp n * (E ^ n) ^ (2 * (frank n - 1)) * (2 * unit I ρ) + Λ * (n * 𝒞.step I) := by
  classical
  obtain ⟨⟨C, lines⟩, C₁, -, C₂, -, crosses⟩ := And.intro (exists_lines W bd K1) (exists_coarse n)
  filter_upwards [eventually_ge_atTop 5, eventually_ge_atTop C₁, eventually_ge_atTop C₂, eventually_ge_atTop (8 * C), eventually_ge_atTop K,
    eventually_ge_atTop (3 * (N * n * K + 1)), eventually_ge_atTop (N * N : ℝ), eventually_ge_atTop (2 + 4 * K ^ 3 + 4 * K ^ 4 * n ^ 2), eventually_ge_atTop (n ^ 2 * genBound n)]
    with U five b1 b2 b3 b4 b5 b6 b7 b8 ρ 𝒞 I _ _ F ξ A E far depth A0 slack card E1 range Λ
  have U1 : 1 ≤ U := by linarith only [five]
  obtain ⟨l, lines, close, l1⟩ := ((lines 𝒞 far depth.2 (U * U * E)).and ((eventually_close W bd K1 (U * U * E)).and (eventually_ge_atTop 1))).exists
  have one : 1 ≤ U ^ ((n + 1) * n + 7) * (E ^ n) ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ U1) (one_le_pow₀ (one_le_pow₀ E1))
  obtain ⟨ℓ, lo, hi⟩ : ∃ ℓ : ℕ, _ < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ _ := ⟨_, Nat.div_two_lt_floor one, Nat.floor_le (zero_le_one.trans one)⟩
  have lim := tendsto_pow_atTop (α := ℝ) (NeZero.ne n)
  filter_upwards [eventually_separates n l (U ^ n / E), eventually_gt_atTop 0, lim.eventually_ge_atTop (U ^ ((n + 1) * n + 1) * K),
    lim.eventually_gt_atTop (N + (Λ * #(cube n l) + ℓ) : ℕ),
    (tendsto_nat_ceil_atTop.comp lim).eventually (eventually_forall_ge_atTop.2 (eventually_isSimple n))] with X separates X0 dense large simple p 𝕜 σ J _ g α sel lifts few size h
  have p0 := p.2.pos
  replace large := Nat.cast_lt.1 (large.trans_le (size.1.trans' (by grw [← U1, ← E1]; simp)))
  have inv : (N : ZMod p) ≠ 0 := Mirror.natCast_ne_zero ne (mod_cast by omega)
  replace simple := simple p (Nat.ceil_le.2 (size.1.trans' (by grw [← U1, ← E1]; simp))) σ
  choose G x c act coarse using fun b => crosses (h b).1 E1 U1 inv size (h b).2.1 simple (lifts b)
  choose Θ act eigen using act
  replace coarse (b) : Coarse p (U * U * E) (U ^ n / E) (G b) := ⟨(coarse b).integral, fun i j => by grw [(coarse b).le, b1],
    fun i j => by grw [(coarse b).inv_le, b2, mul_pow_sub_one (NeZero.ne n)]⟩
  have sep (b) := separates (h b).1 (coarse b) (c b)
  have within (b) := Set.mem_Icc.2 ⟨(h b).1.le_density, (h b).1.density_le⟩
  obtain ⟨rep, classes, same, near⟩ := exists_classes (N := N * N) (T := U ^ (n + 4)) coarse (by positivity) (by positivity) within (by positivity)
    (by push_cast; exact b6.trans (le_self_pow₀ U1 (by omega))) fun b i j => ((act b).abs_le (coarse b).le (coarse b).inv_le i j).trans (by
      grw [b8.trans (le_self_pow₀ U1 two_ne_zero)]; exact le_of_eq (by field_simp; ring))
  let T b y i := family 𝕜 N (G b) (density (g b)) (exp (ξ i)) y
  replace close (b i) : Close Y.labels 𝒞.depth (𝕜.farModel (g b) (α b) (exp (ξ i))) (T (rep b) ((x b 0)⁻¹ • x b) i) :=
    ((close 𝕜 (c b) (sep b) inv (coarse b) (coarse (rep b)) (by positivity) (by positivity) (exp_pos _) (by positivity) (c _).density_eq (within b) (within _) (near b)).trans
      (close_family_smul 𝕜 (density_pos _) (exp_pos _) (inv_ne_zero ((sep b).ne_zero l1 0)))).mono (depth.1.trans' (rounding_le U1 E1 (by positivity) b7))
  replace lines (b) := lines 𝕜 sel simple (act b) (coarse b) inv (c b).density_eq
  have sep' (b) : Separates l ((x b 0)⁻¹ • x b) := fun t m z => sep b t m (by simpa [(sep b).ne_zero l1 0] using z)
  choose o φ inside onto using fun b => exists_chart (act b).charpoly_eq simple 0
  choose z ez using fun b => onto (rep b) ((x b 0)⁻¹ • x b) (by rw [same, mulVec_smul, eigen, smul_comm]) (inv_mul_cancel₀ ((sep b).ne_zero l1 0))
  simp only [← ez] at sep' close
  have line (b y i) : ∃ u v, ∀ c, u + c • v = o b + φ b (update y i c) := ⟨o b + φ b (update y i 0), φ b (Pi.single i 1), fun c => by
    rw [add_assoc, ← map_smul, ← map_add]; congr 2; ext k; by_cases h : k = i <;> simp [h]⟩
  have rank := (Nat.sub_le _ 1).trans (frank_le n)
  obtain ⟨grid, y, size', mem, le⟩ := exists_grid (φ := fun b y => o (rep b) + φ (rep b) y) (M := fun b y => F.kernel 𝕜.neutral (T (rep b) (o (rep b) + φ (rep b) y)))
    (e := 𝒞.step I) (ℓ := ℓ) (P := fun b j y => ∀ i, 𝒞.Regular 𝕜.neutral (A + 2 + 9 * j) (T (rep b) (o (rep b) + φ (rep b) y) i)) (fun _ => line _) (by grw [few]; omega)
    (fun b => ⟨sep' b, fun i => (((h b).2.2 i).close (close b i) ((lines _).1 _ _ (inside ..) (sep' b))).mono (by simp)⟩)
    fun b j le y k S eq a reg seps Z => ((lines (rep b)).2 F (k := y k) (line (rep b) y k) (fun _ => inside ..) (by rw [update_eq_self]) range (by positivity) (dense.trans (within _).1)
      (fun x m y => ((coarse _).order_le (bd x m).box ne (by positivity) y).trans (orders_le U1 E1 K1 b4 b5))
      (eq ▸ lo.le.trans' (speed_le U1 E1 X0 b3 card depth.1 size.2 (within _).1)) a seps reg (by grw [le, rank, slack]) Z).imp
        fun _ h => ⟨⟨h.1, fun i => (h.2.1 i).mono (by push_cast; linarith only)⟩, h.2.2⟩
  have n0 := n.cast_nonneg (α := ℝ)
  have ⟨δ0, u0⟩ := And.intro 𝒞.δ_pos (unit_pos I 𝒞.ρ_pos)
  have step : 6 * 𝒞.δ * unit I ρ ≤ 𝒞.step I := by unfold Counter.step; gcongr; linarith only [slack, A0, n0]
  have first := (abs_sub_le_iff.1 ((abs_rk_sub_le ..).trans ((dist_finsetInf ..).trans (sum_le_sum fun b (_ : b ∈ univ) =>
    (F.dist_kernel_le (h b).2.2 (by linarith only [slack, n0]) (close b)).trans step)))).2
  have last := (corank_finsetInf (univ.image fun b => (rep b, y b)) fun z => F.kernel 𝕜.neutral (T z.1 (o z.1 + φ z.1 z.2))).trans
    (sum_le_sum (g := fun _ => 2 * unit I ρ) (forall_mem_image.2 fun b _ => F.corank_kernel (mem b).2 (by grw [rank, slack])))
  simp only [sum_const, nsmul_eq_mul, inf_image, comp_def, card_univ] at first last
  grw [card_le_card (t := univ.image rep ×ˢ grid) (image_subset_iff.2 fun b m => mem_product.2 ⟨mem_image_of_mem rep m, (mem b).1⟩), card_product, size', Nat.cast_mul,
    Nat.cast_pow, classes, hi, five, ← pow_succ', mul_pow, ← pow_mul, ← pow_mul U, ← pow_mul (E ^ n), ← mul_assoc (U ^ _), ← pow_add] at last
  have s0 : 0 ≤ 𝒞.step I := step.trans' (by positivity)
  grw [Nat.cast_pred (fieldRank_pos n), (Nat.cast_le.2 (frank_le n) : (frank n : ℝ) ≤ n)] at le
  grw [← few, secondExp]; linarith only [first, last, le]

end Grand.Growth
