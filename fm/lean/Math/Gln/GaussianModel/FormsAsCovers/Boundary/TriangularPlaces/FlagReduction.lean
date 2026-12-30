import Gln.GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.IntegralLattice

noncomputable section
namespace FormsAsCovers.Boundary.Bars
open Grand Grand.𝔸 Grand.Chain Grand.Chain.Blocks MeasureTheory Set Filter Topology Submodule
variable {n k N : ℕ} {R : ℝ} {x y v : Fin n → 𝔸} {i j : Fin n} {t l : Fin n → Fin n → 𝔸} {O O' : Set (Fin n → 𝔸)} {H H' : Submodule ℚ (Fin n → 𝔸)}

structure Setup (O O' : Set (Fin n → 𝔸)) where
  (ε δ : ℝ)
  N : ℕ
  isOpen : IsOpen O
  pos : 0 < δ
  δ_le : n * δ * (2 * n + 2) < ε
  ε_le : ε * (2 * n + 1) ≤ slack n
  ne : N ≠ 0
  two : 2 ∣ N
  early : Bounds O N
  late : Bounds O' N
  low {k : ℕ} {t : Fin n → Fin n → 𝔸} {G : AddSubgroup (Fin n → 𝔸)} : (∀ i : Fin n, i < k → Std ε N i (t i) ∧ t i ∈ G) →
    ∀ x, (∀ j : Fin n, j < k → |real x j| ≤ 2 * n) → ∃ y ∈ G, ∀ j : Fin n, j < k → |real (x + y) j| < 1

theorem exists_setup {ε : ℝ} (p : 0 < ε) (z : N ≠ 0) (o : IsOpen O) (m : 0 ∈ O) (o' : O' ∈ 𝓝 0) : ∃ S : Setup O O', S.ε ≤ ε ∧ N ∣ S.N := by
  have := slack_pos n
  obtain ⟨e, low, e0, le⟩ := ((eventually_low n).and (Ioc_mem_nhdsGT (show 0 < min ε (slack n / (2 * n + 1)) by positivity))).exists
  obtain ⟨M, a, b, c, d, f⟩ := (divisible_ne_zero.and <| (divisible_dvd two_ne_zero).and <| (divisible_dvd z).and <|
    (eventually_bounds (o.mem_nhds m)).and (eventually_bounds o')).exists
  obtain ⟨δ, δ0, lt⟩ := exists_pos_mul_lt e0 (n * (2 * n + 2))
  exact ⟨⟨e, δ, M, o, δ0, by linarith, (le_div_iff₀ (by positivity)).1 (le_min_iff.1 le).2, a, b, d, f, low⟩, (le_min_iff.1 le).1, c⟩

def isolatingNhd : Set 𝔸 := {a | |a.1| < 1 ∧ a.2 ∈ Zhat}

theorem isOpen_isolatingNhd : IsOpen isolatingNhd := (isOpen_lt continuous_fst.abs continuous_const).inter (isOpen_Zhat.preimage continuous_snd)

theorem zero_mem_isolatingNhd : 0 ∈ isolatingNhd := by simp [isolatingNhd]

theorem eq_zero_of_mem_isolatingNhd {q : ℚ} (h : algebraMap ℚ 𝔸 q ∈ isolatingNhd) : q = 0 := by
  obtain ⟨m, rfl⟩ := algebraMap_mem_Zhat.1 h.2
  have : |(m : ℝ)| < 1 := by simpa using h.1
  exact mod_cast Int.abs_lt_one_iff.1 (mod_cast this)

theorem exists_rat_of_psi {a : 𝔸} (h : ∀ q : ℚ, psi (q • a) = 1) : ∃ q, algebraMap ℚ 𝔸 q = a := by
  obtain ⟨r, m⟩ := exists_sub_mem_Zhat a.2
  obtain ⟨z, e⟩ := fourierChar_eq_one.1 ((psi_eq m).symm.trans (one_smul ℚ a ▸ h 1))
  have re : (a - algebraMap ℚ 𝔸 (r + z)).1 = 0 := by simp [e]
  refine ⟨r + z, (eq_of_sub_eq_zero (Prod.ext re (eq_zero_of_multiples fun N z => (mem_multiples_iff (Nat.cast_ne_zero.2 z)).2 (psi_finite_eq_one.1 ?_)))).symm⟩
  rw [← smul_zero (A := ℝ) (N : ℚ)⁻¹, ← re]
  change psi ((N : ℚ)⁻¹ • (a - _)) = 1
  rw [smul_sub, AddChar.map_sub_eq_div, h, Algebra.smul_def, ← map_mul, psi_algebraMap, div_one]

def tailSpan (l : Fin n → Fin n → 𝔸) (k : ℕ) : Submodule 𝔸 (Fin n → 𝔸) := span 𝔸 (l '' {i | k ≤ i})

theorem mem_tailSpan (h : k ≤ j) : l j ∈ tailSpan l k := subset_span ⟨j, h, rfl⟩

theorem tailSpan_antitone (l : Fin n → Fin n → 𝔸) : Antitone (tailSpan l) := fun _ _ h => span_mono (image_mono fun _ => h.trans)

theorem exists_sum_smul_of_mem_tailSpan (m : x ∈ tailSpan l k) : ∃ c : Fin n → 𝔸, (∀ i : Fin n, i < k → c i = 0) ∧ ∑ i, c i • l i = x := by
  obtain ⟨c, s, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination _).1 m
  exact ⟨c, fun i h => (Finsupp.mem_supported' _ _).1 s i h.not_ge, by simp [Finsupp.linearCombination_apply, Finsupp.sum_fintype]⟩

theorem exists_smul_add_of_mem_tailSpan (m : x ∈ tailSpan l j) : ∃ a : 𝔸, ∃ y ∈ tailSpan l (j + 1), x = a • l j + y := by
  rw [tailSpan, ← mem_span_insert, ← image_insert_eq]; exact span_mono (image_mono fun i _ => by grind) m

theorem dotProduct_eq_zero_of_mem_tailSpan (m : y ∈ tailSpan l k) (h : ∀ i : Fin n, k ≤ i → l i ⬝ᵥ x = 0) : y ⬝ᵥ x = 0 := by
  obtain ⟨c, z, rfl⟩ := exists_sum_smul_of_mem_tailSpan m
  exact (sum_dotProduct ..).trans (Finset.sum_eq_zero fun i _ => (lt_or_ge i.1 k).elim (by simp [z i ·]) (by simp [h i ·]))

def Carries (k : ℕ) (l : Fin n → Fin n → 𝔸) (H : Submodule ℚ (Fin n → 𝔸)) : Prop := ∀ j : Fin n, k ≤ j → ∃ x ∈ H, x - l j ∈ tailSpan l (j + 1)

def Top (k : ℕ) (l : Fin n → Fin n → 𝔸) (x : Fin n → 𝔸) : Prop := ∀ j : Fin n, k ≤ j → (∀ i > j, l i ⬝ᵥ x = 0) → ∃ q, algebraMap ℚ 𝔸 q = l j ⬝ᵥ x

theorem exists_rat_dot (h : ∀ y ∈ H, psi (y ⬝ᵥ x) = 1) (m : y ∈ H) : ∃ q, algebraMap ℚ 𝔸 q = y ⬝ᵥ x :=
  exists_rat_of_psi fun q => smul_dotProduct q y x ▸ h _ (H.smul_mem q m)

theorem Carries.top (c : Carries k l H) (h : ∀ y ∈ H, psi (y ⬝ᵥ x) = 1) : Top k l x := fun j le z => by
  obtain ⟨y, m, d⟩ := c j le
  exact sub_eq_zero.1 (sub_dotProduct y _ x ▸ dotProduct_eq_zero_of_mem_tailSpan d z) ▸ exists_rat_dot h m

theorem Top.eq_zero {m : ℕ} (h : Top k l x) (le : k ≤ m) (s : ∀ j : Fin n, m ≤ j → l j ⬝ᵥ x ∈ isolatingNhd) (j : Fin n) : m ≤ j → l j ⬝ᵥ x = 0 := by
  induction j using WellFoundedGT.induction with | _ j ih
  intro k
  obtain ⟨q, e⟩ := h j (le.trans k) fun i lt => ih i lt (by omega)
  rw [← e, eq_zero_of_mem_isolatingNhd (q := q) (e ▸ s j k), map_zero]

def CoPrim (k : ℕ) (l : Fin n → Fin n → 𝔸) : Prop :=
  ∀ a : Fin n → ℚ, (∀ i : Fin n, ¬k ≤ i → a i = 0) → ∑ i, a i • l i ∈ integralVectors₃ n → ∀ i, ∃ m : ℤ, m = a i

theorem CoPrim.mono {m} (h : CoPrim k l) (le : k ≤ m) : CoPrim m l := fun a s => h a fun i _ => s i (by omega)

theorem isClosed_coPrim : IsClosed {l : Fin n → Fin n → 𝔸 | CoPrim k l} := by
  unfold CoPrim
  rw [ofPred_forall]
  exact isClosed_iInter fun a => isClosed_imp isOpen_const (isClosed_imp (isClopen_integralPoints.2.preimage (by fun_prop)) isClosed_const)

namespace Setup
variable (S : Setup O O')

theorem ε_pos : 0 < S.ε := lt_of_le_of_lt (by have := S.pos; positivity) S.δ_le

theorem le_slack : S.ε ≤ slack n := by nlinarith [S.ε_le, S.ε_pos, n.cast_nonneg (α := ℝ)]

theorem lt_ε : n * S.δ * 2 < S.ε := lt_of_le_of_lt (by have := S.pos; gcongr; simp) S.δ_le

theorem small : n * S.δ ≤ 100⁻¹ := by linarith [S.lt_ε, S.le_slack, slack_le' n]

def Close (k : ℕ) (l : Fin n → Fin n → 𝔸) : Prop :=
  ∀ j : Fin n, k ≤ j → ∀ i, |real (l j) i - if i = j then 1 else 0| < S.δ ∧ (finite (l j) i - if i = j then 1 else 0) ∈ multiples S.N

variable {S}

theorem isOpen_close : IsOpen {l | S.Close k l} := by
  simp only [Close, ofPred_forall]
  refine isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun i => ?_
  have c : Continuous fun l : Fin n → Fin n → 𝔸 => l j i := by fun_prop
  exact (isOpen_lt (c.fst.sub continuous_const).abs continuous_const).inter ((isOpen_multiples (Nat.cast_ne_zero.2 S.ne)).preimage (c.snd.sub continuous_const))

namespace Close
variable (h : S.Close k l)
include h

theorem mono {m} (le : k ≤ m) : S.Close m l := fun j a => h j (le.trans a)

theorem int (le : k ≤ j) : l j ∈ integralVectors₃ n := mem_lattice_one.2 fun i => by
  simpa using add_mem (mem_Zhat_of_multiples (h j le i).2) (show (if i = j then 1 else 0) ∈ Zhat by split_ifs <;> simp)

theorem dot_real (le : k ≤ j) (b : ∀ i, |real x i| ≤ R) : |(l j ⬝ᵥ x).1 - real x j| ≤ n * S.δ * R := by
  have := S.pos
  grw [show (l j ⬝ᵥ x).1 - real x j = ∑ i, (real (l j) i - if i = j then 1 else 0) * real x i by simp [dotProduct, Prod.fst_sum, sub_mul],
    Finset.abs_sum_le_sum_abs, Finset.sum_le_card_nsmul _ _ (S.δ * R) fun i _ => by grw [abs_mul, (h j le i).1, b]]
  simp [mul_assoc]

theorem dot_finite (le : k ≤ j) (m : x ∈ integralVectors₃ n) : (l j ⬝ᵥ x).2 - finite x j ∈ multiples S.N := by
  rw [show (l j ⬝ᵥ x).2 - finite x j = ∑ i, (finite (l j) i - if i = j then 1 else 0) * finite x i by simp [dotProduct, Prod.snd_sum, sub_mul]]
  exact sum_mem fun i _ => mul_one (S.N : ℚ) ▸ mul_mem_multiples (h j le i).2 (mem_lattice.1 m i)

theorem dotProduct_mem_isolatingNhd (le : k ≤ j) (m : x ∈ cube n (2 * n + 2)) (b : |real x j| ≤ 3 / 4) : l j ⬝ᵥ x ∈ isolatingNhd :=
  ⟨by have := ((h.dot_real le m.2).trans_lt S.δ_le).trans_le (S.le_slack.trans (slack_le' n)); grind,
    by simpa using add_mem (mem_Zhat_of_multiples (h.dot_finite le m.1)) (mem_lattice_one.1 m.1 j)⟩

theorem notMem_dirty {m} (top : Top k l x) (le : k ≤ m) : x ∉ dirty n m := fun ⟨c, b, j, lj, bad⟩ => by
  replace c : x ∈ cube n (2 * n + 2) := ⟨c.1, fun j => by linarith [c.2 j]⟩
  have z := top.eq_zero le (fun j lj => h.dotProduct_mem_isolatingNhd (le.trans lj) c (b j lj)) j lj
  have r := ((h.dot_real (le.trans lj) c.2).trans_lt S.δ_le).trans_le (S.le_slack.trans (slack_le' n))
  have f := multiples_le_of_dvd S.two (h.dot_finite (le.trans lj) c.1)
  simp only [z, Prod.fst_zero, Prod.snd_zero, zero_sub, abs_neg, neg_mem_iff] at r f
  exact bad.elim (fun _ => by linarith) (· f)

theorem dot_std {m : ℕ} (top : Top k l x) (s : Std S.ε S.N i x) (le : k ≤ m) (lt : i < m) : ∀ j : Fin n, m ≤ j → l j ⬝ᵥ x = 0 :=
  have e := S.le_slack.trans (slack_le' n)
  top.eq_zero le fun j lj => h.dotProduct_mem_isolatingNhd (le.trans lj) ⟨s.int, fun j => ((s.cube (by linarith)).2 j).trans (by simp)⟩ (by have := s.high j (by omega); grind)

theorem sum_real {c : Fin n → 𝔸} (z : ∀ i : Fin n, i < k → c i = 0) (b : ∀ i, |(c i).1| ≤ R) (j) : |real (∑ i, c i • l i) j - (c j).1| ≤ n * S.δ * R := by
  have := S.pos
  have := (abs_nonneg _).trans (b j)
  grw [show real (∑ i, c i • l i) j - (c j).1 = ∑ i, (c i).1 * (real (l i) j - if j = i then 1 else 0) by simp [mul_sub],
    Finset.abs_sum_le_sum_abs, Finset.sum_le_card_nsmul _ _ (S.δ * R) fun i _ => (lt_or_ge i.1 k).elim (fun lt => by simp [z i lt]; positivity)
      fun le => by grw [abs_mul, (h i le j).1, b, mul_comm]]
  simp [mul_assoc]

theorem indep {a : 𝔸} (le : k ≤ j) (m : x - a • l j ∈ tailSpan l (j + 1)) (z : real x = 0) : a.1 = 0 := by
  obtain ⟨c, s, e⟩ := exists_sum_smul_of_mem_tailSpan m
  have : Nonempty (Fin n) := ⟨j⟩
  obtain ⟨i, max⟩ := Finite.exists_max fun i => |(c i + if i = j then a else 0).1|
  have b := h.sum_real (c := fun i => c i + if i = j then a else 0) (fun i lt => by simp [s i (by omega), show i ≠ j by omega]) max i
  rw [show ∑ i, (c i + if i = j then a else 0) • l i = x by simp [add_smul, Finset.sum_add_distrib, e], z, PiLp.zero_apply, zero_sub, abs_neg] at b
  grw [S.small] at b
  simpa [s j (by omega)] using (max j).trans (show _ ≤ 0 by linarith)

theorem reduce (c : Carries k l H) {e : ℕ} (le : k ≤ e) (m : x ∈ tailSpan l e) : ∃ c : Fin n → 𝔸, (∀ i : Fin n, i < e → c i = 0) ∧
    (∀ i, |(c i).1| ≤ 1 ∧ (c i).2 ∈ Zhat) ∧ x - ∑ i, c i • l i ∈ H := by
  induction d : n - e generalizing e x with
  | zero => obtain ⟨c, z, rfl⟩ := exists_sum_smul_of_mem_tailSpan m; exact ⟨0, by simp [fun i => z i (by omega)]⟩
  | succ d ih =>
  obtain ⟨j, rfl⟩ : ∃ j : Fin n, j = e := ⟨⟨e, by omega⟩, rfl⟩
  obtain ⟨a, y, my, rfl⟩ := exists_smul_add_of_mem_tailSpan m
  obtain ⟨u, mu, du⟩ := c j le
  obtain ⟨q, tile, -⟩ := existsUnique_mem_tile fun _ : Unit => a
  obtain ⟨c, z, b, m⟩ := ih (by omega) (add_mem my (smul_of_tower_mem _ (q ()) du)) (by omega)
  refine ⟨fun i => c i + if i = j then algebraMap ℚ 𝔸 (q ()) + a else 0, fun i lt => by simp [z i (by omega), show i ≠ j by omega], fun i => ?_, ?_⟩
  · obtain rfl | ne := eq_or_ne i j
    · simp only [z i (by omega), ↓reduceIte, zero_add]
      exact ⟨(abs_of_nonneg (tile () trivial).1.1).trans_le (tile () trivial).1.2.le, (tile () trivial).2⟩
    · simpa [ne] using b i
  convert sub_mem m (H.smul_mem (q ()) mu) using 1
  simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, algebraMap_smul, smul_sub]; abel

theorem sum_cube {c : Fin n → 𝔸} (z : ∀ i : Fin n, i < k → c i = 0) (b : ∀ i, |(c i).1| ≤ 1 ∧ (c i).2 ∈ Zhat) :
    ∑ i, c i • l i ∈ cube n 2 ∧ ∑ i, c i • l i ∈ tailSpan l k ∧ ∀ j, finite (∑ i, c i • l i) j - (c j).2 ∈ multiples S.N := by
  have f (j) : finite (∑ i, c i • l i) j - (c j).2 ∈ multiples S.N := by
    rw [show finite (∑ i, c i • l i) j - (c j).2 = ∑ i, (c i).2 * (finite (l i) j - if j = i then 1 else 0) by simp [mul_sub, Prod.snd_sum]]
    exact sum_mem fun i _ => (lt_or_ge i.1 k).elim (by simp [z i ·]) fun le => one_mul (S.N : ℚ) ▸ mul_mem_multiples (mem_multiples_one.2 (b i).2) (h i le j).2
  refine ⟨⟨mem_lattice_one.2 fun j => sub_add_cancel (finite (∑ i, c i • l i) j) _ ▸ add_mem (mem_Zhat_of_multiples (f j)) (b j).2, fun j => ?_⟩,
    sum_mem fun i _ => (lt_or_ge i.1 k).elim (by simp [z i ·]) fun le => smul_mem _ _ (mem_tailSpan le), f⟩
  have := (h.sum_real z (b · |>.1) j).trans ((mul_one _).trans_le S.small); have := (b j).1; grind

theorem coPrim (c : Carries k l H) (no : Disjoint (H : Set _) (O' \ {0})) : CoPrim k l := fun a supp int => by
  classical
  have ex (j : Fin n) (le : k ≤ j) : ∃ t, (t ∈ H ∧ t ∈ cube n 2) ∧ t - l j ∈ tailSpan l (j + 1) ∧ ∀ i ≤ j, (finite t i - if i = j then 1 else 0) ∈ multiples S.N := by
    obtain ⟨x, mx, d⟩ := c j le
    obtain ⟨c, z, b, m⟩ := h.reduce c (by omega) d
    obtain ⟨q, -, f⟩ := h.sum_cube (c := fun i => c i + if i = j then 1 else 0) (fun i lt => by simp [z i (by omega), show i ≠ j by omega]) fun i => by
      obtain rfl | ne := eq_or_ne i j; exacts [by simp [z i (by omega)], by simpa [ne] using b i]
    rw [show ∑ i, (c i + if i = j then 1 else 0) • l i = ∑ i, c i • l i + l j by simp [add_smul, Finset.sum_add_distrib]] at q f
    exact ⟨_, ⟨by convert sub_mem mx m using 1; abel, q⟩, by simpa using ((h.mono (by omega)).sum_cube z b).2.1,
      fun i le => by simpa [z i (by omega), apply_ite Prod.snd] using f i⟩
  choose! t mt dt tri using ex
  have span (j : Fin n) : k ≤ j → l j ∈ tailSpan t j := by
    induction j using WellFoundedGT.induction with | _ j ih
    refine fun le => sub_sub_cancel (t j) (l j) ▸ sub_mem (mem_tailSpan le_rfl) (span_le.2 ?_ (dt j le))
    exact image_subset_iff.2 fun i lt => tailSpan_antitone t (Nat.le_of_succ_le lt) (ih i lt (by grind))
  by_contra! bad
  obtain ⟨j, mj, min⟩ := (Finset.univ.filter fun i => ∀ m : ℤ, m ≠ a i).exists_min_image id (bad.imp (by simp))
  simp only [Finset.mem_filter_univ, id] at mj min
  have le : k ≤ j := not_not.1 fun l => mj 0 (by simp [supp j l])
  rw [← Finset.sum_add_sum_compl (.Ici j), add_mem_cancel_right (sum_mem fun i m => ?_), ← Finset.add_sum_Ioi_eq_sum_Ici] at int
  swap
  · by_cases le : k ≤ i
    · obtain ⟨m, e⟩ := not_forall_not.1 fun e => Finset.mem_compl.1 m (Finset.mem_Ici.2 (min i e))
      rw [← e, Int.cast_smul_eq_zsmul]; exact zsmul_mem (h.int le) _
    · simp [supp i le]
  have rest : ∑ i ∈ .Ioi j, a i • l i ∈ tailSpan l (j + 1) := sum_mem fun i m => smul_of_tower_mem _ _ (mem_tailSpan (Finset.mem_Ioi.1 m))
  obtain ⟨c, z, b, m⟩ := h.reduce c (by omega) (sub_mem (smul_of_tower_mem _ (a j) (dt j le)) rest)
  obtain ⟨q, late, -⟩ := (h.mono (by omega)).sum_cube z b
  obtain ⟨y, my, iy, dy⟩ : ∃ y ∈ H, y ∈ integralVectors₃ n ∧ y - a j • l j ∈ tailSpan l (j + 1) :=
    ⟨_, by convert sub_mem (H.smul_mem (a j) (mt j le).1) m using 1; rw [smul_sub]; abel, add_mem int q.1, by convert add_mem rest late using 1; abel⟩
  obtain ⟨c, z, e⟩ := exists_sum_smul_of_mem_tailSpan (l := t) (k := j) (x := y) <| (show tailSpan l j ≤ _ from span_le.2 (image_subset_iff.2 fun i lt => tailSpan_antitone t lt (span i (le.trans lt)))) <|
    sub_add_cancel y _ ▸ add_mem (tailSpan_antitone l (Nat.le_succ _) dy) (smul_of_tower_mem _ (a j) (mem_tailSpan le_rfl))
  obtain ⟨m, rfl⟩ := S.late.eq_sum S.ne no (I := .Ici j) (t := t) (fun i m => mt i (by grind)) (-·.1) (fun i m j le => tri i (by grind) j (by omega)) my iy
    (a := fun i => (c i).1) (by simp only [← e, map_sum, real_smul]; exact (Finset.sum_subset (by simp) fun i _ no => by simp [z i (by grind)]).symm)
  have := h.indep (x := 0) (a := algebraMap ℚ 𝔸 (a j - m j)) le (by
    convert sub_mem (sub_mem dy (zsmul_mem (dt j le) (m j))) (sum_mem (t := .Ioi j) fun i mi => zsmul_mem (sub_add_cancel (t i) (l i) ▸
      add_mem (tailSpan_antitone l (show j.1 + 1 ≤ i + 1 by grind) (dt i (by grind))) (mem_tailSpan (Finset.mem_Ioi.1 mi))) (m i)) using 1
    rw [← Finset.add_sum_Ioi_eq_sum_Ici, algebraMap_smul]; module) (map_zero _)
  exact mj (m j) (sub_eq_zero.1 (Rat.cast_eq_zero (α := ℝ) |>.1 this)).symm

theorem exists_vector (c : Carries k l H') (orth : ∀ x ∈ H, ∀ y ∈ H', psi (y ⬝ᵥ x) = 1) (full : ∀ y, (∀ x ∈ H, y ⬝ᵥ x = 0) → real y = 0) (le : k ≤ j) :
    ∃ x ∈ H, ∀ i ≥ j, l i ⬝ᵥ x = if i = j then 1 else 0 := by
  choose! y my dy using c
  obtain ⟨π, inv⟩ := (Algebra.linearMap ℚ 𝔸).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ 𝔸).injective)
  let f (i) : H →ₗ[ℚ] ℚ := π ∘ₗ dotProductBilin ℚ ℚ (y i) ∘ₗ H.subtype
  have e {i : Fin n} (le : k ≤ i) (x : H) : y i ⬝ᵥ x.1 = algebraMap ℚ 𝔸 (f i x) := by
    obtain ⟨q, e⟩ := exists_rat_dot (orth x x.2) (my i le)
    exact e.symm.trans (congrArg _ ((LinearMap.congr_fun inv q).symm.trans (congrArg π e)))
  by_cases ker : ⨅ i : Ioi j, (f i).ker ≤ (f j).ker
  · obtain ⟨q, eq⟩ := (mem_span_range_iff_exists_fun _).1 (mem_span_of_iInf_ker_le_ker ker)
    have ge (i : Ioi j) : k ≤ i.1 := le.trans (le_of_lt i.2)
    refine absurd (h.indep (a := 1) le ?_ (full (y j - ∑ i, q i • y i) fun x m => ?_)) one_ne_zero
    · rw [one_smul, sub_right_comm]
      exact sub_mem (dy j le) (sum_mem fun i _ => smul_of_tower_mem _ _ (sub_add_cancel (y i) (l i) ▸
        add_mem (tailSpan_antitone l (Nat.le_succ_of_le i.2) (dy i (ge i))) (mem_tailSpan i.2)))
    · simp only [sub_dotProduct, sum_dotProduct, smul_dotProduct, e le ⟨x, m⟩, fun i => e (ge i) ⟨x, m⟩, ← eq]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, Algebra.smul_def, map_mul, Algebra.algebraMap_self_apply, sub_self]
  obtain ⟨x, a, b⟩ := SetLike.not_le_iff_exists.1 ker
  refine ⟨_, ((f j x)⁻¹ • x).2, fun i => ?_⟩
  induction i using WellFoundedGT.induction with | _ i ih
  intro ge
  have z := dotProduct_eq_zero_of_mem_tailSpan (x := ((f j x)⁻¹ • x).1) (dy i (by omega)) fun m lt => (ih m lt (by omega)).trans (ite_eq_right (by omega))
  rw [sub_dotProduct, sub_eq_zero, e (by omega), map_smul] at z
  obtain rfl | lt := ge.eq_or_lt
  · rw [← z, smul_eq_mul, inv_mul_cancel₀ b]; simp
  · rw [← z, show f i x = 0 from (mem_iInf _).1 a ⟨i, lt⟩]; simp [lt.ne']

end Close
end Setup
end FormsAsCovers.Boundary.Bars
