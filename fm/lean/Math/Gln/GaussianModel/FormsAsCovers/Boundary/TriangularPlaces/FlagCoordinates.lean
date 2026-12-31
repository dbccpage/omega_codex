import Gln.GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.Defs

noncomputable section
namespace FormsAsCovers.Boundary.Bars
open Grand Grand.𝔸 Grand.Chain Grand.Chain.Blocks MeasureTheory Set Filter Topology
variable {n k N M : ℕ} {ε δ R : ℝ} {x y : Fin n → 𝔸} {i j : Fin n} {t : Fin n → Fin n → 𝔸}

variable (n) in
def integralVectors₃ : AddSubgroup (Fin n → 𝔸) := (lattice (Fin n) 1).comap finite.toAddMonoidHom

theorem mem_integers_iff₂ : x ∈ integralVectors₃ n ↔ finite x ∈ lattice (Fin n) 1 := .rfl

theorem isClopen_integralPoints : IsClopen (integralVectors₃ n : Set (Fin n → 𝔸)) :=
  ⟨isCompact_lattice.isClosed.preimage continuous_finite, (isOpen_lattice one_ne_zero).preimage continuous_finite⟩

theorem slack_pos (n) : 0 < slack n := by unfold slack; positivity

theorem slack_mul (n : ℕ) : slack n * (4 * (n + 1)) ^ n * (n + 1) = 100⁻¹ := by unfold slack; field_simp

theorem slack_le (n : ℕ) : slack n * (n + 1) ≤ 100⁻¹ := by
  have := slack_pos n
  grw [← slack_mul n, ← one_le_pow₀ (by linarith [n.cast_nonneg (α := ℝ)] : (1 : ℝ) ≤ 4 * (n + 1)), mul_one]

theorem slack_le' (n : ℕ) : slack n ≤ 100⁻¹ := by nlinarith [slack_le n, slack_pos n, n.cast_nonneg (α := ℝ)]

theorem Std.mono (h : Std ε N i x) (l : ε ≤ δ) (d : M ∣ N) : Std δ M i x :=
  ⟨h.int, h.low, fun j m => (h.high j m).trans_le l, fun j m => multiples_le_of_dvd d (h.residue j m)⟩

def Prim (k : ℕ) (t : Fin n → Fin n → 𝔸) : Prop :=
  ∀ a : Fin n → ℚ, (∀ i : Fin n, k ≤ i → a i = 0) → ∑ i, a i • t i ∈ integralVectors₃ n → ∀ i, ∃ m : ℤ, m = a i

variable (n k) in
structure Flag where
  t : Fin n → Fin n → 𝔸
  int {i : Fin n} : i < k → t i ∈ integralVectors₃ n
  abs_le {i : Fin n} : i < k → ∀ j, |real (t i) j| ≤ 2
  high {i j : Fin n} : i < k → i ≤ j → |real (t i) j - if j = i then 1 else 0| ≤ 2 * slack n
  residue {i j : Fin n} : i < k → i ≤ j → (finite (t i) j - if j = i then 1 else 0) ∈ multiples 2

theorem abs_real_le (x : Fin n → 𝔸) (j) : |real x j| ≤ ‖real x‖ := PiLp.norm_apply_le (real x) j

def Flag.near (t' : Fin n → Fin n → 𝔸) (h : ∀ i : Fin n, i < k → Std (slack n) 2 i (t i)) (m : ∀ i : Fin n, i < k → t' i - t i ∈ box (slack n) 2) :
    Flag n k :=
  have d {i : Fin n} (l : i < k) (j) : |real (t' i) j - real (t i) j| ≤ slack n := (abs_real_le (t' i - t i) j).trans (m i l).1
  { t := t'
    int {i} l := by simpa [mem_integers_iff₂] using add_mem (lattice_le_one (N := 2) (m i l).2) (h i l).int
    abs_le {i} l j := by have := d l j; have := (h i l).low j; have := (h i l).high j; have := slack_le' n; grind
    high {i j} l le := by have := d l j; have := (h i l).high j le; grind
    residue {i j} l le := by simpa using add_mem (mem_lattice.1 (m i l).2 j) ((h i l).residue j le) }

def Flag.of (h : ∀ i : Fin n, i < k → Std (slack n) 2 i (t i)) : Flag n k := .near t h fun _ _ => by simp [box, (slack_pos n).le]

@[simp] theorem Flag.of_t (h : ∀ i : Fin n, i < k → Std (slack n) 2 i (t i)) : (Flag.of h).t = t := rfl

namespace Flag
variable (F : Flag n k)

def mat : Matrix (Fin n) (Fin n) ℝ := .of fun i j => if i < k then real (F.t i) j else if j = i then 1 else 0

theorem mat_le (i j) : |F.mat i j| ≤ 2 := by rw [mat, Matrix.of_apply]; split_ifs with l; exacts [F.abs_le l j, by simp, by simp]

theorem mat_high (l : i ≤ j ∨ k ≤ i) : |F.mat i j - if j = i then 1 else 0| ≤ 2 * slack n := by
  by_cases h : i < k
  · simpa [mat, h] using F.high h (l.resolve_right h.not_ge)
  · simp [mat, h, (slack_pos n).le]

theorem sum_sub (a : Fin n → ℝ) (j) : ∑ i, a i * F.mat i j - a j = ∑ i, a i * (F.mat i j - if j = i then 1 else 0) := by simp [mul_sub]

theorem coef_le {a : Fin n → ℝ} (h : ∀ j, |∑ i, a i * F.mat i j| ≤ R) (i) : |a i| ≤ 3 * (4 * (n + 1)) ^ n * R := by
  have n0 := n.cast_nonneg (α := ℝ)
  have s := slack_mul n
  have := slack_pos n
  generalize e : (4 * (n + 1) : ℝ) = B at s
  have B1 : 1 ≤ B := by linarith
  have : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨j, max⟩ := Finite.exists_max fun i : Fin n => |a i| * B ^ i.1
  have all (i) : |a i| ≤ |a j| * B ^ n := (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ B1)).trans ((max i).trans (by gcongr; exacts [j.2.le]))
  have term (i) : |a i * (F.mat i j - if j = i then 1 else 0)| ≤ |a j| / (2 * (n + 1)) := by
    rw [abs_mul, le_div_iff₀ (by positivity)]
    obtain l | l := le_or_gt i j
    · grw [F.mat_high (.inl l), all i]; nlinarith [abs_nonneg (a j)]
    have : |a i| * B * B ^ j.1 ≤ |a j| * B ^ j.1 := le_trans (by rw [mul_assoc, ← pow_succ']; gcongr; exact l) (max i)
    grw [ite_eq_right l.ne, sub_zero, F.mat_le, ← le_of_mul_le_mul_right this (by positivity), ← e]; linarith
  have sum := (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_card_nsmul .univ _ _ fun i _ => term i)
  rw [← F.sum_sub, Finset.card_fin, nsmul_eq_mul] at sum
  have : n * (|a j| / (2 * (n + 1))) ≤ |a j| / 2 := by field_simp; linarith [abs_nonneg (a j)]
  have : |a j| ≤ 3 * R := by have := h j; grind
  grw [all i, this]; linarith

def equiv : (Fin n → ℝ) ≃ₗ[ℝ] Fin n → ℝ := .ofInjectiveEndo F.mat.vecMulLinear <| (injective_iff_map_eq_zero _).2 fun a e => funext fun i => by
  simpa using F.coef_le (a := a) (R := 0) (fun j => abs_nonpos_iff.2 (congrFun e j)) i

def co : (Fin n → 𝔸) →ₗ[ℚ] Fin n → ℝ := (F.equiv.symm.toLinearMap ∘ₗ (WithLp.linearEquiv 2 ℝ _).toLinearMap).restrictScalars ℚ ∘ₗ real

theorem real_eq (x j) : real x j = ∑ i, F.co x i * F.mat i j := (congrFun (F.equiv.apply_symm_apply (real x).ofLp) j).symm

theorem co_eq {a : Fin n → ℝ} (h : ∀ j, real x j = ∑ i, a i * F.mat i j) : F.co x = a := F.equiv.symm_apply_eq.2 (funext h)

@[fun_prop] theorem continuous_co : Continuous F.co :=
  (F.equiv.symm.toLinearMap ∘ₗ (WithLp.linearEquiv 2 ℝ _).toLinearMap).continuous_of_finiteDimensional.comp continuous_real

theorem co_t (l : i < k) : F.co (F.t i) = Pi.single i 1 := F.co_eq fun j => by
  rw [Finset.sum_eq_single i (by simp +contextual) (by simp)]; simp [mat, l]

theorem co_le (x i) : |F.co x i| ≤ 3 * (4 * (n + 1)) ^ n * ‖real x‖ := F.coef_le (fun j => F.real_eq x j ▸ abs_real_le x j) i

theorem real_le (h : ∀ i, |F.co x i| ≤ 1) (j) : |real x j| ≤ 2 * n := by
  grw [F.real_eq, Finset.abs_sum_le_sum_abs, Finset.sum_le_card_nsmul _ _ 2 fun i _ => by grw [abs_mul, h, F.mat_le, one_mul]]
  simp [mul_comm]

theorem real_sub_le (h : ∀ i, |F.co x i| ≤ 1) (l : k ≤ j) : |real x j - F.co x j| ≤ 50⁻¹ := by
  grw [F.real_eq, F.sum_sub, Finset.abs_sum_le_sum_abs,
    Finset.sum_le_card_nsmul _ _ (2 * slack n) fun i _ => by grw [abs_mul, h, F.mat_high (by omega), one_mul]]
  rw [Finset.card_fin, nsmul_eq_mul]; linarith [slack_le n, slack_pos n]

def comb (a : {i : Fin n // i < k} → ℤ) : Fin n → 𝔸 := ∑ i, a i • F.t i

theorem comb_mem {G : AddSubgroup (Fin n → 𝔸)} (h : ∀ i : Fin n, i < k → F.t i ∈ G) (a) : F.comb a ∈ G := sum_mem fun i _ => zsmul_mem (h i i.2) _

theorem comb_int (a) : F.comb a ∈ integralVectors₃ n := F.comb_mem (fun _ => F.int) a

theorem co_comb (a) (l : j < k) : F.co (F.comb a) j = a ⟨j, l⟩ := by
  simp only [comb, map_sum, map_zsmul, fun i : {i : Fin n // i < k} => F.co_t i.2, Finset.sum_apply]
  rw [Finset.sum_eq_single ⟨j, l⟩ (by simp +contextual [Subtype.ext_iff]) (by simp)]; simp

theorem co_comb' (a) (l : k ≤ j) : F.co (F.comb a) j = 0 := by
  simp only [comb, map_sum, map_zsmul, fun i : {i : Fin n // i < k} => F.co_t i.2, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => by simp [show j ≠ i by omega]

def cell : Set (Fin n → 𝔸) := {x | x ∈ integralVectors₃ n ∧ ∀ i, F.co x i ∈ Ico (-2⁻¹) 2⁻¹}

theorem measurableSet_cell : MeasurableSet F.cell := isClopen_integralPoints.1.measurableSet.inter <| by
  change MeasurableSet {x | ∀ i, F.co x i ∈ Ico (-2⁻¹) 2⁻¹}
  rw [ofPred_forall]; exact .iInter fun i => ((continuous_apply i).comp F.continuous_co).measurable measurableSet_Ico

theorem exists_reduce (x) : ∃ a, ∀ i : Fin n, i < k → F.co x i + F.co (F.comb a) i ∈ Ico (-2⁻¹) 2⁻¹ :=
  ⟨fun i => -⌊F.co x i + 2⁻¹⌋, fun i l => by
    rw [F.co_comb _ l]; push_cast; constructor <;> linarith [Int.floor_le (F.co x i + 2⁻¹), Int.lt_floor_add_one (F.co x i + 2⁻¹)]⟩

theorem clean (m : x ∈ integralVectors₃ n) (no : x ∉ triangularExceptionalSet n k) (h : ∀ i, |F.co x i| ≤ 0.7) (l : k ≤ j) : |F.co x j| ≤ 0.3 ∧ finite x j ∈ multiples 2 := by
  have b (i) : |F.co x i| ≤ 1 := (h i).trans (by norm_num)
  by_contra bad
  refine no ⟨m, fun j => ?_, j, l, by have := F.real_sub_le b l; grind⟩
  have := F.real_le b j; have := F.real_sub_le (j := j) b; have := h j; grind

theorem co_eq_zero {G : AddSubgroup (Fin n → 𝔸)} (t : ∀ i : Fin n, i < k → F.t i ∈ G) (no : Disjoint (G : Set _) (triangularExceptionalSet n k)) (m : x ∈ G ⊓ integralVectors₃ n)
    (h : ∀ i : Fin n, k ≤ i → |F.co x i| ≤ 0.7) (l : k ≤ j) : F.co x j = 0 := by
  have key (e : ℕ) : ∀ i : Fin n, k ≤ i → 2 ^ e * |F.co x i| ≤ 0.7 := by
    induction e with
    | zero => simpa using h
    | succ e ih =>
    obtain ⟨a, r⟩ := F.exists_reduce (2 ^ e • x)
    have m : 2 ^ e • x + F.comb a ∈ G ⊓ integralVectors₃ n := add_mem (nsmul_mem m _) ⟨F.comb_mem t a, F.comb_int a⟩
    have q {i : Fin n} (l : k ≤ i) : |F.co (2 ^ e • x + F.comb a) i| = 2 ^ e * |F.co x i| := by
      rw [map_add, map_nsmul, Pi.add_apply, F.co_comb' a l]; simp
    intro i l
    have := (F.clean m.2 (no.notMem_of_mem_left m.1) (fun i => (le_or_gt k i).elim (fun l => q l ▸ ih i l) fun l => by
      have := r i l; rw [map_add, Pi.add_apply]; grind) l).1
    rw [q l] at this; rw [pow_succ]; linarith
  by_contra z
  obtain ⟨e, lt⟩ := pow_unbounded_of_one_lt (0.7 / |F.co x j|) (one_lt_two (α := ℝ))
  exact (key e j l).not_gt ((div_lt_iff₀ (abs_pos.2 z)).1 lt)

theorem comb_add (a b) : F.comb (a + b) = F.comb a + F.comb b := by simp only [comb, Pi.add_apply, add_zsmul, Finset.sum_add_distrib]

theorem exists_even (m : x ∈ integralVectors₃ n) (h : ∀ j : Fin n, k ≤ j → finite x j ∈ multiples 2) : ∃ a, finite (x + F.comb a) ∈ lattice (Fin n) 2 := by
  suffices ∀ e ≤ k, ∀ x ∈ integralVectors₃ n, (∀ j : Fin n, e ≤ j → finite x j ∈ multiples 2) → ∃ a, finite (x + F.comb a) ∈ lattice (Fin n) 2 from this k le_rfl x m h
  intro e
  induction e with
  | zero => exact fun _ x _ h => ⟨0, by simpa [comb] using mem_lattice.2 fun j => h j j.1.zero_le⟩
  | succ e ih =>
  intro l x m h
  by_cases! lt : n ≤ e
  · exact ih (by omega) x m fun j _ => by omega
  obtain ⟨z, r⟩ := exists_int_sub_mem (mem_lattice.1 m ⟨e, lt⟩) two_ne_zero
  have c : F.comb (Pi.single ⟨⟨e, lt⟩, l⟩ (-z)) = -z • F.t ⟨e, lt⟩ := by
    rw [comb, Finset.sum_eq_single ⟨⟨e, lt⟩, l⟩ (by simp +contextual) (by simp), Pi.single_eq_same]
  obtain ⟨a, s⟩ := ih (by omega) (x + F.comb (Pi.single ⟨⟨e, lt⟩, l⟩ (-z))) (add_mem m (F.comb_int _)) fun j le => by
    have q := zsmul_mem (F.residue (i := ⟨e, lt⟩) l (show _ ≤ j from le)) (-z)
    rw [c, map_add, map_zsmul, Pi.add_apply, Pi.smul_apply]
    split_ifs at q with eq
    · subst eq; convert add_mem (show _ ∈ multiples 2 by simpa using r) q using 1; simp; ring
    · simpa using add_mem (h j (by grind)) q
  exact ⟨_, by rwa [F.comb_add, ← add_assoc]⟩

end Flag

variable (n) in
theorem exists_subset_cell : ∃ U ∈ 𝓝 0, ∀ {k} (F : Flag n k), U ⊆ F.cell :=
  ⟨box (12 * (4 * (n + 1)) ^ n)⁻¹ 1, box_mem_nhds (by positivity) one_ne_zero, fun F x m => ⟨m.2, fun i => by
    have : |F.co x i| ≤ 4⁻¹ := by grw [F.co_le, m.1]; exact le_of_eq (by field)
    grind⟩⟩

variable (n) in
def cube (R : ℝ) : Set (Fin n → 𝔸) := {x | x ∈ integralVectors₃ n ∧ ∀ j, |real x j| ≤ R}

theorem isCompact_cube (R) : IsCompact (cube n R) := by
  convert isCompact_univ_pi fun _ : Fin n => (isCompact_Icc (a := -R) (b := R)).prod isCompact_Zhat
  ext x; simp only [cube, mem_integers_iff₂, mem_lattice_one, abs_le, mem_univ_pi]
  exact ⟨fun h i => ⟨h.2 i, h.1 i⟩, fun h => ⟨fun i => (h i).2, fun i => (h i).1⟩⟩

theorem Flag.cell_subset (F : Flag n k) : F.cell ⊆ cube n (2 * n) := fun _ m => ⟨m.1, F.real_le fun i => by have := m.2 i; grind⟩

end FormsAsCovers.Boundary.Bars
