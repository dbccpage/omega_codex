import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.OneUnitClasses.Separatedness
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
variable {K : Type} [NormedCommRing K]

theorem pow_dvd_sub_of_padicInt_approx {l : ℕ} [Fact l.Prime] {c : ℤ_[l]} {a a' : ℤ} {k : ℕ} (h : ‖c - a‖ ≤ (l : ℝ) ^ (-(k : ℤ)))
    (h' : ‖c - a'‖ ≤ (l : ℝ) ^ (-(k : ℤ))) : (l : ℤ) ^ k ∣ a - a' := by
  rw [← PadicInt.norm_int_le_pow_iff_dvd]
  have e : ((a - a' : ℤ) : ℤ_[l]) = (c - a') + -(c - a) := by push_cast; ring
  rw [e]
  exact (PadicInt.nonarchimedean _ _).trans (max_le h' (by rw [norm_neg]; exact h))

theorem zsmul_mem_filtration_of_pow_dvd (C : Ce K) {l k : ℕ} {ρ : ℝ} {g : C.Q} (hg : l ^ k • g ∈ C.G ρ) {b : ℤ}
    (hb : (l : ℤ) ^ k ∣ b) : b • g ∈ C.G ρ := by
  obtain ⟨t, rfl⟩ := hb
  have e : ((l : ℤ) ^ k * t) • g = t • (l ^ k • g) := by
    rw [mul_comm, mul_smul, ← natCast_zsmul]; push_cast; rfl
  rw [e]; exact zsmul_mem hg _

theorem zpow_neg_le_zpow_neg_of_le {l j k : ℕ} (h : j ≤ k) (hl : 1 ≤ l) : (l : ℝ) ^ (-(k : ℤ)) ≤ (l : ℝ) ^ (-(j : ℤ)) :=
  zpow_le_zpow_right₀ (by exact_mod_cast hl) (by omega)

theorem norm_padicInt_sub_appr_le {l : ℕ} [Fact l.Prime] (c : ℤ_[l]) (k : ℕ) : ‖c - ((c.appr k : ℕ) : ℤ)‖ ≤ (l : ℝ) ^ (-(k : ℤ)) := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow]
  have := PadicInt.appr_spec k c
  simpa using this

theorem compatibleSeq_component_add (C : Ce K) {l : ℕ} (x y : C.Z l) (n : ℕ) : C.at (x + y) n = C.at x n + C.at y n := rfl
theorem compatibleSeq_component_sub (C : Ce K) {l : ℕ} (x y : C.Z l) (n : ℕ) : C.at (x - y) n = C.at x n - C.at y n := rfl
theorem compatibleSeq_component_zero (C : Ce K) {l : ℕ} (n : ℕ) : C.at (0 : C.Z l) n = 0 := rfl
theorem compatibleSeq_component_zsmul (C : Ce K) {l : ℕ} (b : ℤ) (x : C.Z l) (n : ℕ) : C.at (b • x) n = b • C.at x n := rfl
theorem compatibleSeq_component_nsmul (C : Ce K) {l : ℕ} (b : ℕ) (x : C.Z l) (n : ℕ) : C.at (b • x) n = b • C.at x n := rfl

theorem pow_nsmul_mem_filtration_of_le (C : Ce K) {l j k : ℕ} {ρ : ℝ} {g : C.Q} (h : j ≤ k) (hg : l ^ j • g ∈ C.G ρ) : l ^ k • g ∈ C.G ρ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, mul_comm, mul_smul]; exact nsmul_mem hg _

def IsPadicMultipleModulo (C : Ce K) (l : ℕ) [Fact l.Prime] (ρ : ℝ) (c : ℤ_[l]) (x y : C.Z l) : Prop :=
  ∀ n, ∃ k : ℕ, ∃ a : ℤ, l ^ k • C.at x n ∈ C.G ρ ∧ ‖c - a‖ ≤ (l : ℝ) ^ (-(k : ℤ)) ∧ C.at y n - a • C.at x n ∈ C.G ρ

section
variable (C : Ce K) {l : ℕ} [hl : Fact l.Prime] {ρ : ℝ}

theorem isPadicMultipleModulo_sub_zsmul_mem {c : ℤ_[l]} {x y : C.Z l} (hR : IsPadicMultipleModulo C l ρ c x y) (n k : ℕ) (a : ℤ)
    (hk : l ^ k • C.at x n ∈ C.G ρ) (ha : ‖c - a‖ ≤ (l : ℝ) ^ (-(k : ℤ))) : C.at y n - a • C.at x n ∈ C.G ρ := by
  obtain ⟨k0, a0, hk0, ha0, hy⟩ := hR n
  have l1 : 1 ≤ l := hl.out.one_lt.le
  have e : C.at y n - a • C.at x n = (C.at y n - a0 • C.at x n) + (a0 - a) • C.at x n := by
    rw [sub_zsmul]; abel
  rw [e]
  refine add_mem hy ?_
  rcases le_total k k0 with h | h
  · exact zsmul_mem_filtration_of_pow_dvd C hk (pow_dvd_sub_of_padicInt_approx (ha.trans (le_refl _)) (ha0.trans (zpow_neg_le_zpow_neg_of_le h l1)) |> fun d => by
      have := dvd_neg.2 d; simpa using this)
  · exact zsmul_mem_filtration_of_pow_dvd C hk0 (pow_dvd_sub_of_padicInt_approx (ha.trans (zpow_neg_le_zpow_neg_of_le h l1)) ha0 |> fun d => by
      have := dvd_neg.2 d; simpa using this)
end

section
variable (C : Ce K) {l : ℕ} [hl : Fact l.Prime] {ρ : ℝ}

theorem exists_isPadicMultipleModulo (h1 : N1) (h2 : N2) (hll : ‖(l : K)‖ < 1) (h0 : 0 < ρ) (h1' : ρ < 1) (c : ℤ_[l]) (x : C.Z l) :
    ∃ y, IsPadicMultipleModulo C l ρ c x y := by
  have hc : ∀ n, ∃ k : ℕ, l ^ k • C.at x n ∈ C.G ρ := fun n => exists_prime_pow_nsmul_mem_filtration h1 C hl.out hll h0 _ (x.1 n).2
  let m : ℕ → ℕ := fun n => Nat.find (hc n)
  have hm : ∀ n, l ^ m n • C.at x n ∈ C.G ρ := fun n => Nat.find_spec (hc n)
  have hmono : Monotone m := by
    refine monotone_nat_of_le_succ fun n => Nat.find_min' _ ?_
    rw [← prime_nsmul_component_succ C x n, smul_comm]
    exact nsmul_mem (hm (n + 1)) _
  let a : ℕ → ℤ := fun n => ((c.appr (m n) : ℕ) : ℤ)
  have ha : ∀ n, ‖c - a n‖ ≤ (l : ℝ) ^ (-(m n : ℤ)) := fun n => norm_padicInt_sub_appr_le c (m n)
  have hs : ∀ n, a n • C.at x n ∈ C.G 1 ∧ l • (a (n + 1) • C.at x (n + 1)) - a n • C.at x n ∈ C.G ρ := by
    intro n
    refine ⟨zsmul_mem (x.1 n).2 _, ?_⟩
    have e : l • (a (n + 1) • C.at x (n + 1)) - a n • C.at x n = (a (n + 1) - a n) • C.at x n := by
      rw [smul_comm, prime_nsmul_component_succ C x n, sub_zsmul]; abel
    rw [e]
    exact zsmul_mem_filtration_of_pow_dvd C (hm n) (pow_dvd_sub_of_padicInt_approx ((ha (n + 1)).trans (zpow_neg_le_zpow_neg_of_le (hmono n.le_succ) hl.out.one_lt.le)) (ha n))
  obtain ⟨y, hy, -⟩ := h2 l K C ρ (fun n => a n • C.at x n) hl.out hll h0.le h1' hs
  exact ⟨y, fun n => ⟨m n, a n, hm n, ha n, hy n⟩⟩

theorem isPadicMultipleModulo_unique (h2 : N2) (hll : ‖(l : K)‖ < 1) (h0 : 0 ≤ ρ) (h1' : ρ < 1) {c : ℤ_[l]} {x y y' : C.Z l}
    (hy : IsPadicMultipleModulo C l ρ c x y) (hy' : IsPadicMultipleModulo C l ρ c x y') : y = y' := by
  refine compatibleSeq_eq_of_sub_mem_filtration h2 C hl.out hll h0 h1' y y' fun n => ?_
  obtain ⟨k, a, hk, ha, h⟩ := hy n
  have h' := isPadicMultipleModulo_sub_zsmul_mem C hy' n k a hk ha
  have e : C.at y n - C.at y' n = (C.at y n - a • C.at x n) - (C.at y' n - a • C.at x n) := by abel
  rw [e]; exact sub_mem h h'

theorem isPadicMultipleModulo_mono {ρ' : ℝ} (h : ρ' ≤ ρ) {c : ℤ_[l]} {x y : C.Z l} (hR : IsPadicMultipleModulo C l ρ' c x y) :
    IsPadicMultipleModulo C l ρ c x y := fun n => by
  obtain ⟨k, a, hk, ha, hy⟩ := hR n
  exact ⟨k, a, class_filtration_mono C h hk, ha, class_filtration_mono C h hy⟩

theorem isPadicMultipleModulo_intCast (h1 : N1) (hll : ‖(l : K)‖ < 1) (h0 : 0 < ρ) (b : ℤ) (x : C.Z l) :
    IsPadicMultipleModulo C l ρ (b : ℤ_[l]) x (b • x) := fun n => by
  obtain ⟨k, hk⟩ := exists_prime_pow_nsmul_mem_filtration h1 C hl.out hll h0 _ (x.1 n).2
  exact ⟨k, b, hk, by rw [sub_self, norm_zero]; positivity, by rw [compatibleSeq_component_zsmul, sub_self]; exact zero_mem _⟩

theorem isPadicMultipleModulo_add_scalar {c c' : ℤ_[l]} {x y y' : C.Z l} (hy : IsPadicMultipleModulo C l ρ c x y)
    (hy' : IsPadicMultipleModulo C l ρ c' x y') : IsPadicMultipleModulo C l ρ (c + c') x (y + y') := fun n => by
  obtain ⟨k, -, hk, -, -⟩ := hy n
  obtain ⟨a1, e1⟩ : ∃ a : ℤ, ‖c - a‖ ≤ (l : ℝ) ^ (-(k : ℤ)) := ⟨_, norm_padicInt_sub_appr_le c k⟩
  obtain ⟨a2, e2⟩ : ∃ a : ℤ, ‖c' - a‖ ≤ (l : ℝ) ^ (-(k : ℤ)) := ⟨_, norm_padicInt_sub_appr_le c' k⟩
  refine ⟨k, a1 + a2, hk, ?_, ?_⟩
  · have : c + c' - ((a1 + a2 : ℤ) : ℤ_[l]) = (c - a1) + (c' - a2) := by push_cast; ring
    rw [this]; exact (PadicInt.nonarchimedean _ _).trans (max_le e1 e2)
  · have := add_mem (isPadicMultipleModulo_sub_zsmul_mem C hy n k a1 hk e1) (isPadicMultipleModulo_sub_zsmul_mem C hy' n k a2 hk e2)
    rw [compatibleSeq_component_add, add_zsmul]; convert this using 1; abel
end

section
variable (C : Ce K) {l : ℕ} [hl : Fact l.Prime] {ρ : ℝ}

theorem isPadicMultipleModulo_add_vector {c : ℤ_[l]} {x x' y y' : C.Z l} (hy : IsPadicMultipleModulo C l ρ c x y)
    (hy' : IsPadicMultipleModulo C l ρ c x' y') : IsPadicMultipleModulo C l ρ c (x + x') (y + y') := fun n => by
  obtain ⟨k1, -, hk1, -, -⟩ := hy n
  obtain ⟨k2, -, hk2, -, -⟩ := hy' n
  obtain ⟨a, e⟩ : ∃ a : ℤ, ‖c - a‖ ≤ (l : ℝ) ^ (-((max k1 k2 : ℕ) : ℤ)) := ⟨_, norm_padicInt_sub_appr_le c _⟩
  have g1 := pow_nsmul_mem_filtration_of_le C (le_max_left k1 k2) hk1
  have g2 := pow_nsmul_mem_filtration_of_le C (le_max_right k1 k2) hk2
  refine ⟨max k1 k2, a, by rw [compatibleSeq_component_add, smul_add]; exact add_mem g1 g2, e, ?_⟩
  have := add_mem (isPadicMultipleModulo_sub_zsmul_mem C hy n _ a g1 e) (isPadicMultipleModulo_sub_zsmul_mem C hy' n _ a g2 e)
  rw [compatibleSeq_component_add, compatibleSeq_component_add, zsmul_add]; convert this using 1; abel

theorem isPadicMultipleModulo_mul {c c' : ℤ_[l]} {x y' y : C.Z l} (hy' : IsPadicMultipleModulo C l ρ c' x y')
    (hy : IsPadicMultipleModulo C l ρ c y' y) : IsPadicMultipleModulo C l ρ (c * c') x y := fun n => by
  obtain ⟨k1, -, hk1, -, -⟩ := hy' n
  obtain ⟨k2, -, hk2, -, -⟩ := hy n
  obtain ⟨a', e'⟩ : ∃ a : ℤ, ‖c' - a‖ ≤ (l : ℝ) ^ (-((max k1 k2 : ℕ) : ℤ)) := ⟨_, norm_padicInt_sub_appr_le c' _⟩
  obtain ⟨a, e⟩ : ∃ a : ℤ, ‖c - a‖ ≤ (l : ℝ) ^ (-((max k1 k2 : ℕ) : ℤ)) := ⟨_, norm_padicInt_sub_appr_le c _⟩
  have g1 := pow_nsmul_mem_filtration_of_le C (le_max_left k1 k2) hk1
  have g2 := pow_nsmul_mem_filtration_of_le C (le_max_right k1 k2) hk2
  refine ⟨max k1 k2, a * a', g1, ?_, ?_⟩
  · have : c * c' - ((a * a' : ℤ) : ℤ_[l]) = c * (c' - a') + (a' : ℤ_[l]) * (c - a) := by push_cast; ring
    rw [this]
    refine (PadicInt.nonarchimedean _ _).trans (max_le ?_ ?_)
    · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one c)).trans e')
    · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans e)
  · have h1 := isPadicMultipleModulo_sub_zsmul_mem C hy n _ a g2 e
    have h2 := zsmul_mem (isPadicMultipleModulo_sub_zsmul_mem C hy' n _ a' g1 e') a
    have := add_mem h1 h2
    rw [mul_smul]; convert this using 1; rw [zsmul_sub]; abel

theorem isPadicMultipleModulo_zero_scalar (h1 : N1) (hll : ‖(l : K)‖ < 1) (h0 : 0 < ρ) (x : C.Z l) :
    IsPadicMultipleModulo C l ρ 0 x 0 := by
  have := isPadicMultipleModulo_intCast C h1 hll h0 0 x
  simpa using this

theorem isPadicMultipleModulo_zero_vector (c : ℤ_[l]) : IsPadicMultipleModulo C l ρ c 0 0 := fun n =>
  ⟨0, _, by rw [compatibleSeq_component_zero, smul_zero]; exact zero_mem _, norm_padicInt_sub_appr_le c 0,
    by rw [compatibleSeq_component_zero, smul_zero, sub_zero]; exact zero_mem _⟩

def PadicIntSmulCompatibleSeq (h1 : N1) (h2 : N2) (hll : ‖(l : K)‖ < 1) (c : ℤ_[l]) (x : C.Z l) : C.Z l :=
  Classical.choose (exists_isPadicMultipleModulo C h1 h2 hll (ρ := 1 / 2) (by norm_num) (by norm_num) c x)

theorem padicIntSmulCompatibleSeq_R (h1 : N1) (h2 : N2) (hll : ‖(l : K)‖ < 1) (h0 : 0 < ρ) (h1' : ρ < 1) (c : ℤ_[l])
    (x : C.Z l) : IsPadicMultipleModulo C l ρ c x (PadicIntSmulCompatibleSeq C h1 h2 hll c x) := by
  obtain ⟨y, hy⟩ := exists_isPadicMultipleModulo C h1 h2 hll h0 h1' c x
  have hz := Classical.choose_spec (exists_isPadicMultipleModulo C h1 h2 hll (ρ := 1 / 2) (by norm_num) (by norm_num) c x)
  have : PadicIntSmulCompatibleSeq C h1 h2 hll c x = y :=
    isPadicMultipleModulo_unique C h2 hll (le_max_of_le_right (by norm_num)) (max_lt h1' (by norm_num))
      (isPadicMultipleModulo_mono C (le_max_right ρ (1 / 2)) hz) (isPadicMultipleModulo_mono C (le_max_left _ _) hy)
  rw [this]; exact hy

theorem padicIntSmulCompatibleSeq_eq (h1 : N1) (h2 : N2) (hll : ‖(l : K)‖ < 1) (h0 : 0 < ρ) (h1' : ρ < 1) {c : ℤ_[l]}
    {x y : C.Z l} (hR : IsPadicMultipleModulo C l ρ c x y) : PadicIntSmulCompatibleSeq C h1 h2 hll c x = y :=
  isPadicMultipleModulo_unique C h2 hll h0.le h1' (padicIntSmulCompatibleSeq_R C h1 h2 hll h0 h1' c x) hR
end

section
variable (C : Ce K) {l : ℕ} [hl : Fact l.Prime]

@[instance_reducible] def CompatibleSeqPadicIntModule (h1 : N1) (h2 : N2) (hll : ‖(l : K)‖ < 1) : Module ℤ_[l] (C.Z l) where
  smul := PadicIntSmulCompatibleSeq C h1 h2 hll
  one_smul x := padicIntSmulCompatibleSeq_eq C h1 h2 hll (ρ := 1 / 2) (by norm_num) (by norm_num)
    (by have := isPadicMultipleModulo_intCast C h1 hll (ρ := 1 / 2) (by norm_num) 1 x; simpa using this)
  mul_smul c c' x := padicIntSmulCompatibleSeq_eq C h1 h2 hll (ρ := 1 / 2) (by norm_num) (by norm_num)
    (isPadicMultipleModulo_mul C (padicIntSmulCompatibleSeq_R C h1 h2 hll (by norm_num) (by norm_num) c' x)
      (padicIntSmulCompatibleSeq_R C h1 h2 hll (by norm_num) (by norm_num) c _))
  smul_zero c := padicIntSmulCompatibleSeq_eq C h1 h2 hll (ρ := 1 / 2) (by norm_num) (by norm_num) (isPadicMultipleModulo_zero_vector C c)
  smul_add c x x' := padicIntSmulCompatibleSeq_eq C h1 h2 hll (ρ := 1 / 2) (by norm_num) (by norm_num)
    (isPadicMultipleModulo_add_vector C (padicIntSmulCompatibleSeq_R C h1 h2 hll (by norm_num) (by norm_num) c x)
      (padicIntSmulCompatibleSeq_R C h1 h2 hll (by norm_num) (by norm_num) c x'))
  add_smul c c' x := padicIntSmulCompatibleSeq_eq C h1 h2 hll (ρ := 1 / 2) (by norm_num) (by norm_num)
    (isPadicMultipleModulo_add_scalar C (padicIntSmulCompatibleSeq_R C h1 h2 hll (by norm_num) (by norm_num) c x)
      (padicIntSmulCompatibleSeq_R C h1 h2 hll (by norm_num) (by norm_num) c' x))
  zero_smul x := padicIntSmulCompatibleSeq_eq C h1 h2 hll (ρ := 1 / 2) (by norm_num) (by norm_num)
    (isPadicMultipleModulo_zero_scalar C h1 hll (by norm_num) x)

theorem compatibleSeqPadicIntModule_smul (h1 : N1) (h2 : N2) (hll : ‖(l : K)‖ < 1) (c : ℤ_[l]) (x : C.Z l) :
    (CompatibleSeqPadicIntModule C h1 h2 hll).toSMul.smul c x = PadicIntSmulCompatibleSeq C h1 h2 hll c x := rfl

theorem padicIntSmulCompatibleSeq_mem_filtration (h1 : N1) (h2 : N2) (hll : ‖(l : K)‖ < 1) (c : ℤ_[l]) (x : C.Z l) (n : ℕ) (ρ : ℝ)
    (hx : C.at x n ∈ C.G ρ) : C.at (PadicIntSmulCompatibleSeq C h1 h2 hll c x) n ∈ C.G ρ := by
  have pos : ∀ δ, 0 < δ → C.at x n ∈ C.G δ → C.at (PadicIntSmulCompatibleSeq C h1 h2 hll c x) n ∈ C.G δ := by
    intro δ hδ hxδ
    rcases lt_or_ge δ 1 with hd | hd
    · obtain ⟨k, a, -, -, hy⟩ := padicIntSmulCompatibleSeq_R C h1 h2 hll hδ hd c x n
      have := add_mem hy (zsmul_mem hxδ a); simpa using this
    · exact class_filtration_mono C hd ((PadicIntSmulCompatibleSeq C h1 h2 hll c x).1 n).2
  rcases lt_or_ge 0 ρ with hρ | hρ
  · exact pos ρ hρ hx
  · have : C.at (PadicIntSmulCompatibleSeq C h1 h2 hll c x) n = 0 :=
      eq_zero_of_forall_mem_filtration h1 C _ fun δ hδ => pos δ hδ (class_filtration_mono C (hρ.trans hδ.le) hx)
    rw [this]; exact zero_mem _
end
