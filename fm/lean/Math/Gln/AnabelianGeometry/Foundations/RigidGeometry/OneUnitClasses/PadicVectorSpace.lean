import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.OneUnitClasses.PadicIntegerModule
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
variable {K : Type} [NormedCommRing K]

theorem compatibleSeq_ext (C : Ce K) {l : ℕ} {x y : C.Z l} (h : ∀ n, C.at x n = C.at y n) : x = y :=
  Subtype.ext (funext fun n => Subtype.ext (h n))

def CompatibleSeqShift (C : Ce K) (l : ℕ) : C.Z l →+ C.Z l where
  toFun x := ⟨fun n => x.1 (n + 1), by
    refine AddMonoidHom.mem_ker.2 (funext fun n => ?_)
    have := congrFun (AddMonoidHom.mem_ker.1 x.2) (n + 1)
    simpa using this⟩
  map_zero' := rfl
  map_add' _ _ := rfl

section
variable (C : Ce K) {l : ℕ}

theorem component_compatibleSeqShift (x : C.Z l) (n : ℕ) : C.at (CompatibleSeqShift C l x) n = C.at x (n + 1) := rfl

theorem nsmul_compatibleSeqShift (x : C.Z l) : l • CompatibleSeqShift C l x = x :=
  compatibleSeq_ext C fun n => by rw [compatibleSeq_component_nsmul, component_compatibleSeqShift, prime_nsmul_component_succ]

theorem compatibleSeqShift_nsmul (x : C.Z l) : CompatibleSeqShift C l (l • x) = x :=
  compatibleSeq_ext C fun n => by rw [component_compatibleSeqShift, compatibleSeq_component_nsmul, prime_nsmul_component_succ]

theorem compatibleSeqShift_iterate_add (k : ℕ) (x y : C.Z l) :
    (CompatibleSeqShift C l)^[k] (x + y) = (CompatibleSeqShift C l)^[k] x + (CompatibleSeqShift C l)^[k] y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_add, ← Function.iterate_succ_apply' (CompatibleSeqShift C l),
      ← Function.iterate_succ_apply' (CompatibleSeqShift C l)]

theorem compatibleSeqShift_iterate_zero (k : ℕ) : (CompatibleSeqShift C l)^[k] 0 = 0 :=
  Function.iterate_fixed (map_zero _) k

theorem compatibleSeqShift_iterate_succ_nsmul (k : ℕ) (x : C.Z l) : (CompatibleSeqShift C l)^[k + 1] (l • x) = (CompatibleSeqShift C l)^[k] x := by
  rw [Function.iterate_succ_apply, compatibleSeqShift_nsmul]

variable [hl : Fact l.Prime]

theorem compatibleSeqShift_iterate_padicIntSmul (h1 : N1) (h2 : N2) (hll : ‖(l : K)‖ < 1) (d : ℤ_[l]) (x : C.Z l) (k : ℕ) :
    (CompatibleSeqShift C l)^[k] (PadicIntSmulCompatibleSeq C h1 h2 hll d x) = PadicIntSmulCompatibleSeq C h1 h2 hll d ((CompatibleSeqShift C l)^[k] x) := by
  letI := CompatibleSeqPadicIntModule C h1 h2 hll
  have one : ∀ w : C.Z l, CompatibleSeqShift C l (d • w) = d • CompatibleSeqShift C l w := by
    intro w
    conv_lhs => rw [← nsmul_compatibleSeqShift C w]
    rw [smul_comm, compatibleSeqShift_nsmul]
  change (CompatibleSeqShift C l)^[k] (d • x) = d • (CompatibleSeqShift C l)^[k] x
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, one, ← Function.iterate_succ_apply' (CompatibleSeqShift C l)]
end

section
variable {l : ℕ} [hl : Fact l.Prime]

theorem exists_norm_prime_pow_mul_le_one₃ (c : ℚ_[l]) : ∃ N : ℕ, ‖(l : ℚ_[l]) ^ N * c‖ ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact ⟨0, by simp⟩
  · have hl1 : ‖(l : ℚ_[l])‖ < 1 := by
      rw [Padic.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hl.out.one_lt)
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (norm_pos_iff.2 hc)) hl1
    refine ⟨N, ?_⟩
    rw [norm_mul, norm_pow]
    calc ‖(l : ℚ_[l])‖ ^ N * ‖c‖ ≤ ‖c‖⁻¹ * ‖c‖ := mul_le_mul_of_nonneg_right hN.le (norm_nonneg _)
      _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.2 hc)

def PadicDenominatorExponent (c : ℚ_[l]) : ℕ := Nat.find (exists_norm_prime_pow_mul_le_one₃ c)

theorem padicDenominatorExponent_spec (c : ℚ_[l]) : ‖(l : ℚ_[l]) ^ PadicDenominatorExponent c * c‖ ≤ 1 := Nat.find_spec (exists_norm_prime_pow_mul_le_one₃ c)

theorem padicDenominatorExponent_le (c : ℚ_[l]) {M : ℕ} (h : ‖(l : ℚ_[l]) ^ M * c‖ ≤ 1) : PadicDenominatorExponent c ≤ M :=
  Nat.find_min' _ h

theorem norm_prime_pow_mul_le_one_of_le (c : ℚ_[l]) {M N : ℕ} (hN : ‖(l : ℚ_[l]) ^ N * c‖ ≤ 1) (h : N ≤ M) :
    ‖(l : ℚ_[l]) ^ M * c‖ ≤ 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, mul_comm ((l : ℚ_[l]) ^ N), mul_assoc, norm_mul]
  refine mul_le_one₀ ?_ (norm_nonneg _) hN
  rw [norm_pow, Padic.norm_p]
  exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hl.out.one_lt.le))

def ScaledPadicInt (c : ℚ_[l]) (M : ℕ) (h : ‖(l : ℚ_[l]) ^ M * c‖ ≤ 1) : ℤ_[l] := ⟨_, h⟩

theorem scaledPadicInt_succ (c : ℚ_[l]) (M : ℕ) (h : ‖(l : ℚ_[l]) ^ M * c‖ ≤ 1) (h' : ‖(l : ℚ_[l]) ^ (M + 1) * c‖ ≤ 1) :
    ScaledPadicInt c (M + 1) h' = (l : ℤ_[l]) * ScaledPadicInt c M h := by
  apply Subtype.ext
  show (l : ℚ_[l]) ^ (M + 1) * c = ((l : ℤ_[l]) : ℚ_[l]) * ((l : ℚ_[l]) ^ M * c)
  rw [PadicInt.coe_natCast]; ring

variable (C : Ce K) (h1 : N1) (h2 : N2) (hll : ‖(l : K)‖ < 1)

def PadicSmulCompatibleSeq (c : ℚ_[l]) (x : C.Z l) : C.Z l :=
  (CompatibleSeqShift C l)^[PadicDenominatorExponent c] (PadicIntSmulCompatibleSeq C h1 h2 hll (ScaledPadicInt c _ (padicDenominatorExponent_spec c)) x)

theorem padicSmulCompatibleSeq_eq_shift_iterate (c : ℚ_[l]) (x : C.Z l) (M : ℕ) (h : ‖(l : ℚ_[l]) ^ M * c‖ ≤ 1) :
    PadicSmulCompatibleSeq C h1 h2 hll c x = (CompatibleSeqShift C l)^[M] (PadicIntSmulCompatibleSeq C h1 h2 hll (ScaledPadicInt c M h) x) := by
  letI := CompatibleSeqPadicIntModule C h1 h2 hll
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (padicDenominatorExponent_le c h)
  unfold PadicSmulCompatibleSeq
  induction d with
  | zero => rfl
  | succ d ih =>
    have hd := norm_prime_pow_mul_le_one_of_le c (padicDenominatorExponent_spec c) (Nat.le_add_right (PadicDenominatorExponent c) d)
    rw [ih hd]
    change _ = (CompatibleSeqShift C l)^[PadicDenominatorExponent c + d + 1] (ScaledPadicInt c (PadicDenominatorExponent c + d + 1) h • x)
    rw [scaledPadicInt_succ c _ hd h, mul_smul, Nat.cast_smul_eq_nsmul, compatibleSeqShift_iterate_succ_nsmul]
    rfl
end

section
variable {l : ℕ} [hl : Fact l.Prime] (C : Ce K) (h1 : N1) (h2 : N2) (hll : ‖(l : K)‖ < 1)

theorem padicIntSmulCompatibleSeq_mul (d e : ℤ_[l]) (x : C.Z l) :
    PadicIntSmulCompatibleSeq C h1 h2 hll (d * e) x = PadicIntSmulCompatibleSeq C h1 h2 hll d (PadicIntSmulCompatibleSeq C h1 h2 hll e x) := by
  letI := CompatibleSeqPadicIntModule C h1 h2 hll; exact mul_smul d e x
theorem padicIntSmulCompatibleSeq_zero_right (d : ℤ_[l]) : PadicIntSmulCompatibleSeq C h1 h2 hll d 0 = 0 := by
  letI := CompatibleSeqPadicIntModule C h1 h2 hll; exact smul_zero d
theorem padicIntSmulCompatibleSeq_add (d : ℤ_[l]) (x y : C.Z l) :
    PadicIntSmulCompatibleSeq C h1 h2 hll d (x + y) = PadicIntSmulCompatibleSeq C h1 h2 hll d x + PadicIntSmulCompatibleSeq C h1 h2 hll d y := by
  letI := CompatibleSeqPadicIntModule C h1 h2 hll; exact smul_add d x y
theorem padicIntSmulCompatibleSeq_add_left (d e : ℤ_[l]) (x : C.Z l) :
    PadicIntSmulCompatibleSeq C h1 h2 hll (d + e) x = PadicIntSmulCompatibleSeq C h1 h2 hll d x + PadicIntSmulCompatibleSeq C h1 h2 hll e x := by
  letI := CompatibleSeqPadicIntModule C h1 h2 hll; exact add_smul d e x

@[instance_reducible] def CompatibleSeqPadicModule : Module ℚ_[l] (C.Z l) :=
  letI := CompatibleSeqPadicIntModule C h1 h2 hll
  { smul := PadicSmulCompatibleSeq C h1 h2 hll
    one_smul := fun x => by
      show PadicSmulCompatibleSeq C h1 h2 hll 1 x = x
      rw [padicSmulCompatibleSeq_eq_shift_iterate C h1 h2 hll 1 x 0 (by simp)]
      have e : ScaledPadicInt (1 : ℚ_[l]) 0 (by simp) = 1 := Subtype.ext (show (l : ℚ_[l]) ^ 0 * 1 = 1 by simp)
      rw [e]; exact one_smul ℤ_[l] x
    mul_smul := fun c c' x => by
      show PadicSmulCompatibleSeq C h1 h2 hll (c * c') x = PadicSmulCompatibleSeq C h1 h2 hll c (PadicSmulCompatibleSeq C h1 h2 hll c' x)
      have hN := padicDenominatorExponent_spec c
      have hN' := padicDenominatorExponent_spec c'
      have hm : ‖(l : ℚ_[l]) ^ (PadicDenominatorExponent c + PadicDenominatorExponent c') * (c * c')‖ ≤ 1 := by
        rw [pow_add, show (l : ℚ_[l]) ^ PadicDenominatorExponent c * (l : ℚ_[l]) ^ PadicDenominatorExponent c' * (c * c') =
          ((l : ℚ_[l]) ^ PadicDenominatorExponent c * c) * ((l : ℚ_[l]) ^ PadicDenominatorExponent c' * c') by ring, norm_mul]
        exact mul_le_one₀ hN (norm_nonneg _) hN'
      rw [padicSmulCompatibleSeq_eq_shift_iterate C h1 h2 hll (c * c') x _ hm, padicSmulCompatibleSeq_eq_shift_iterate C h1 h2 hll c _ _ hN, padicSmulCompatibleSeq_eq_shift_iterate C h1 h2 hll c' x _ hN']
      have e : ScaledPadicInt (c * c') _ hm = ScaledPadicInt c _ hN * ScaledPadicInt c' _ hN' :=
        Subtype.ext (show (l : ℚ_[l]) ^ (PadicDenominatorExponent c + PadicDenominatorExponent c') * (c * c') =
          ((l : ℚ_[l]) ^ PadicDenominatorExponent c * c) * ((l : ℚ_[l]) ^ PadicDenominatorExponent c' * c') by ring)
      rw [e, Function.iterate_add_apply]
      rw [padicIntSmulCompatibleSeq_mul, compatibleSeqShift_iterate_padicIntSmul C h1 h2 hll]
    smul_zero := fun c => by
      show PadicSmulCompatibleSeq C h1 h2 hll c 0 = 0
      unfold PadicSmulCompatibleSeq
      rw [padicIntSmulCompatibleSeq_zero_right, compatibleSeqShift_iterate_zero]
    smul_add := fun c x y => by
      show PadicSmulCompatibleSeq C h1 h2 hll c (x + y) = PadicSmulCompatibleSeq C h1 h2 hll c x + PadicSmulCompatibleSeq C h1 h2 hll c y
      unfold PadicSmulCompatibleSeq
      rw [padicIntSmulCompatibleSeq_add, compatibleSeqShift_iterate_add]
    add_smul := fun c c' x => by
      show PadicSmulCompatibleSeq C h1 h2 hll (c + c') x = PadicSmulCompatibleSeq C h1 h2 hll c x + PadicSmulCompatibleSeq C h1 h2 hll c' x
      have hc := norm_prime_pow_mul_le_one_of_le c (padicDenominatorExponent_spec c) (le_max_left (PadicDenominatorExponent c) (PadicDenominatorExponent c'))
      have hc' := norm_prime_pow_mul_le_one_of_le c' (padicDenominatorExponent_spec c') (le_max_right (PadicDenominatorExponent c) (PadicDenominatorExponent c'))
      have hcc : ‖(l : ℚ_[l]) ^ max (PadicDenominatorExponent c) (PadicDenominatorExponent c') * (c + c')‖ ≤ 1 := by
        rw [mul_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hc hc')
      rw [padicSmulCompatibleSeq_eq_shift_iterate C h1 h2 hll _ x _ hcc, padicSmulCompatibleSeq_eq_shift_iterate C h1 h2 hll _ x _ hc, padicSmulCompatibleSeq_eq_shift_iterate C h1 h2 hll _ x _ hc']
      have e : ScaledPadicInt (c + c') _ hcc = ScaledPadicInt c _ hc + ScaledPadicInt c' _ hc' :=
        Subtype.ext (show (l : ℚ_[l]) ^ max (PadicDenominatorExponent c) (PadicDenominatorExponent c') * (c + c') =
          (l : ℚ_[l]) ^ max (PadicDenominatorExponent c) (PadicDenominatorExponent c') * c + (l : ℚ_[l]) ^ max (PadicDenominatorExponent c) (PadicDenominatorExponent c') * c' by ring)
      rw [e, padicIntSmulCompatibleSeq_add_left, compatibleSeqShift_iterate_add]
    zero_smul := fun x => by
      show PadicSmulCompatibleSeq C h1 h2 hll 0 x = 0
      rw [padicSmulCompatibleSeq_eq_shift_iterate C h1 h2 hll 0 x 0 (by simp)]
      have e : ScaledPadicInt (0 : ℚ_[l]) 0 (by simp) = 0 := Subtype.ext (show (l : ℚ_[l]) ^ 0 * 0 = 0 by simp)
      rw [e]; exact zero_smul ℤ_[l] x }

theorem compatibleSeqPadicModule_spec : letI := CompatibleSeqPadicModule C h1 h2 hll; C.IsFilteredModule l := by
  intro c x n ρ hc hx
  show C.at (PadicSmulCompatibleSeq C h1 h2 hll c x) n ∈ C.G ρ
  rw [padicSmulCompatibleSeq_eq_shift_iterate C h1 h2 hll c x 0 (by simpa using hc)]
  exact padicIntSmulCompatibleSeq_mem_filtration C h1 h2 hll _ x n ρ hx
end
