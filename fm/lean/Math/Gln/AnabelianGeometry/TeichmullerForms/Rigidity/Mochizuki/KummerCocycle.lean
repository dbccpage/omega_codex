import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.FaltingsExtension

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
open PadicInt

variable {p : ℕ} [hp : Fact p.Prime] {k : Type} [Field k]

theorem toZModPow_eq_iff {n : ℕ} {a b : ℤ_[p]} : a.toZModPow n = b.toZModPow n ↔ ‖a - b‖ ≤ (p : ℝ)⁻¹ ^ n := by
  rw [← RingHom.sub_mem_ker_iff, ker_toZModPow, ← norm_le_pow_iff_mem_span_pow]
  simp

theorem norm_sub_val_le (n : ℕ) (a : ℤ_[p]) : ‖a - (a.toZModPow n).val‖ ≤ (p : ℝ)⁻¹ ^ n :=
  toZModPow_eq_iff.1 (by rw [map_natCast, ZMod.natCast_zmod_val])

theorem isLocallyConstant_toZModPow (n : ℕ) : IsLocallyConstant (toZModPow (p := p) n) :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun a => Filter.mem_of_superset
    (Metric.closedBall_mem_nhds a (by have := hp.out.pos; positivity))
    fun _ h => toZModPow_eq_iff.2 (mem_closedBall_iff_norm.1 h)

namespace RootSystem

variable (p k) in
theorem nonempty [IsAlgClosed k] [CharZero k] : Nonempty (RootSystem p k) := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k p
  choose r hr using fun x : k => IsAlgClosed.exists_pow_nat_eq x hp.out.pos
  have pow (n) : r^[n] ζ ^ p ^ n = ζ := by
    induction n with
    | zero => simp
    | succ n ih => rwa [Function.iterate_succ_apply', pow_succ', pow_mul, hr]
  refine ⟨fun n => r^[n] ζ ^ p, fun n => by rw [Function.iterate_succ_apply', hr], fun n => ?_⟩
  refine IsPrimitiveRoot.pow (NeZero.pos _) (IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime_pow ?_ ?_)) (pow_succ' p n)
  · rw [pow]; exact hζ.ne_one hp.out.one_lt
  · rw [pow_succ, pow_mul, pow, hζ.pow_eq_one]

variable (R : RootSystem p k) {n : ℕ} {a b : ℤ_[p]}

def pow (n : ℕ) (a : ℤ_[p]) : k := R.ζ n ^ (a.toZModPow n).val

theorem pow_eq_pow_iff {m : ℕ} : R.pow n a = R.ζ n ^ m ↔ a.toZModPow n = m := by
  rw [pow, ((R.isPrimitiveRoot n).isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq,
    ← (R.isPrimitiveRoot n).eq_orderOf, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]

theorem pow_eq_iff : R.pow n a = R.pow n b ↔ a.toZModPow n = b.toZModPow n :=
  R.pow_eq_pow_iff.trans (by simp)

@[simp] theorem pow_zero : R.pow n 0 = 1 := by simp [pow]

theorem pow_add : R.pow n (a + b) = R.pow n a * R.pow n b :=
  (R.pow_eq_pow_iff.2 (by simp)).trans (_root_.pow_add ..)

theorem pow_mul : R.pow n (a * b) = R.pow n a ^ (b.toZModPow n).val :=
  (R.pow_eq_pow_iff.2 (by simp)).trans (_root_.pow_mul ..)

@[simp] theorem pow_pow : R.pow n a ^ p ^ n = 1 := by
  rw [pow, pow_right_comm, (R.isPrimitiveRoot n).pow_eq_one, one_pow]

theorem pow_succ : R.pow (n + 1) a ^ p = R.pow n a := by
  rw [pow, pow_right_comm, R.pow_eq, eq_comm, pow_eq_pow_iff]
  simp

variable {Ω G : Type} [Field Ω] [Algebra k Ω] [Group G] [MulSemiringAction G Ω] [SMulCommClass G k Ω]
  [IsAlgClosed Ω] {f h y : Ω} {γ : G}

theorem exists_kummer (h0 : f ≠ 0) (hf : γ • f = f) : ∃ a, ∀ n y, y ^ p ^ n = f → γ • y = R.pow n a • y := by
  let A (n) := {a | ∀ y, y ^ p ^ n = f → γ • y = R.pow n a • y}
  have closed (n) : IsClosed (A n) := isOpen_compl_iff.1 <|
    isLocallyConstant_toZModPow n {m | ∀ y, y ^ p ^ n = f → γ • y = R.ζ n ^ m.val • y}ᶜ
  refine Set.nonempty_iInter.1 <| IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed A
    (fun n a ha y hy => ?_) (fun n => ?_) (closed 0).isCompact closed
  · obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq y hp.out.pos
    rw [smul_pow', ha z (by rwa [pow_succ', _root_.pow_mul]), smul_pow, pow_succ]
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq f (NeZero.pos (p ^ n))
  have (y) (hy : y ^ p ^ n = f) : ∃ m : ℕ, y = R.ζ n ^ m • z := by
    obtain ⟨m, -, hm⟩ := ((R.isPrimitiveRoot n).map_of_injective (algebraMap k Ω).injective).eq_pow_of_pow_eq_one
      (ξ := y / z) (by rw [div_pow, hy, hz, div_self h0])
    exact ⟨m, by rw [Algebra.smul_def, map_pow, hm, div_mul_cancel₀ _ (ne_zero_pow (NeZero.ne (p ^ n)) (hz ▸ h0))]⟩
  obtain ⟨m, hm⟩ := this (γ • z) (by rw [← smul_pow', hz, hf])
  refine ⟨m, fun y hy => ?_⟩
  obtain ⟨j, rfl⟩ := this y hy
  rw [smul_comm, hm, smul_comm, R.pow_eq_pow_iff.2 (map_natCast _ m)]

open Classical in
def kummer (f : Ω) (γ : G) : ℤ_[p] := if h : f ≠ 0 ∧ γ • f = f then (R.exists_kummer h.1 h.2).choose else 0

theorem smul_root (hf : γ • f = f) (hy : y ^ p ^ n = f) : γ • y = R.pow n (R.kummer f γ) • y := by
  by_cases h0 : f = 0
  · simp [eq_zero_of_pow_eq_zero (hy.trans h0)]
  · simpa [kummer, h0, hf] using (R.exists_kummer h0 hf).choose_spec n y hy

theorem toZModPow_kummer (h0 : f ≠ 0) (hy : y ^ p ^ n = f) (h : γ • y = R.pow n a • y) :
    (R.kummer f γ).toZModPow n = a.toZModPow n :=
  R.pow_eq_iff.1 <| smul_left_injective k (ne_zero_pow (NeZero.ne (p ^ n)) (hy ▸ h0)) <|
    (R.smul_root (by rw [← hy, smul_pow', h, smul_pow, pow_pow, one_smul]) hy).symm.trans h

theorem kummer_mul (f0 : f ≠ 0) (h0 : h ≠ 0) (hf : γ • f = f) (hh : γ • h = h) :
    R.kummer (f * h) γ = R.kummer f γ + R.kummer h γ := by
  refine ext_of_toZModPow.1 fun n => ?_
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq f (NeZero.pos (p ^ n))
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq h (NeZero.pos (p ^ n))
  refine R.toZModPow_kummer (y := y * z) (mul_ne_zero f0 h0) (by rw [mul_pow, hy, hz]) ?_
  rw [smul_mul', R.smul_root hf hy, R.smul_root hh hz, pow_add, smul_mul_smul_comm]

theorem kummer_algebraMap [IsAlgClosed k] (c : k) : R.kummer (algebraMap k Ω c) γ = 0 := by
  by_cases h0 : c = 0
  · simp [kummer, h0]
  refine ext_of_toZModPow.1 fun n => ?_
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq c (NeZero.pos (p ^ n))
  exact R.toZModPow_kummer (y := algebraMap k Ω y) (by simpa) (by simp [← hy]) (by simp)

theorem kummer_conj (ε : Ω →+* Ω) {γ' : G} (hγ : ∀ x, ε (γ • x) = γ' • ε x) (h0 : f ≠ 0) (hf : γ • f = f)
    (hε : ε f = f) (ha : ∀ n (ζ : k), ζ ^ p ^ n = 1 →
      ε (algebraMap k Ω ζ) = algebraMap k Ω (ζ ^ (a.toZModPow n).val)) : R.kummer f γ' = R.kummer f γ * a := by
  refine ext_of_toZModPow.1 fun n => ?_
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq f (NeZero.pos (p ^ n))
  refine R.toZModPow_kummer (y := ε y) h0 (by rw [← map_pow, hy, hε]) ?_
  rw [← hγ, R.smul_root hf hy, Algebra.smul_def, map_mul, ha n _ R.pow_pow, pow_mul, Algebra.smul_def]

end RootSystem

end MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
