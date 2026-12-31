import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.AutomorphismPeriods

namespace PadicSections
namespace G

variable {E A : Type} [Field E] [Field A] [Algebra E A] [Algebra.IsAlgebraic E A]

open Classical in
noncomputable def LeastAutPeriod (σ : GaloisClosureAutGroup E A) (a : A) : ℕ := Nat.find (exists_closureAut_pow_apply_eq_self σ a)

theorem leastAutPeriod_spec (σ : GaloisClosureAutGroup E A) (a : A) :
    1 ≤ LeastAutPeriod σ a ∧ (σ ^ LeastAutPeriod σ a) a = a := by
  classical
  exact Nat.find_spec (exists_closureAut_pow_apply_eq_self σ a)

theorem leastAutPeriod_min (σ : GaloisClosureAutGroup E A) {a : A} {d : ℕ} (hd : 1 ≤ d) (h : (σ ^ d) a = a) :
    LeastAutPeriod σ a ≤ d := by
  classical
  exact Nat.find_min' (exists_closureAut_pow_apply_eq_self σ a) ⟨hd, h⟩

noncomputable def ProPartFun {r : ℕ} (hr : r.Prime) (σ : GaloisClosureAutGroup E A) (a : A) : A :=
  (σ ^ ProPartExponent hr (LeastAutPeriod σ a)) a

theorem proPartFun_eq_pow_proPartExponent {r : ℕ} (hr : r.Prime) (σ : GaloisClosureAutGroup E A) {a : A} {d n : ℕ} (hd : 1 ≤ d)
    (h : (σ ^ d) a = a) (hdn : d ≤ n) : ProPartFun hr σ a = (σ ^ ProPartExponent hr n) a := by
  obtain ⟨h1, h2⟩ := leastAutPeriod_spec σ a
  have hm := leastAutPeriod_min σ hd h
  exact closureAut_pow_apply_eq_of_modEq σ h2 (proPartExponent_modEq hr h1 le_rfl (hm.trans hdn))

theorem exists_common_closureAut_period (σ : GaloisClosureAutGroup E A) (a b : A) : ∃ D : ℕ, 1 ≤ D ∧ (σ ^ D) a = a ∧
    (σ ^ D) b = b := by
  obtain ⟨da, ha1, ha⟩ := exists_closureAut_pow_apply_eq_self σ a
  obtain ⟨db, hb1, hb⟩ := exists_closureAut_pow_apply_eq_self σ b
  refine ⟨da * db, Nat.one_le_iff_ne_zero.mpr (by positivity), closureAut_pow_mul_apply_eq_self σ ha db, ?_⟩
  rw [mul_comm]; exact closureAut_pow_mul_apply_eq_self σ hb da

noncomputable def ProPartAlgHom {r : ℕ} (hr : r.Prime) (σ : GaloisClosureAutGroup E A) : A →ₐ[E] A where
  toFun := ProPartFun hr σ
  map_one' := by
    rw [proPartFun_eq_pow_proPartExponent hr σ (d := 1) (n := 1) le_rfl (by simp) le_rfl, map_one]
  map_mul' a b := by
    obtain ⟨D, hD, ha, hb⟩ := exists_common_closureAut_period σ a b
    have hab : (σ ^ D) (a * b) = a * b := by rw [map_mul, ha, hb]
    rw [proPartFun_eq_pow_proPartExponent hr σ hD hab le_rfl, proPartFun_eq_pow_proPartExponent hr σ hD ha le_rfl,
      proPartFun_eq_pow_proPartExponent hr σ hD hb le_rfl, map_mul]
  map_zero' := by
    rw [proPartFun_eq_pow_proPartExponent hr σ (d := 1) (n := 1) le_rfl (by simp) le_rfl, map_zero]
  map_add' a b := by
    obtain ⟨D, hD, ha, hb⟩ := exists_common_closureAut_period σ a b
    have hab : (σ ^ D) (a + b) = a + b := by rw [map_add, ha, hb]
    rw [proPartFun_eq_pow_proPartExponent hr σ hD hab le_rfl, proPartFun_eq_pow_proPartExponent hr σ hD ha le_rfl,
      proPartFun_eq_pow_proPartExponent hr σ hD hb le_rfl, map_add]
  commutes' c := by
    show ProPartFun hr σ (algebraMap E A c) = algebraMap E A c
    rw [proPartFun_eq_pow_proPartExponent hr σ (d := 1) (n := 1) le_rfl (by simp) le_rfl, AlgEquiv.commutes]

noncomputable def ProPartAut {r : ℕ} (hr : r.Prime) (σ : GaloisClosureAutGroup E A) : GaloisClosureAutGroup E A :=
  AlgEquiv.ofBijective (ProPartAlgHom hr σ) (Algebra.IsAlgebraic.algHom_bijective _)

theorem proPartAut_apply {r : ℕ} (hr : r.Prime) (σ : GaloisClosureAutGroup E A) {a : A} {d n : ℕ}
    (hd : 1 ≤ d) (h : (σ ^ d) a = a) (hdn : d ≤ n) :
    ProPartAut hr σ a = (σ ^ ProPartExponent hr n) a :=
  proPartFun_eq_pow_proPartExponent hr σ hd h hdn

theorem proPartAut_pow {r : ℕ} (hr : r.Prime) (σ : GaloisClosureAutGroup E A) {a : A} {d n : ℕ}
    (hd : 1 ≤ d) (h : (σ ^ d) a = a) (hdn : d ≤ n) :
    ∀ j : ℕ, (ProPartAut hr σ ^ j) a = (σ ^ (ProPartExponent hr n * j)) a := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have hb : (σ ^ d) ((σ ^ (ProPartExponent hr n * j)) a) = (σ ^ (ProPartExponent hr n * j)) a := by
      rw [← AlgEquiv.mul_apply, ← pow_add, add_comm, pow_add, AlgEquiv.mul_apply, h]
    rw [pow_succ', AlgEquiv.mul_apply, ih, proPartAut_apply hr σ hd hb hdn,
      ← AlgEquiv.mul_apply, ← pow_add, Nat.mul_succ, add_comm]

end G
end PadicSections
