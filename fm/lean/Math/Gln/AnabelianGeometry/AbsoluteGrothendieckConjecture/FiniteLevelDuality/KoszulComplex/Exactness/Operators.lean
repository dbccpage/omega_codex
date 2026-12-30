import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.KoszulComplex.Exactness.OneVariableContraction

namespace AbsoluteGrothendieck.DualityKoszulLatticeNorm
noncomputable section
open Finset

variable {p : ℕ} [Fact p.Prime] {t k : ℕ}

def koszulPartialDifferential (i : Fin t) : AddMonoid.End (KoszulMultiComplex p t k) :=
  AddMonoidHom.mk' (fun f α => if α i = 0 then 0 else
      (koszulSign t α i : KoszulGroupRing p t k) * kc p t k i (α i - 1) * f (Function.update α i (α i - 1)))
    (by intro f g; funext α; simp only [Pi.add_apply]; split_ifs <;> ring)

def koszulCoordinateHomotopy (i : Fin t) : AddMonoid.End (KoszulMultiComplex p t k) :=
  AddMonoidHom.mk' (fun f α =>
      (koszulSign t α i : KoszulGroupRing p t k) * oneVariableContraction i (α i + 1) (f (Function.update α i (α i + 1))))
    (by intro f g; funext α; simp only [Pi.add_apply, map_add]; ring)

def koszulCoordinateProjection (i : Fin t) : AddMonoid.End (KoszulMultiComplex p t k) :=
  AddMonoidHom.mk' (fun f α => if α i = 0 then coordinateZeroProjection i (f α) else 0)
    (by intro f g; funext α; simp only [Pi.add_apply, map_add]; split_ifs <;> simp)

lemma koszul_Di_apply (i : Fin t) (f : KoszulMultiComplex p t k) (α : Fin t → ℕ) : koszulPartialDifferential i f α =
    if α i = 0 then 0 else
      (koszulSign t α i : KoszulGroupRing p t k) * kc p t k i (α i - 1) * f (Function.update α i (α i - 1)) := rfl
lemma koszul_si_apply (i : Fin t) (f : KoszulMultiComplex p t k) (α : Fin t → ℕ) : koszulCoordinateHomotopy i f α =
    (koszulSign t α i : KoszulGroupRing p t k) * oneVariableContraction i (α i + 1) (f (Function.update α i (α i + 1))) := rfl
lemma koszulCoordinateProjection_apply (i : Fin t) (f : KoszulMultiComplex p t k) (α : Fin t → ℕ) : koszulCoordinateProjection i f α =
    if α i = 0 then coordinateZeroProjection i (f α) else 0 := rfl

lemma koszulComplex_end_mul_apply (F G : AddMonoid.End (KoszulMultiComplex p t k)) (f : KoszulMultiComplex p t k) : (F * G) f = F (G f) := rfl

lemma koszulSign_update_self (α : Fin t → ℕ) (i : Fin t) (v : ℕ) :
    koszulSign t (Function.update α i v) i = koszulSign t α i := by
  unfold koszulSign; congr 1
  refine sum_congr rfl fun l hl => ?_
  have : l ≠ i := by simp at hl; exact ne_of_lt hl
  rw [Function.update_of_ne this]

lemma sgn_ge (α : Fin t → ℕ) (i j : Fin t) (h : ¬ j < i) (v : ℕ) :
    koszulSign t (Function.update α j v) i = koszulSign t α i := by
  unfold koszulSign; congr 1
  refine sum_congr rfl fun l hl => ?_
  have : l ≠ j := by simp at hl; intro e; subst e; exact h hl
  rw [Function.update_of_ne this]

lemma sgn_lt (α : Fin t → ℕ) (i j : Fin t) (h : j < i) (v : ℕ) :
    koszulSign t (Function.update α j (v + 1)) i = -koszulSign t (Function.update α j v) i := by
  unfold koszulSign
  have hm : j ∈ univ.filter (· < i) := by simp [h]
  rw [sum_update_of_mem hm, sum_update_of_mem hm, pow_add, pow_add, pow_add]; ring

lemma koszulSign_mul_self (α : Fin t → ℕ) (i : Fin t) :
    (koszulSign t α i : KoszulGroupRing p t k) * (koszulSign t α i : KoszulGroupRing p t k) = 1 := by
  rw [← Int.cast_mul]; unfold koszulSign; rw [← mul_pow]; norm_num

lemma koszulSign_update_antisymm (α : Fin t → ℕ) (i j : Fin t) (hij : i ≠ j) (hα : α j ≠ 0) :
    (koszulSign t α j : KoszulGroupRing p t k) * koszulSign t (Function.update α j (α j - 1)) i =
      -((koszulSign t α i : KoszulGroupRing p t k) * koszulSign t (Function.update α i (α i + 1)) j) := by
  rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_neg]; congr 1
  rcases lt_or_gt_of_ne hij with h | h
  · rw [sgn_ge α i j (not_lt.2 h.le), sgn_lt α j i h, Function.update_eq_self]; ring
  · have e : Function.update α j (α j - 1 + 1) = α := by
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hα), Function.update_eq_self]
    have := sgn_lt α i j h (α j - 1)
    rw [e] at this
    rw [sgn_ge α j i (not_lt.2 h.le), this]; ring

lemma Di_mul_si_add_si_mul_Di (i : Fin t) : koszulPartialDifferential (p := p) (k := k) i * koszulCoordinateHomotopy i + koszulCoordinateHomotopy i * koszulPartialDifferential i = 1 - koszulCoordinateProjection i := by
  refine AddMonoidHom.ext fun f => funext fun α => ?_
  show koszulPartialDifferential i (koszulCoordinateHomotopy i f) α + koszulCoordinateHomotopy i (koszulPartialDifferential i f) α = f α - koszulCoordinateProjection i f α
  rw [koszul_Di_apply, koszul_si_apply, koszul_si_apply, koszul_Di_apply, koszulCoordinateProjection_apply]
  simp only [Function.update_self, Function.update_idem, koszulSign_update_self, Nat.add_sub_cancel,
    Function.update_eq_self, add_eq_zero, one_ne_zero, and_false, if_false]
  have e2 : (koszulSign t α i : KoszulGroupRing p t k) * oneVariableContraction i (α i + 1) ((koszulSign t α i : KoszulGroupRing p t k) *
      kc p t k i (α i) * f α) = oneVariableContraction i (α i + 1) (kc p t k i (α i) * f α) := by
    rw [mul_assoc, addMonoidHom_map_intCast_mul_koszulGroupRing, ← mul_assoc, koszulSign_mul_self, one_mul]
  rw [e2]
  by_cases h : α i = 0
  · rw [if_pos h, if_pos h, zero_add, h]; exact oneVariableContraction_one_eq_sub_projection i (f α)
  · rw [if_neg h, if_neg h, sub_zero]
    obtain ⟨m, hm⟩ : ∃ m, α i = m + 1 := ⟨α i - 1, by omega⟩
    have e : Function.update α i (α i - 1 + 1) = α := by
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h), Function.update_eq_self]
    rw [e, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h), hm, Nat.add_sub_cancel]
    have h1 := oneVariableContraction_homotopy_succ i m (f α)
    have hs := koszulSign_mul_self (p := p) (k := k) α i
    linear_combination (kc p t k i m * (oneVariableContraction i (m + 1)) (f α)) * hs + h1


lemma partialDifferential_homotopy_anticomm {i j : Fin t} (hij : i ≠ j) :
    koszulPartialDifferential (p := p) (k := k) j * koszulCoordinateHomotopy i + koszulCoordinateHomotopy i * koszulPartialDifferential j = 0 := by
  refine AddMonoidHom.ext fun f => funext fun α => ?_
  show koszulPartialDifferential j (koszulCoordinateHomotopy i f) α + koszulCoordinateHomotopy i (koszulPartialDifferential j f) α = 0
  rw [koszul_Di_apply, koszul_si_apply, koszul_si_apply, koszul_Di_apply]
  have hγ : (Function.update α i (α i + 1)) j = α j := Function.update_of_ne hij.symm _ _
  have hβ : (Function.update α j (α j - 1)) i = α i := Function.update_of_ne hij _ _
  rw [hγ, hβ]
  by_cases h : α j = 0
  · simp [h]
  · rw [if_neg h, if_neg h]
    have e3 : oneVariableContraction i (α i + 1) ((koszulSign t (Function.update α i (α i + 1)) j : KoszulGroupRing p t k) *
        kc p t k j (α j - 1) * f (Function.update (Function.update α i (α i + 1)) j (α j - 1))) =
        (koszulSign t (Function.update α i (α i + 1)) j : KoszulGroupRing p t k) * kc p t k j (α j - 1) *
          oneVariableContraction i (α i + 1) (f (Function.update (Function.update α i (α i + 1)) j (α j - 1))) := by
      rw [mul_assoc, addMonoidHom_map_intCast_mul_koszulGroupRing, map_koszulCoefficient_mul_of_commutes (oneVariableContraction_commutes i _) hij.symm, mul_assoc]
    rw [e3, Function.update_comm hij]
    have hrel := koszulSign_update_antisymm (p := p) (k := k) α i j hij h
    linear_combination (kc p t k j (α j - 1) * oneVariableContraction i (α i + 1)
      (f (Function.update (Function.update α j (α j - 1)) i (α i + 1)))) * hrel

lemma projection_mul_partialDifferential (i : Fin t) : koszulCoordinateProjection (p := p) (k := k) i * koszulPartialDifferential i = 0 := by
  refine AddMonoidHom.ext fun f => funext fun α => ?_
  show koszulCoordinateProjection i (koszulPartialDifferential i f) α = 0
  rw [koszulCoordinateProjection_apply, koszul_Di_apply]
  by_cases h : α i = 0 <;> simp [h]

lemma partialDifferential_mul_projection (i : Fin t) : koszulPartialDifferential (p := p) (k := k) i * koszulCoordinateProjection i = 0 := by
  refine AddMonoidHom.ext fun f => funext fun α => ?_
  show koszulPartialDifferential i (koszulCoordinateProjection i f) α = 0
  rw [koszul_Di_apply, koszulCoordinateProjection_apply, Function.update_self]
  by_cases h : α i = 0
  · rw [if_pos h]
  · rw [if_neg h]
    by_cases h2 : α i - 1 = 0
    · rw [if_pos h2, h2, kc, if_pos (show Even 0 from ⟨0, rfl⟩), mul_assoc, KT_mul_pc, mul_zero]
    · rw [if_neg h2, mul_zero]

lemma Dj_pi_of_ne {i j : Fin t} (hij : i ≠ j) :
    koszulPartialDifferential (p := p) (k := k) j * koszulCoordinateProjection i = koszulCoordinateProjection i * koszulPartialDifferential j := by
  refine AddMonoidHom.ext fun f => funext fun α => ?_
  show koszulPartialDifferential j (koszulCoordinateProjection i f) α = koszulCoordinateProjection i (koszulPartialDifferential j f) α
  rw [koszul_Di_apply, koszulCoordinateProjection_apply, koszulCoordinateProjection_apply, koszul_Di_apply]
  have hβ : (Function.update α j (α j - 1)) i = α i := Function.update_of_ne hij _ _
  rw [hβ]
  by_cases h1 : α i = 0 <;> by_cases h2 : α j = 0 <;>
    simp only [h1, h2, if_true, if_false, map_zero, mul_zero]
  rw [mul_assoc, mul_assoc, ← map_koszulCoefficient_mul_of_commutes (comm_pc i) hij.symm, ← addMonoidHom_map_intCast_mul_koszulGroupRing (coordinateZeroProjection i)]

end
end AbsoluteGrothendieck.DualityKoszulLatticeNorm
