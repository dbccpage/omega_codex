import Mathlib
import Gln.AnabelianGeometry.Foundations.GroupTheory.GradedLieRing.LowerCentralQuotients

noncomputable section

open Classical
open scoped commutatorElement

namespace PadicSections
namespace G

section
variable (E : Type) [Group E]

theorem lcsTerm_le_of_le {m n : ℕ} (h : m ≤ n) : lcsTerm E n ≤ lcsTerm E m := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact (lcsTerm_succ_le E n).trans ih

theorem lcsClass_eq_zero_of_mem_lcsTerm_succ (k : ℕ) {w : E} (hw : w ∈ lcsTerm E (k + 1)) :
    lcsClass E k w = 0 := by
  rw [lcsClass_pos E k w (lcsTerm_succ_le E k hw)]
  show Additive.ofMul _ = Additive.ofMul 1
  congr 1
  rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  exact hw

theorem lcsClass_conj_eq (k m : ℕ) {a c : E} (ha : a ∈ lcsTerm E m)
    (hc : c ∈ lcsTerm E k) : lcsClass E k (a * c * a⁻¹) = lcsClass E k c := by
  have e : a * c * a⁻¹ = ⁅a, c⁆ * c := by simp [commutatorElement_def, mul_assoc]
  have h1 : ⁅a, c⁆ ∈ lcsTerm E (k + 1) :=
    lcsTerm_le_of_le E (by omega) (commutator_mem_lcsTerm_add_succ E ha hc)
  rw [e, lcsClass_mul E k (lcsTerm_succ_le E k h1) hc, lcsClass_eq_zero_of_mem_lcsTerm_succ E k h1,
    zero_add]

variable {p q : ℕ}

theorem lcsClass_commutator_mul_left {g g' h : E} (hg : g ∈ lcsTerm E p) (hg' : g' ∈ lcsTerm E p)
    (hh : h ∈ lcsTerm E q) : lcsClass E (p + q + 1) ⁅g * g', h⁆ =
      lcsClass E (p + q + 1) ⁅g, h⁆ + lcsClass E (p + q + 1) ⁅g', h⁆ := by
  have e : ⁅g * g', h⁆ = g * ⁅g', h⁆ * g⁻¹ * ⁅g, h⁆ := by
    simp [commutatorElement_def, mul_assoc]
  have h1 := commutator_mem_lcsTerm_add_succ E hg' hh
  rw [e, lcsClass_mul E _ (Subgroup.Normal.conj_mem (lcsTerm_normal E _) _ h1 g)
    (commutator_mem_lcsTerm_add_succ E hg hh), lcsClass_conj_eq E _ p hg h1]
  exact add_comm _ _

theorem lcsClass_commutator_mul_right {g h h' : E} (hg : g ∈ lcsTerm E p) (hh : h ∈ lcsTerm E q)
    (hh' : h' ∈ lcsTerm E q) : lcsClass E (p + q + 1) ⁅g, h * h'⁆ =
      lcsClass E (p + q + 1) ⁅g, h⁆ + lcsClass E (p + q + 1) ⁅g, h'⁆ := by
  have e : ⁅g, h * h'⁆ = ⁅g, h⁆ * (h * ⁅g, h'⁆ * h⁻¹) := by
    simp [commutatorElement_def, mul_assoc]
  have h1 := commutator_mem_lcsTerm_add_succ E hg hh'
  rw [e, lcsClass_mul E _ (commutator_mem_lcsTerm_add_succ E hg hh)
    (Subgroup.Normal.conj_mem (lcsTerm_normal E _) _ h1 h), lcsClass_conj_eq E _ q hh h1]

theorem inv_mul_mem_succ_of_lcsClass_eq (k : ℕ) {g g' : E} (hg : g ∈ lcsTerm E k) (hg' : g' ∈ lcsTerm E k)
    (h : lcsClass E k g = lcsClass E k g') : g⁻¹ * g' ∈ lcsTerm E (k + 1) := by
  rw [lcsClass_pos E k g hg, lcsClass_pos E k g' hg'] at h
  have h2 := Additive.ofMul.injective h
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at h2
  exact h2

theorem lcsClass_commutator_congr {g g' h h' : E} (hg : g ∈ lcsTerm E p) (hg' : g' ∈ lcsTerm E p)
    (hh : h ∈ lcsTerm E q) (hh' : h' ∈ lcsTerm E q)
    (e1 : lcsClass E p g = lcsClass E p g')
    (e2 : lcsClass E q h = lcsClass E q h') :
    lcsClass E (p + q + 1) ⁅g, h⁆ = lcsClass E (p + q + 1) ⁅g', h'⁆ := by
  have u1 := inv_mul_mem_succ_of_lcsClass_eq E p hg hg' e1
  have u2 := inv_mul_mem_succ_of_lcsClass_eq E q hh hh' e2
  have hu1 := lcsTerm_succ_le E p u1
  have hu2 := lcsTerm_succ_le E q u2
  have z1 : lcsClass E (p + q + 1) ⁅g⁻¹ * g', h⁆ = 0 :=
    lcsClass_eq_zero_of_mem_lcsTerm_succ E _ (by
      have := commutator_mem_lcsTerm_add_succ E u1 hh
      rwa [show p + 1 + q + 1 = p + q + 1 + 1 by omega] at this)
  have z2 : lcsClass E (p + q + 1) ⁅g', h⁻¹ * h'⁆ = 0 :=
    lcsClass_eq_zero_of_mem_lcsTerm_succ E _ (by
      have := commutator_mem_lcsTerm_add_succ E hg' u2
      rwa [show p + (q + 1) + 1 = p + q + 1 + 1 by omega] at this)
  have a1 : g' = g * (g⁻¹ * g') := by group
  have a2 : h' = h * (h⁻¹ * h') := by group
  calc lcsClass E (p + q + 1) ⁅g, h⁆
      = lcsClass E (p + q + 1) ⁅g, h⁆ +
          lcsClass E (p + q + 1) ⁅g⁻¹ * g', h⁆ := by rw [z1, add_zero]
    _ = lcsClass E (p + q + 1) ⁅g', h⁆ := by
        rw [← lcsClass_commutator_mul_left E hg hu1 hh, ← a1]
    _ = lcsClass E (p + q + 1) ⁅g', h⁆ +
          lcsClass E (p + q + 1) ⁅g', h⁻¹ * h'⁆ := by rw [z2, add_zero]
    _ = lcsClass E (p + q + 1) ⁅g', h'⁆ := by
        rw [← lcsClass_commutator_mul_right E hg' hh hu2, ← a2]

end
section
variable (E : Type) [Group E]

def lcsRep (k : ℕ) (x : lcsQuotientAdd E k) : E :=
  Classical.choose (lcsClass_surj E k x)

theorem lcsRep_mem (k : ℕ) (x : lcsQuotientAdd E k) :
    lcsRep E k x ∈ lcsTerm E k :=
  (Classical.choose_spec (lcsClass_surj E k x)).1

theorem lcsRep_cls (k : ℕ) (x : lcsQuotientAdd E k) :
    lcsClass E k (lcsRep E k x) = x :=
  (Classical.choose_spec (lcsClass_surj E k x)).2

def lcsBracketFun (p q : ℕ) (x : lcsQuotientAdd E p) (y : lcsQuotientAdd E q) : lcsQuotientAdd E (p + q + 1) :=
  lcsClass E (p + q + 1) ⁅lcsRep E p x, lcsRep E q y⁆

theorem lcsBracketFun_cls (p q : ℕ) {g h : E} (hg : g ∈ lcsTerm E p)
    (hh : h ∈ lcsTerm E q) : lcsBracketFun E p q (lcsClass E p g)
      (lcsClass E q h) = lcsClass E (p + q + 1) ⁅g, h⁆ :=
  lcsClass_commutator_congr E (lcsRep_mem E p _) hg (lcsRep_mem E q _) hh
    (lcsRep_cls E p _) (lcsRep_cls E q _)

def lcsBracketHom (p q : ℕ) : lcsQuotientAdd E p →+ lcsQuotientAdd E q →+ lcsQuotientAdd E (p + q + 1) where
  toFun x :=
    { toFun := lcsBracketFun E p q x
      map_zero' := by
        obtain ⟨g, hg, rfl⟩ := lcsClass_surj E p x
        rw [← lcsClass_one E q, lcsBracketFun_cls E p q hg (one_mem _),
          commutatorElement_one_right, lcsClass_one]
      map_add' := fun y y' => by
        obtain ⟨g, hg, rfl⟩ := lcsClass_surj E p x
        obtain ⟨h, hh, rfl⟩ := lcsClass_surj E q y
        obtain ⟨h', hh', rfl⟩ := lcsClass_surj E q y'
        rw [← lcsClass_mul E q hh hh', lcsBracketFun_cls E p q hg (mul_mem hh hh'),
          lcsBracketFun_cls E p q hg hh, lcsBracketFun_cls E p q hg hh',
          lcsClass_commutator_mul_right E hg hh hh'] }
  map_zero' := by
    refine AddMonoidHom.ext (fun y => ?_)
    obtain ⟨h, hh, rfl⟩ := lcsClass_surj E q y
    show lcsBracketFun E p q 0 _ = 0
    rw [← lcsClass_one E p, lcsBracketFun_cls E p q (one_mem _) hh,
      commutatorElement_one_left, lcsClass_one]
  map_add' := fun x x' => by
    refine AddMonoidHom.ext (fun y => ?_)
    obtain ⟨g, hg, rfl⟩ := lcsClass_surj E p x
    obtain ⟨g', hg', rfl⟩ := lcsClass_surj E p x'
    obtain ⟨h, hh, rfl⟩ := lcsClass_surj E q y
    show lcsBracketFun E p q _ _ = lcsBracketFun E p q _ _ + lcsBracketFun E p q _ _
    rw [← lcsClass_mul E p hg hg', lcsBracketFun_cls E p q (mul_mem hg hg') hh,
      lcsBracketFun_cls E p q hg hh, lcsBracketFun_cls E p q hg' hh,
      lcsClass_commutator_mul_left E hg hg' hh]

end



section
variable (E : Type) [Group E]

theorem hall_witt_identity (x y z : E) :
    (y * ⁅⁅y⁻¹, x⁆, z⁆ * y⁻¹) * (z * ⁅⁅z⁻¹, y⁆, x⁆ * z⁻¹) * (x * ⁅⁅x⁻¹, z⁆, y⁆ * x⁻¹) = 1 := by
  simp only [commutatorElement_def]; group

theorem commutator_mem_lcsTerm_of_add_eq {m n K : ℕ} {u v : E} (hu : u ∈ lcsTerm E m)
    (hv : v ∈ lcsTerm E n) (hK : m + n + 1 = K) : ⁅u, v⁆ ∈ lcsTerm E K := by
  subst hK; exact commutator_mem_lcsTerm_add_succ E hu hv

theorem lcsClass_commutator_swap {m n K : ℕ} {u v : E} (hu : u ∈ lcsTerm E m)
    (hv : v ∈ lcsTerm E n) (hK : m + n + 1 = K) :
    lcsClass E K ⁅v, u⁆ = - lcsClass E K ⁅u, v⁆ := by
  rw [← commutatorElement_inv u v, lcsClass_inv E K (commutator_mem_lcsTerm_of_add_eq E hu hv hK)]

theorem lcsClass_commutator_inv_left {m n K : ℕ} {u v : E} (hu : u ∈ lcsTerm E m)
    (hv : v ∈ lcsTerm E n) (hK : m + n + 1 = K) :
    lcsClass E K ⁅u⁻¹, v⁆ = - lcsClass E K ⁅u, v⁆ := by
  subst hK
  have h := lcsClass_commutator_mul_left E (inv_mem hu) hu hv
  rw [inv_mul_cancel, commutatorElement_one_left, lcsClass_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem lcsClass_commutator_inv_right {m n K : ℕ} {u v : E} (hu : u ∈ lcsTerm E m)
    (hv : v ∈ lcsTerm E n) (hK : m + n + 1 = K) :
    lcsClass E K ⁅u, v⁻¹⁆ = - lcsClass E K ⁅u, v⁆ := by
  subst hK
  have h := lcsClass_commutator_mul_right E hu (inv_mem hv) hv
  rw [inv_mul_cancel, commutatorElement_one_right, lcsClass_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem lcsClass_commutator_inv_swap_commutator {m n r K : ℕ} {u v w : E} (hu : u ∈ lcsTerm E m)
    (hv : v ∈ lcsTerm E n) (hw : w ∈ lcsTerm E r) (hK : m + n + r + 2 = K) :
    lcsClass E K ⁅⁅v⁻¹, u⁆, w⁆ = lcsClass E K ⁅⁅u, v⁆, w⁆ := by
  have hK' : m + n + 1 + r + 1 = K := by omega
  subst hK'
  have e1 : lcsClass E (m + n + 1) ⁅v⁻¹, u⁆ = lcsClass E (m + n + 1) ⁅u, v⁆ := by
    rw [lcsClass_commutator_inv_left E hv hu (by omega), lcsClass_commutator_swap E hu hv rfl, neg_neg]
  exact lcsClass_commutator_congr E (commutator_mem_lcsTerm_of_add_eq E (inv_mem hv) hu (by omega))
    (commutator_mem_lcsTerm_add_succ E hu hv) hw hw e1 rfl

theorem lcsClass_commutator_cyclic_sum_eq_zero {p q r : ℕ} {g h i : E} (hg : g ∈ lcsTerm E p)
    (hh : h ∈ lcsTerm E q) (hi : i ∈ lcsTerm E r) :
    lcsClass E (p + q + r + 2) ⁅⁅g, h⁆, i⁆ +
      lcsClass E (p + q + r + 2) ⁅⁅h, i⁆, g⁆ +
      lcsClass E (p + q + r + 2) ⁅⁅i, g⁆, h⁆ = 0 := by
  set K := p + q + r + 2
  have m1 : ⁅⁅h⁻¹, g⁆, i⁆ ∈ lcsTerm E K :=
    commutator_mem_lcsTerm_of_add_eq E (commutator_mem_lcsTerm_of_add_eq E (inv_mem hh) hg rfl) hi (by omega)
  have m2 : ⁅⁅i⁻¹, h⁆, g⁆ ∈ lcsTerm E K :=
    commutator_mem_lcsTerm_of_add_eq E (commutator_mem_lcsTerm_of_add_eq E (inv_mem hi) hh rfl) hg (by omega)
  have m3 : ⁅⁅g⁻¹, i⁆, h⁆ ∈ lcsTerm E K :=
    commutator_mem_lcsTerm_of_add_eq E (commutator_mem_lcsTerm_of_add_eq E (inv_mem hg) hi rfl) hh (by omega)
  have hw := congrArg (lcsClass E K) (hall_witt_identity E g h i)
  have c1 := (lcsTerm_normal E K).conj_mem _ m1 h
  have c2 := (lcsTerm_normal E K).conj_mem _ m2 i
  have c3 := (lcsTerm_normal E K).conj_mem _ m3 g
  rw [lcsClass_mul E K (mul_mem c1 c2) c3, lcsClass_mul E K c1 c2,
    lcsClass_conj_eq E K q hh m1, lcsClass_conj_eq E K r hi m2,
    lcsClass_conj_eq E K p hg m3, lcsClass_one,
    lcsClass_commutator_inv_swap_commutator E hg hh hi rfl, lcsClass_commutator_inv_swap_commutator E hh hi hg (by omega),
    lcsClass_commutator_inv_swap_commutator E hi hg hh (by omega)] at hw
  exact hw


theorem lcsBracketHom_class (p q : ℕ) (g h : E) (hg : g ∈ lcsTerm E p) (hh : h ∈ lcsTerm E q) :
    lcsBracketHom E p q (lcsClass E p g) (lcsClass E q h) =
      lcsClass E (p + q + 1) ⁅g, h⁆ := lcsBracketFun_cls E p q hg hh

theorem lcsClass_commutator_jacobi (p q r : ℕ) (g h i : E) (hg : g ∈ lcsTerm E p)
    (hh : h ∈ lcsTerm E q) (hi : i ∈ lcsTerm E r) :
      lcsClass E (p + q + r + 2) ⁅g, ⁅h, i⁆⁆ =
        lcsClass E (p + q + r + 2) ⁅⁅g, h⁆, i⁆ +
          lcsClass E (p + q + r + 2) ⁅h, ⁅g, i⁆⁆ := by
  have hc := lcsClass_commutator_cyclic_sum_eq_zero E hg hh hi
  have mhi := commutator_mem_lcsTerm_add_succ E hh hi
  have mgi := commutator_mem_lcsTerm_add_succ E hg hi
  have mig := commutator_mem_lcsTerm_add_succ E hi hg
  have s1 : lcsClass E (p + q + r + 2) ⁅g, ⁅h, i⁆⁆ =
      - lcsClass E (p + q + r + 2) ⁅⁅h, i⁆, g⁆ :=
    lcsClass_commutator_swap E mhi hg (by omega)
  have s2 : lcsClass E (p + q + r + 2) ⁅h, ⁅g, i⁆⁆ =
      lcsClass E (p + q + r + 2) ⁅⁅i, g⁆, h⁆ := by
    rw [← commutatorElement_inv i g, lcsClass_commutator_inv_right E hh mig (by omega),
      lcsClass_commutator_swap E mig hh (by omega), neg_neg]
  rw [s1, s2]
  calc - lcsClass E (p + q + r + 2) ⁅⁅h, i⁆, g⁆
      = - lcsClass E (p + q + r + 2) ⁅⁅h, i⁆, g⁆ + 0 := (add_zero _).symm
    _ = - lcsClass E (p + q + r + 2) ⁅⁅h, i⁆, g⁆ +
        (lcsClass E (p + q + r + 2) ⁅⁅g, h⁆, i⁆ +
          lcsClass E (p + q + r + 2) ⁅⁅h, i⁆, g⁆ +
          lcsClass E (p + q + r + 2) ⁅⁅i, g⁆, h⁆) := by rw [hc]
    _ = _ := by abel

end

end G
end PadicSections
