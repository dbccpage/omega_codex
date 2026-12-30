import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Int.Order.Units
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
set_option autoImplicit false
open Finset
noncomputable section
namespace ArtinGaloisProofs.ClassFunctionDegree

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def orb (S : Finset ℤˣ) (x : ι → ℂ) (r : ι → ℤ) : ℂ :=
  ∑ π : Equiv.Perm ι, ∑ ε : ι → S, ∏ i, x (π i) ^ (((ε i : ℤˣ) : ℤ) * r i)

def psum (S : Finset ℤˣ) (x : ι → ℂ) (m : ℤ) : ℂ :=
  ∑ i, ∑ s : S, x i ^ (((s : ℤˣ) : ℤ) * m)

def deg (r : ι → ℤ) : ℕ := ∑ i, (r i).natAbs

def signMulEquiv (S : Finset ℤˣ) (hS : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (e : S) : S ≃ S where
  toFun s := ⟨e * s, hS _ e.2 _ s.2⟩
  invFun s := ⟨e * s, hS _ e.2 _ s.2⟩
  left_inv s := Subtype.ext (by
    show (e : ℤˣ) * ((e : ℤˣ) * s) = s
    rw [← mul_assoc, Int.units_mul_self, one_mul])
  right_inv s := Subtype.ext (by
    show (e : ℤˣ) * ((e : ℤˣ) * s) = s
    rw [← mul_assoc, Int.units_mul_self, one_mul])

theorem psum_mul_orb (S : Finset ℤˣ) (hS : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (x : ι → ℂ)
    (hx : ∀ i, x i ≠ 0) (m : ℤ) (r : ι → ℤ) :
    psum S x m * orb S x r = ∑ k, ∑ s : S, orb S x (r + Pi.single k (((s : ℤˣ) : ℤ) * m)) := by
  have key : ∀ (π : Equiv.Perm ι) (ε : ι → S),
      psum S x m * ∏ i, x (π i) ^ (((ε i : ℤˣ) : ℤ) * r i) =
      ∑ k, ∑ s : S, ∏ i, x (π i) ^ (((ε i : ℤˣ) : ℤ) * (r + Pi.single k (((s : ℤˣ) : ℤ) * m) : ι → ℤ) i) := by
    intro π ε
    rw [psum, Finset.sum_mul, ← Equiv.sum_comp π]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul, ← Equiv.sum_comp (signMulEquiv S hS (ε k))]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Pi.add_apply, mul_add]
    rw [Finset.prod_congr rfl fun i _ => zpow_add₀ (hx (π i)) _ _, Finset.prod_mul_distrib, mul_comm]
    congr 1
    rw [Finset.prod_eq_single k]
    · simp only [Pi.single_eq_same, signMulEquiv, Equiv.coe_fn_mk, Units.val_mul]
      ring_nf
    · intro b _ hb
      simp [hb]
    · simp
  simp only [orb, Finset.mul_sum, key]
  refine (Finset.sum_congr rfl fun π _ => Finset.sum_comm).trans ?_
  refine (Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_comm

theorem orb_perm (S : Finset ℤˣ) (x : ι → ℂ) (r : ι → ℤ) (τ : Equiv.Perm ι) :
    orb S x (r ∘ τ) = orb S x r := by
  unfold orb
  rw [← Equiv.sum_comp (Equiv.mulRight τ)]
  refine Finset.sum_congr rfl fun π _ => ?_
  let e : (ι → S) ≃ (ι → S) :=
    { toFun := fun ε => ε ∘ τ, invFun := fun ε => ε ∘ τ.symm,
      left_inv := fun ε => by funext i; simp, right_inv := fun ε => by funext i; simp }
  symm
  refine Fintype.sum_equiv e _ _ fun ε => ?_
  show ∏ i, x (π i) ^ (((ε i : ℤˣ) : ℤ) * r i) = ∏ i, x ((π * τ) i) ^ (((ε (τ i) : ℤˣ) : ℤ) * r (τ i))
  exact (Equiv.prod_comp τ (fun i => x (π i) ^ (((ε i : ℤˣ) : ℤ) * r i))).symm

theorem orb_sign (S : Finset ℤˣ) (hS : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (x : ι → ℂ) (r : ι → ℤ)
    (δ : ι → S) : orb S x (fun i => ((δ i : ℤˣ) : ℤ) * r i) = orb S x r := by
  unfold orb
  refine Finset.sum_congr rfl fun π _ => ?_
  let e : (ι → S) ≃ (ι → S) :=
    { toFun := fun ε i => signMulEquiv S hS (δ i) (ε i), invFun := fun ε i => signMulEquiv S hS (δ i) (ε i),
      left_inv := fun ε => by funext i; exact (signMulEquiv S hS (δ i)).left_inv (ε i),
      right_inv := fun ε => by funext i; exact (signMulEquiv S hS (δ i)).left_inv (ε i) }
  refine Fintype.sum_equiv e _ _ fun ε => ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  show _ = x (π i) ^ ((((δ i : ℤˣ) * (ε i : ℤˣ) : ℤˣ) : ℤ) * r i)
  rw [Units.val_mul]
  ring_nf

section rep
variable {X : Type}

def Rep (T : Set X) (V : Submodule ℂ (X → ℂ)) : Submodule ℂ (X → ℂ) where
  carrier := {φ | ∃ F ∈ V, ∀ g ∈ T, F g = φ g}
  add_mem' := by
    rintro φ ψ ⟨F, hF, e⟩ ⟨G, hG, e'⟩
    exact ⟨F + G, V.add_mem hF hG, fun g hg => by simp [e g hg, e' g hg]⟩
  zero_mem' := ⟨0, V.zero_mem, fun _ _ => rfl⟩
  smul_mem' := by
    rintro c φ ⟨F, hF, e⟩
    exact ⟨c • F, V.smul_mem c hF, fun g hg => by simp [e g hg]⟩

theorem rep_congr {T : Set X} {V : Submodule ℂ (X → ℂ)} {φ ψ : X → ℂ} (h : φ ∈ Rep T V)
    (e : ∀ g ∈ T, φ g = ψ g) : ψ ∈ Rep T V := by
  obtain ⟨F, hF, e'⟩ := h
  exact ⟨F, hF, fun g hg => (e' g hg).trans (e g hg)⟩

theorem rep_mono {T : Set X} {V V' : Submodule ℂ (X → ℂ)} (h : V ≤ V') : Rep T V ≤ Rep T V' := by
  rintro φ ⟨F, hF, e⟩
  exact ⟨F, h hF, e⟩

structure Hyp (T : Set X) (x : X → ι → ℂ) (S : Finset ℤˣ) (V : ℕ → Submodule ℂ (X → ℂ))
    (t : ℤ → X → ℂ) (κ : ℂ) : Prop where
  nz : ∀ g ∈ T, ∀ i, x g i ≠ 0
  one : 1 ∈ S
  mul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S
  mono : Monotone V
  c1 : (1 : X → ℂ) ∈ V 0
  mulT : ∀ a m, ∀ F ∈ V a, (fun g => F g * t m g) ∈ V (a + m.natAbs)
  tr : ∀ g ∈ T, ∀ m, t m g = κ + psum S (x g) m

variable {T : Set X} {x : X → ι → ℂ} {S : Finset ℤˣ} {V : ℕ → Submodule ℂ (X → ℂ)}
  {t : ℤ → X → ℂ} {κ : ℂ}

omit [DecidableEq ι] in
theorem rep_const (h : Hyp T x S V t κ) (a : ℕ) (c : ℂ) : (fun _ => c) ∈ Rep T (V a) :=
  ⟨c • (1 : X → ℂ), h.mono (Nat.zero_le a) ((V 0).smul_mem c h.c1), fun g _ => by simp⟩

omit [DecidableEq ι] in
theorem rep_psum (h : Hyp T x S V t κ) {a : ℕ} {φ : X → ℂ} (hφ : φ ∈ Rep T (V a)) (m : ℤ) :
    (fun g => φ g * psum S (x g) m) ∈ Rep T (V (a + m.natAbs)) := by
  obtain ⟨F, hF, e⟩ := hφ
  refine ⟨(fun g => F g * t m g) - κ • F, (V _).sub_mem (h.mulT a m F hF)
    ((V _).smul_mem κ (h.mono (Nat.le_add_right a _) hF)), fun g hg => ?_⟩
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h.tr g hg m, e g hg]
  ring

theorem natAbs_unit_mul (s : ℤˣ) (m : ℤ) : ((s : ℤ) * m).natAbs = m.natAbs := by
  rcases Int.units_eq_one_or s with h | h <;> simp [h]

theorem deg_add_single (r : ι → ℤ) (k : ι) (v : ℤ) : deg (r + Pi.single k v) ≤ deg r + v.natAbs := by
  unfold deg
  have h1 : ∀ i, ((r + Pi.single k v : ι → ℤ) i).natAbs ≤ (r i).natAbs + ((Pi.single k v : ι → ℤ) i).natAbs :=
    fun i => Int.natAbs_add_le (r i) ((Pi.single k v : ι → ℤ) i)
  have h2 : ∑ i, ((Pi.single k v : ι → ℤ) i).natAbs = v.natAbs := by
    rw [Finset.sum_eq_single k (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]
    simp
  calc _ ≤ ∑ i, ((r i).natAbs + ((Pi.single k v : ι → ℤ) i).natAbs) := Finset.sum_le_sum fun i _ => h1 i
    _ = _ := by rw [Finset.sum_add_distrib, h2]

theorem orb_zero (y : ι → ℂ) (r : ι → ℤ) (hr : ∀ i, r i = 0) :
    orb S y r = (Fintype.card (Equiv.Perm ι) * Fintype.card (ι → S) : ℂ) := by
  simp [orb, hr]

theorem orb_rep (h : Hyp T x S V t κ) : ∀ (n : ℕ) (r : ι → ℤ), (univ.filter fun i => r i ≠ 0).card ≤ n →
    (fun g => orb S (x g) r) ∈ Rep T (V (deg r)) := by
  intro n
  induction n with
  | zero =>
    intro r hr
    have h0 : ∀ i, r i = 0 := by
      intro i; by_contra hi
      have : i ∈ univ.filter fun i => r i ≠ 0 := by simp [hi]
      rw [Nat.le_zero, Finset.card_eq_zero] at hr
      simp [hr] at this
    exact rep_congr (rep_const h _ _) fun g _ => (orb_zero (x g) r h0).symm
  | succ n ih =>
    intro r hr
    by_cases h0 : ∀ i, r i = 0
    · exact rep_congr (rep_const h _ _) fun g _ => (orb_zero (x g) r h0).symm
    simp only [not_forall] at h0
    obtain ⟨i, hi⟩ := h0
    set m := r i with hm
    set r' := Function.update r i 0 with hr'
    have hsupp : (univ.filter fun l => r' l ≠ 0) = (univ.filter fun l => r l ≠ 0).erase i := by
      ext l
      by_cases hl : l = i <;> simp [hr', Function.update_apply, hl]
    have hmem : i ∈ univ.filter fun l => r l ≠ 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hc' : (univ.filter fun l => r' l ≠ 0).card ≤ n := by
      rw [hsupp, Finset.card_erase_of_mem hmem]; omega
    have hdeg : deg r = deg r' + m.natAbs := by
      unfold deg
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have : ∑ x ∈ univ.erase i, (r' x).natAbs = ∑ x ∈ univ.erase i, (r x).natAbs :=
        Finset.sum_congr rfl fun l hl => by
          rw [hr', Function.update_of_ne (Finset.ne_of_mem_erase hl)]
      rw [this, hr', Function.update_self]
      simp [hm]; ring
    have heq : ∀ (y : ι → ℂ) (k : ι) (s : S), ¬ (k ≠ i ∧ r k ≠ 0) →
        orb S y (r' + Pi.single k (((s : ℤˣ) : ℤ) * m)) = orb S y r := by
      intro y k s hk
      let δ : ι → S := fun l => if l = k then s else ⟨1, h.one⟩
      have : r' + Pi.single k (((s : ℤˣ) : ℤ) * m) = fun l => ((δ l : ℤˣ) : ℤ) * (r ∘ Equiv.swap i k) l := by
        funext l
        simp only [Pi.add_apply, hr', Function.comp_apply, δ]
        by_cases hlk : l = k
        · subst hlk
          by_cases hli : l = i
          · subst hli; simp [hm]
          · have : r l = 0 := by tauto
            simp [Function.update_of_ne hli, this, hm, Equiv.swap_apply_right]
        · by_cases hli : l = i
          · subst hli
            have : r k = 0 ∨ k = l := by tauto
            rcases this with h1 | h1
            · simp [hlk, Equiv.swap_apply_left, h1]
            · exact absurd h1.symm hlk
          · simp [hlk, hli, Equiv.swap_apply_of_ne_of_ne hli hlk]
      rw [this, orb_sign S h.mul y _ δ, orb_perm]
    have hlow : ∀ k, (k ≠ i ∧ r k ≠ 0) → ∀ s : S,
        (fun g => orb S (x g) (r' + Pi.single k (((s : ℤˣ) : ℤ) * m))) ∈ Rep T (V (deg r)) := by
      intro k hk s
      refine rep_mono (h.mono ?_) (ih _ ?_)
      · calc _ ≤ deg r' + (((s : ℤˣ) : ℤ) * m).natAbs := deg_add_single _ _ _
          _ = deg r := by rw [natAbs_unit_mul, hdeg]
      · have hsub : (univ.filter fun l => (r' + Pi.single k (((s : ℤˣ) : ℤ) * m) : ι → ℤ) l ≠ 0) ⊆
            (univ.filter fun l => r l ≠ 0).erase i := by
          intro l hl
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply] at hl
          rw [Finset.mem_erase, Finset.mem_filter]
          by_cases hli : l = i
          · exfalso
            rw [hli] at hl
            simp [hr', Ne.symm hk.1] at hl
          · refine ⟨hli, Finset.mem_univ _, ?_⟩
            by_cases hlk : l = k
            · subst hlk; exact hk.2
            · simpa [hr', Function.update_of_ne hli, hlk] using hl
        calc _ ≤ _ := Finset.card_le_card hsub
          _ ≤ n := by rw [Finset.card_erase_of_mem hmem]; omega
    set P : ι → Prop := fun k => k ≠ i ∧ r k ≠ 0
    set c : ℂ := (((univ.filter fun k => ¬ P k).card * Fintype.card S : ℕ) : ℂ)
    have hc : c ≠ 0 := by
      have h1 : 0 < (univ.filter fun k => ¬ P k).card :=
        Finset.card_pos.mpr ⟨i, by simp [P]⟩
      have h2 : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨⟨1, h.one⟩⟩
      simp only [c, ne_eq, Nat.cast_eq_zero]
      positivity
    have hsplit : ∀ g ∈ T, orb S (x g) r' * psum S (x g) m =
        c * orb S (x g) r + ∑ k ∈ univ.filter P, ∑ s : S, orb S (x g) (r' + Pi.single k (((s : ℤˣ) : ℤ) * m)) := by
      intro g hg
      rw [mul_comm, psum_mul_orb S h.mul (x g) (h.nz g hg), ← Finset.sum_filter_add_sum_filter_not univ P, add_comm]
      congr 1
      rw [Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun s _ =>
        heq (x g) k s (Finset.mem_filter.mp hk).2]
      rw [Finset.sum_congr rfl fun k _ => (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] :
        ∑ s : S, orb S (x g) r = Fintype.card S * orb S (x g) r), Finset.sum_const, nsmul_eq_mul]
      simp only [c]
      push_cast
      ring
    have hA := rep_psum h (ih r' hc') m
    rw [← hdeg] at hA
    have hB : (fun g => ∑ k ∈ univ.filter P, ∑ s : S, orb S (x g) (r' + Pi.single k (((s : ℤˣ) : ℤ) * m)))
        ∈ Rep T (V (deg r)) := by
      have := Submodule.sum_mem (Rep T (V (deg r))) fun k (hk : k ∈ univ.filter P) =>
        Submodule.sum_mem (Rep T (V (deg r))) fun s (_ : s ∈ (univ : Finset S)) =>
          hlow k (Finset.mem_filter.mp hk).2 s
      refine rep_congr this fun g _ => ?_
      simp only [Finset.sum_apply]
    refine rep_congr ((Rep T (V (deg r))).smul_mem c⁻¹ ((Rep T (V (deg r))).sub_mem hA hB)) fun g hg => ?_
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hsplit g hg]
    field_simp
    ring
end rep

end ArtinGaloisProofs.ClassFunctionDegree
