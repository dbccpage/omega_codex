import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open Submodule Module

theorem mul_first_le_of_concave_seq (e : ℕ → ℤ) (h0 : e 0 = 0) (hc : ∀ i : ℕ, e (i + 2) - e (i + 1) ≤ e (i + 1) - e i) (p : ℕ)
    (hp : 2 ≤ p) (h : p * e p ≤ e (p ^ 2)) : p * e 1 ≤ e p := by
  have ha : Antitone fun i : ℕ => e (i + 1) - e i := antitone_nat_of_succ_le hc
  have hA : ∀ n : ℕ, e (p + n) ≤ e p + n * (e (p + 1) - e p) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : e (p + n + 1) - e (p + n) ≤ e (p + 1) - e p := ha (Nat.le_add_right p n)
      rw [← add_assoc]
      push_cast
      linarith
  have hB : ∀ n : ℕ, n < p → e 1 + n * (e (p + 1) - e p) ≤ e (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      have h1 : e (p + 1) - e p ≤ e (n + 1 + 1) - e (n + 1) := ha hn.le
      have h2 := ih (by omega)
      push_cast
      linarith
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, p = m + 1 := ⟨p - 1, by omega⟩
  have h1 := hA ((m + 1) * m)
  have h2 := hB m (by omega)
  rw [show m + 1 + (m + 1) * m = (m + 1) ^ 2 by ring] at h1
  have hm : (0 : ℤ) < m := by exact_mod_cast (by omega : 0 < m)
  generalize e (m + 1 + 1) - e (m + 1) = d at h1 h2
  push_cast at h h1 h2 ⊢
  have h3 : e (m + 1) ≤ (m + 1) * d := le_of_mul_le_mul_left (by linarith) hm
  have h4 : e 1 ≤ d := by linarith
  have h5 := mul_le_mul_of_nonneg_left h4 hm.le
  linarith

theorem finrank_quotient_sub_le_of_filtration {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (T : V →ₗ[k] V) (X0 X1 X2 : Submodule k V) (h01 : X1 ≤ X0) (h12 : X2 ≤ X1) (hT : X1.map T ≤ X2)
    (hs : X1 ≤ X2 ⊔ X0.map T) :
    (finrank k (V ⧸ X2) : ℤ) - finrank k (V ⧸ X1) ≤ (finrank k (V ⧸ X1) : ℤ) - finrank k (V ⧸ X0) := by
  have a0 := X0.finrank_quotient_add_finrank
  have a1 := X1.finrank_quotient_add_finrank
  have a2 := X2.finrank_quotient_add_finrank
  have b0 := (X2.mkQ ∘ₗ T ∘ₗ X0.subtype).finrank_range_add_finrank_ker
  have b1 := (X2.mkQ ∘ₗ X1.subtype).finrank_range_add_finrank_ker
  have c0 : finrank k X1 ≤ finrank k (LinearMap.ker (X2.mkQ ∘ₗ T ∘ₗ X0.subtype)) := by
    rw [← (comapSubtypeEquivOfLe h01).finrank_eq]
    refine finrank_mono fun x hx => ?_
    rw [LinearMap.mem_ker]
    exact (Submodule.Quotient.mk_eq_zero X2).2 (hT (mem_map_of_mem hx))
  have c1 : finrank k (LinearMap.ker (X2.mkQ ∘ₗ X1.subtype)) = finrank k X2 := by
    rw [LinearMap.ker_comp, ker_mkQ, (comapSubtypeEquivOfLe h12).finrank_eq]
  have c2 : finrank k (LinearMap.range (X2.mkQ ∘ₗ X1.subtype)) ≤
      finrank k (LinearMap.range (X2.mkQ ∘ₗ T ∘ₗ X0.subtype)) := by
    refine finrank_mono ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy, _, ⟨z, hz, rfl⟩, hx⟩ := mem_sup.1 (hs x.2)
    refine ⟨⟨z, hz⟩, ?_⟩
    change X2.mkQ (T z) = X2.mkQ x
    have h0 : X2.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero X2).2 hy
    rw [← hx, map_add, h0, zero_add]
  omega

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G]

theorem zmod_sq_prime_dvd_iff_castHom_eq_zero (y : ZMod (p ^ 2)) :
    (p : ZMod (p ^ 2)) ∣ y ↔ ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) y = 0 := by
  haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
  constructor
  · rintro ⟨c, rfl⟩
    rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  · intro h
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective y
    rw [map_natCast, ZMod.natCast_eq_zero_iff] at h
    exact Nat.cast_dvd_cast h

theorem relIndex_eq_prime_of_surjective_zmod_sq {B B' : Subgroup G} (lam : B →* Multiplicative (ZMod (p ^ 2))) (hs : Function.Surjective lam)
    (h : ∀ y : B, (y : G) ∈ B' ↔ (p : ZMod (p ^ 2)) ∣ (lam y).toAdd) : B'.relIndex B = p := by
  let c : Multiplicative (ZMod (p ^ 2)) →* Multiplicative (ZMod p) :=
    AddMonoidHom.toMultiplicative (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)).toAddMonoidHom
  have hc : Function.Surjective c := ZMod.castHom_surjective (dvd_pow_self p two_ne_zero)
  have e : B'.subgroupOf B = (c.comp lam).ker := by
    ext y
    rw [Subgroup.mem_subgroupOf, h, zmod_sq_prime_dvd_iff_castHom_eq_zero]
    rfl
  have hcs : Function.Surjective (c.comp lam) := hc.comp hs
  rw [Subgroup.relIndex, e, Subgroup.index_ker, MonoidHom.range_eq_top.2 hcs, Subgroup.card_top]
  exact Nat.card_zmod p

theorem relIndex_ker_eq_sq_of_surjective_zmod_sq {B : Subgroup G} (lam : B →* Multiplicative (ZMod (p ^ 2))) (hs : Function.Surjective lam) :
    (lam.ker.map B.subtype).relIndex B = p ^ 2 := by
  have e : (lam.ker.map B.subtype).subgroupOf B = lam.ker :=
    Subgroup.comap_map_eq_self_of_injective B.subtype_injective _
  rw [Subgroup.relIndex, e, Subgroup.index_ker, MonoidHom.range_eq_top.2 hs, Subgroup.card_top]
  exact Nat.card_zmod _

end AbsoluteGrothendieck.SurfaceGroupFreeCover
