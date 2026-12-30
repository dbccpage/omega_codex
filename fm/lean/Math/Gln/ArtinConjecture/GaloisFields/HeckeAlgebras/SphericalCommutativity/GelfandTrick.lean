import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Group
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DoubleCosetLeftReps

variable {G : Type} [Group G]

def InDoubleCoset₂ (K : Subgroup G) (a y : G) : Prop := ∃ k ∈ K, ∃ k' ∈ K, y = k * a * k'

def IsDoubleCosetLeftReps (K : Subgroup G) (a : G) (R : Finset G) : Prop :=
  (∀ x ∈ R, InDoubleCoset₂ K a x) ∧ ∀ y, InDoubleCoset₂ K a y → ∃! x, x ∈ R ∧ x⁻¹ * y ∈ K

structure GelfandAntiInvolution (K : Subgroup G) (τ : G → G) : Prop where
  mul : ∀ a b, τ (a * b) = τ b * τ a
  inv : ∀ a, τ (τ a) = a
  memK : ∀ k ∈ K, τ k ∈ K
  cartanDecomposition₂ : ∀ z, ∃ k ∈ K, ∃ k' ∈ K, τ z = k * z * k'

variable {K : Subgroup G}

lemma inDoubleCoset_mul_left {a y k : G} (hk : k ∈ K) (h : InDoubleCoset₂ K a y) : InDoubleCoset₂ K a (k * y) := by
  obtain ⟨u, hu, u', hu', rfl⟩ := h
  exact ⟨k * u, K.mul_mem hk hu, u', hu', by group⟩

lemma inDoubleCoset_mul_right {a y k : G} (hk : k ∈ K) (h : InDoubleCoset₂ K a y) : InDoubleCoset₂ K a (y * k) := by
  obtain ⟨u, hu, u', hu', rfl⟩ := h
  exact ⟨u, hu, u' * k, K.mul_mem hu' hk, by group⟩

lemma IsDoubleCosetLeftReps.uniq {a : G} {R : Finset G} (hR : IsDoubleCosetLeftReps K a R) {x1 x2 : G} (h1 : x1 ∈ R) (h2 : x2 ∈ R)
    (h : x2⁻¹ * x1 ∈ K) : x2 = x1 :=
  (hR.2 x1 (hR.1 x1 h1)).unique ⟨h2, h⟩ ⟨h1, by rw [inv_mul_cancel]; exact K.one_mem⟩

lemma IsDoubleCosetLeftReps.ex {a : G} {R : Finset G} (hR : IsDoubleCosetLeftReps K a R) {y : G} (h : InDoubleCoset₂ K a y) : ∃ x ∈ R, x⁻¹ * y ∈ K := by
  obtain ⟨x, ⟨hx, hx'⟩, -⟩ := hR.2 y h
  exact ⟨x, hx, hx'⟩

section gel
variable {τ : G → G} (hτ : GelfandAntiInvolution K τ)
include hτ

lemma GelfandAntiInvolution.one : τ 1 = 1 := by
  have h := hτ.mul 1 1
  rw [mul_one] at h
  have : τ 1 * τ 1 = τ 1 * 1 := by rw [mul_one, ← h]
  exact (mul_left_cancel this)

lemma GelfandAntiInvolution.inv' (g : G) : τ g⁻¹ = (τ g)⁻¹ := by
  have h := hτ.mul g g⁻¹
  rw [mul_inv_cancel, hτ.one] at h
  exact (eq_inv_of_mul_eq_one_left h.symm)

lemma GelfandAntiInvolution.dc {a y : G} (h : InDoubleCoset₂ K a y) : InDoubleCoset₂ K a (τ y) := by
  obtain ⟨u, hu, u', hu', rfl⟩ := h
  obtain ⟨k, hk, k', hk', e⟩ := hτ.cartanDecomposition₂ a
  refine ⟨τ u' * k, K.mul_mem (hτ.memK _ hu') hk, k' * τ u, K.mul_mem hk' (hτ.memK _ hu), ?_⟩
  rw [hτ.mul, hτ.mul, e]; group

end gel

def cnt (K : Subgroup G) (R : Finset G) (b z : G) : ℕ := (R.filter fun x => InDoubleCoset₂ K b (x⁻¹ * z)).card

lemma card_fiber {b : G} {R S : Finset G} (hS : IsDoubleCosetLeftReps K b S) (z : G) :
    ((R ×ˢ S).filter fun p => ((p.1 * p.2 : G) : G ⧸ K) = (z : G ⧸ K)).card = cnt K R b z := by
  unfold cnt
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    rw [Finset.mem_filter]
    refine ⟨hp.1.1, ?_⟩
    have hq := QuotientGroup.eq.1 hp.2
    have e : p.1⁻¹ * z = p.2 * ((p.1 * p.2)⁻¹ * z) := by group
    rw [e]; exact inDoubleCoset_mul_right hq (hS.1 _ hp.1.2)
  · intro p hp p' hp' he
    rw [Finset.mem_filter, Finset.mem_product] at hp hp'
    have h1 := QuotientGroup.eq.1 hp.2
    have h2 := QuotientGroup.eq.1 hp'.2
    replace he : p.1 = p'.1 := he
    have h3 : p.2⁻¹ * p'.2 ∈ K := by
      have := K.mul_mem h1 (K.inv_mem h2)
      have e : p.2⁻¹ * p'.2 = (p.1 * p.2)⁻¹ * z * ((p'.1 * p'.2)⁻¹ * z)⁻¹ := by rw [he]; group
      rw [e]; exact this
    exact Prod.ext he (hS.uniq hp'.1.2 hp.1.2 h3)
  · intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨y, hy, hy'⟩ := hS.ex hx.2
    refine ⟨(x, y), ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hx.1, hy⟩, QuotientGroup.eq.2 ?_⟩
    have e : (x * y)⁻¹ * z = y⁻¹ * (x⁻¹ * z) := by group
    rw [e]; exact hy'

lemma cnt_tau_le {τ : G → G} (hτ : GelfandAntiInvolution K τ) {a b : G} {R S : Finset G} (hR : IsDoubleCosetLeftReps K a R) (hS : IsDoubleCosetLeftReps K b S)
    (z : G) : cnt K R b z ≤ cnt K S a (τ z) := by
  unfold cnt
  have hd : ∀ x ∈ R.filter (fun x => InDoubleCoset₂ K b (x⁻¹ * z)), InDoubleCoset₂ K b (τ z * (τ x)⁻¹) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have := hτ.dc hx.2
    rw [hτ.mul, hτ.inv'] at this
    exact this
  let f : G → G := fun x => if h : InDoubleCoset₂ K b (τ z * (τ x)⁻¹) then (hS.ex h).choose else 1
  have hf : ∀ x ∈ R.filter (fun x => InDoubleCoset₂ K b (x⁻¹ * z)), f x ∈ S ∧ (f x)⁻¹ * (τ z * (τ x)⁻¹) ∈ K := by
    intro x hx
    simp only [f, dif_pos (hd x hx)]
    exact (hS.ex (hd x hx)).choose_spec
  apply Finset.card_le_card_of_injOn f
  · intro x hx
    rw [Finset.mem_coe] at hx ⊢
    have h := hf x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨h.1, ?_⟩
    have e : (f x)⁻¹ * τ z = ((f x)⁻¹ * (τ z * (τ x)⁻¹)) * τ x := by group
    rw [e]
    have hx' := hτ.dc (hR.1 x hx.1)
    exact inDoubleCoset_mul_left h.2 hx'
  · intro x1 h1 x2 h2 he
    have k1 := (hf x1 h1).2
    have k2 := (hf x2 h2).2
    rw [Finset.mem_coe] at h1 h2
    have hk : τ (x2⁻¹ * x1) ∈ K := by
      rw [hτ.mul, hτ.inv']
      have := K.mul_mem (K.inv_mem k1) k2
      have e : τ x1 * (τ x2)⁻¹ = ((f x1)⁻¹ * (τ z * (τ x1)⁻¹))⁻¹ * ((f x2)⁻¹ * (τ z * (τ x2)⁻¹)) := by
        rw [he]; group
      rw [e]; exact this
    have hk' := hτ.memK _ hk
    rw [hτ.inv] at hk'
    exact hR.uniq (Finset.mem_filter.1 h1).1 (Finset.mem_filter.1 h2).1 hk' |>.symm

lemma cnt_left_le {a b : G} {S : Finset G} (hS : IsDoubleCosetLeftReps K b S) {k : G} (hk : k ∈ K) (z : G) :
    cnt K S a (k * z) ≤ cnt K S a z := by
  unfold cnt
  have hd : ∀ y ∈ S, InDoubleCoset₂ K b (k⁻¹ * y) := fun y hy => inDoubleCoset_mul_left (K.inv_mem hk) (hS.1 y hy)
  let f : G → G := fun y => if h : InDoubleCoset₂ K b (k⁻¹ * y) then (hS.ex h).choose else 1
  have hf : ∀ y ∈ S, f y ∈ S ∧ (f y)⁻¹ * (k⁻¹ * y) ∈ K := by
    intro y hy
    simp only [f, dif_pos (hd y hy)]
    exact (hS.ex (hd y hy)).choose_spec
  apply Finset.card_le_card_of_injOn f
  · intro y hy
    rw [Finset.mem_coe] at hy ⊢
    rw [Finset.mem_filter] at hy ⊢
    have h := hf y hy.1
    refine ⟨h.1, ?_⟩
    have e : (f y)⁻¹ * z = ((f y)⁻¹ * (k⁻¹ * y)) * (y⁻¹ * (k * z)) := by group
    rw [e]; exact inDoubleCoset_mul_left h.2 hy.2
  · intro y1 h1 y2 h2 he
    rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
    have k1 := (hf y1 h1.1).2
    have k2 := (hf y2 h2.1).2
    have hk' : y2⁻¹ * y1 ∈ K := by
      have := K.mul_mem (K.inv_mem k2) k1
      have e : y2⁻¹ * y1 = ((f y2)⁻¹ * (k⁻¹ * y2))⁻¹ * ((f y1)⁻¹ * (k⁻¹ * y1)) := by rw [he]; group
      rw [e]; exact this
    exact (hS.uniq h1.1 h2.1 hk').symm

lemma cnt_right {a : G} {S : Finset G} {k : G} (hk : k ∈ K) (z : G) : cnt K S a (z * k) = cnt K S a z := by
  unfold cnt
  congr 1
  refine Finset.filter_congr fun y _ => ⟨fun h => ?_, fun h => ?_⟩
  · have := inDoubleCoset_mul_right (K.inv_mem hk) h
    rwa [mul_assoc, mul_assoc, mul_inv_cancel, mul_one] at this
  · have := inDoubleCoset_mul_right hk h
    rwa [mul_assoc] at this

lemma cnt_symm {τ : G → G} (hτ : GelfandAntiInvolution K τ) {a b : G} {R S : Finset G} (hR : IsDoubleCosetLeftReps K a R) (hS : IsDoubleCosetLeftReps K b S)
    (z : G) : cnt K R b z = cnt K S a z := by
  have hinv : ∀ w : G, cnt K S a (τ w) = cnt K S a w := by
    intro w
    obtain ⟨k, hk, k', hk', e⟩ := hτ.cartanDecomposition₂ w
    rw [e, cnt_right hk']
    refine le_antisymm (cnt_left_le hS hk _) ?_
    have := cnt_left_le (a := a) hS (K.inv_mem hk) (k * w)
    rwa [← mul_assoc, inv_mul_cancel, one_mul] at this
  have hinv' : ∀ w : G, cnt K R b (τ w) = cnt K R b w := by
    intro w
    obtain ⟨k, hk, k', hk', e⟩ := hτ.cartanDecomposition₂ w
    rw [e, cnt_right hk']
    refine le_antisymm (cnt_left_le hR hk _) ?_
    have := cnt_left_le (a := b) hR (K.inv_mem hk) (k * w)
    rwa [← mul_assoc, inv_mul_cancel, one_mul] at this
  refine le_antisymm ?_ ?_
  · rw [← hinv z]; exact cnt_tau_le hτ hR hS z
  · rw [← hinv' z]; exact cnt_tau_le hτ hS hR z

theorem hecke_comm {τ : G → G} (hτ : GelfandAntiInvolution K τ) {a b : G} {R S : Finset G} (hR : IsDoubleCosetLeftReps K a R) (hS : IsDoubleCosetLeftReps K b S)
    {M : Type} [AddCommMonoid M] (Φ : G → M) (hΦ : ∀ h, ∀ k ∈ K, Φ (h * k) = Φ h) :
    ∑ x ∈ R, ∑ y ∈ S, Φ (x * y) = ∑ y ∈ S, ∑ x ∈ R, Φ (y * x) := by
  let Φb : G ⧸ K → M := fun q => Φ q.out
  have hb : ∀ g : G, Φb (g : G ⧸ K) = Φ g := by
    intro g
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul K g
    simp only [Φb, e, hΦ g h h.2]
  let m : G × G → G ⧸ K := fun p => ((p.1 * p.2 : G) : G ⧸ K)
  let T := (R ×ˢ S).image m ∪ (S ×ˢ R).image m
  have key : ∀ (P : Finset (G × G)), P.image m ⊆ T → ∑ p ∈ P, Φ (p.1 * p.2) =
      ∑ q ∈ T, (P.filter fun p => m p = q).card • Φb q := by
    intro P hP
    rw [← Finset.sum_fiberwise_of_maps_to (s := P) (t := T) (g := m)
      (fun p hp => hP (Finset.mem_image_of_mem m hp))]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.sum_const]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_filter] at hp
    rw [← hp.2, hb]
  rw [← Finset.sum_product' (f := fun x y => Φ (x * y)), ← Finset.sum_product' (f := fun y x => Φ (y * x))]
  rw [key _ Finset.subset_union_left, key _ Finset.subset_union_right]
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 1
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
  rw [card_fiber hS z, card_fiber hR z]
  exact cnt_symm hτ hR hS z

end ArtinGaloisProofs.DoubleCosetLeftReps
