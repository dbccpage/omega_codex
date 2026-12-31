import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalCommutativity.GelfandTrick
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LeviSphericalCartan
open ArtinGaloisProofs.DoubleCosetLeftReps

variable {G : Type} [Group G] {K : Subgroup G}

structure Anti (K : Subgroup G) (τ : G → G) : Prop where
  mul : ∀ a b, τ (a * b) = τ b * τ a
  inv : ∀ a, τ (τ a) = a
  memK : ∀ k ∈ K, τ k ∈ K

def ImageMemDoubleCoset (K : Subgroup G) (τ : G → G) (z : G) : Prop := ∃ k ∈ K, ∃ k' ∈ K, τ z = k * z * k'

section anti
variable {τ : G → G} (hτ : Anti K τ)
include hτ

lemma Anti.one : τ 1 = 1 := by
  have h := hτ.mul 1 1
  rw [mul_one] at h
  have : τ 1 * τ 1 = τ 1 * 1 := by rw [mul_one, ← h]
  exact (mul_left_cancel this)

lemma Anti.inv' (g : G) : τ g⁻¹ = (τ g)⁻¹ := by
  have h := hτ.mul g g⁻¹
  rw [mul_inv_cancel, hτ.one] at h
  exact (eq_inv_of_mul_eq_one_left h.symm)

lemma Anti.dc {a y : G} (ha : ImageMemDoubleCoset K τ a) (h : InDoubleCoset₂ K a y) : InDoubleCoset₂ K a (τ y) := by
  obtain ⟨u, hu, u', hu', rfl⟩ := h
  obtain ⟨k, hk, k', hk', e⟩ := ha
  refine ⟨τ u' * k, K.mul_mem (hτ.memK _ hu') hk, k' * τ u, K.mul_mem hk' (hτ.memK _ hu), ?_⟩
  rw [hτ.mul, hτ.mul, e]; group

end anti

lemma cnt_tau_le' {τ : G → G} (hτ : Anti K τ) {a b : G} (ha : ImageMemDoubleCoset K τ a) (hb : ImageMemDoubleCoset K τ b)
    {R S : Finset G} (hR : IsDoubleCosetLeftReps K a R) (hS : IsDoubleCosetLeftReps K b S)
    (z : G) : cnt K R b z ≤ cnt K S a (τ z) := by
  unfold cnt
  have hd : ∀ x ∈ R.filter (fun x => InDoubleCoset₂ K b (x⁻¹ * z)), InDoubleCoset₂ K b (τ z * (τ x)⁻¹) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have := hτ.dc hb hx.2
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
    have hx' := hτ.dc ha (hR.1 x hx.1)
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

lemma cnt_symm' {τ : G → G} (hτ : Anti K τ) {a b z : G} (ha : ImageMemDoubleCoset K τ a) (hb : ImageMemDoubleCoset K τ b)
    (hz : ImageMemDoubleCoset K τ z) {R S : Finset G} (hR : IsDoubleCosetLeftReps K a R) (hS : IsDoubleCosetLeftReps K b S) :
    cnt K R b z = cnt K S a z := by
  obtain ⟨k, hk, k', hk', e⟩ := hz
  have hinv : cnt K S a (τ z) = cnt K S a z := by
    rw [e, cnt_right hk']
    refine le_antisymm (cnt_left_le hS hk _) ?_
    have := cnt_left_le (a := a) hS (K.inv_mem hk) (k * z)
    rwa [← mul_assoc, inv_mul_cancel, one_mul] at this
  have hinv' : cnt K R b (τ z) = cnt K R b z := by
    rw [e, cnt_right hk']
    refine le_antisymm (cnt_left_le hR hk _) ?_
    have := cnt_left_le (a := b) hR (K.inv_mem hk) (k * z)
    rwa [← mul_assoc, inv_mul_cancel, one_mul] at this
  refine le_antisymm ?_ ?_
  · rw [← hinv]; exact cnt_tau_le' hτ ha hb hR hS z
  · rw [← hinv']; exact cnt_tau_le' hτ hb ha hS hR z

lemma card_pairs {b : G} {R S : Finset G} (hS : IsDoubleCosetLeftReps K b S) (z : G) :
    ((R ×ˢ S).filter fun q => q.2⁻¹ * q.1⁻¹ * z ∈ K).card = cnt K R b z := by
  rw [← card_fiber hS z]
  congr 1
  refine Finset.filter_congr fun p _ => ?_
  rw [QuotientGroup.eq, mul_inv_rev]

end ArtinGaloisProofs.LeviSphericalCartan
