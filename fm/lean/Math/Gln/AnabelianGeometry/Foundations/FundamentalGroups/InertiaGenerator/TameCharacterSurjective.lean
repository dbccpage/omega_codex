import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.TameCharacterValues

namespace PadicSections
namespace G

open Polynomial

section
variable {k L T : Type} [Field k] [Field L] [Field T] [Algebra k L] [Algebra L T]
  (W : ValuationSubring T) (K : IntermediateField L T)

theorem exists_aut_uniformizer_quotient_congr [Normal L T] [FiniteDimensional L K] [IsGalois L K]
    (hk : ∀ c : k, algebraMap L T (algebraMap k L c) ∈ W)
    (hres : ∀ w ∈ K, w ∈ W → ∃ c : k, W.valuation (w - algebraMap L T (algebraMap k L c)) < 1)
    {π : T} (hπK : π ∈ K) (hπ0 : π ≠ 0)
    (hval : ∀ y ∈ K, y ≠ 0 → ∃ j : ℤ, W.valuation y = W.valuation π ^ j) {e : ℕ} {t : L}
    (hte : W.valuation (algebraMap L T t) = W.valuation π ^ e)
    (ht1 : W.valuation (algebraMap L T t) < 1)
    (hcard : Nat.card (valuationDecompositionGroup (F' := L) (W.comap (algebraMap K T))) = e)
    {N : ℕ} (hN : Nat.card (K ≃ₐ[L] K) = N) {ζN : k} (hζN : IsPrimitiveRoot ζN N)
    (hNk : (N : k) ≠ 0) {ζ : k} (hζ : IsPrimitiveRoot ζ e) :
    ∃ σ : T ≃ₐ[L] T, (∀ x ∈ K, σ x ∈ W ↔ x ∈ W) ∧
      W.valuation (σ π / π - algebraMap L T (algebraMap k L ζ)) < 1 := by
  classical
  set D := valuationDecompositionGroup (F' := L) (W.comap (algebraMap K T))
  have hsurj := AlgEquiv.restrictNormalHom_surjective (F := L) (K₁ := K) T
  let lift : (K ≃ₐ[L] K) → (T ≃ₐ[L] T) := Function.surjInv hsurj
  have hlift : ∀ τ, (lift τ).restrictNormal K = τ := fun τ => Function.surjInv_eq hsurj τ
  have hliftW : ∀ τ ∈ D, ∀ x ∈ K, lift τ x ∈ W ↔ x ∈ W := by
    intro τ hτ x hx
    have h1 := AlgEquiv.restrictNormal_commutes (lift τ) K ⟨x, hx⟩
    rw [hlift] at h1
    change _ = lift τ x at h1
    rw [← h1]
    exact hτ ⟨x, hx⟩
  have hmu : ∀ τ : D, ∃ c : k, c ^ e = 1 ∧
      W.valuation (lift τ π / π - algebraMap L T (algebraMap k L c)) < 1 := fun τ =>
    exists_rootOfUnity_congr_uniformizer_quotient W K hk hres hπK hπ0 hte ht1 (lift τ) (hliftW τ τ.2)
  let g : D → k := fun τ => (hmu τ).choose
  have hg : ∀ τ, g τ ^ e = 1 ∧
      W.valuation (lift τ π / π - algebraMap L T (algebraMap k L (g τ))) < 1 :=
    fun τ => (hmu τ).choose_spec
  have he0 : 0 < e := by rw [← hcard]; exact Nat.card_pos
  have hginj : Function.Injective g := by
    intro τ₁ τ₂ h12
    have hc0 : g τ₁ ≠ 0 := by
      intro h; have := (hg τ₁).1; rw [h, zero_pow he0.ne'] at this; exact zero_ne_one this
    have hζu := valuation_const_eq_one₅ ((algebraMap L T).comp (algebraMap k L)) W hk hc0
    have hagree := aut_eq_on_layer_of_tameCharacter_eq W K hk hres hπK hπ0 hval hN hζN hNk (lift τ₁) (lift τ₂)
      (hliftW _ τ₁.2) (hliftW _ τ₂.2) hζu (hg τ₁).2 (by rw [h12]; exact (hg τ₂).2)
    apply Subtype.ext
    apply AlgEquiv.ext
    intro y
    have e1 := AlgEquiv.restrictNormal_commutes (lift τ₁.1) K y
    have e2 := AlgEquiv.restrictNormal_commutes (lift τ₂.1) K y
    rw [hlift] at e1 e2
    exact (algebraMap K T).injective (e1.trans ((hagree y.1 y.2).trans e2.symm))
  haveI : Fintype D := Fintype.ofFinite D
  have himg : Finset.univ.image g ⊆ nthRootsFinset e (1 : k) := by
    intro x hx
    obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 hx
    exact (mem_nthRootsFinset he0 1).2 (hg τ).1
  have hcardimg : (Finset.univ.image g).card = e := by
    rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, ← Nat.card_eq_fintype_card, hcard]
  have heq := Finset.eq_of_subset_of_card_le himg (by rw [hζ.card_nthRootsFinset, hcardimg])
  have hζmem : ζ ∈ nthRootsFinset e (1 : k) := (mem_nthRootsFinset he0 1).2 hζ.pow_eq_one
  rw [← heq] at hζmem
  obtain ⟨τ, -, hτ⟩ := Finset.mem_image.1 hζmem
  exact ⟨lift τ, hliftW τ τ.2, hτ ▸ (hg τ).2⟩

end

end G
end PadicSections
