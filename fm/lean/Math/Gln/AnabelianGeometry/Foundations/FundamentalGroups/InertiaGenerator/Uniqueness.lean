import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.FiniteGaloisLayers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.TameCharacterSurjective
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.CanonicalCongruences
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.TransportToOverfield

namespace PadicSections
namespace G

open PadicSections.B

section
variable {k L T : Type} [Field k] [Field L] [Field T] [Algebra k L] [Algebra L T] [IsGalois L T]

def canonicalCongruencesAt (W : ValuationSubring T) (l : ℕ) (z : ℕ → k) (t : L) (σ : T ≃ₐ[L] T) : Prop :=
  (∀ x, σ x ∈ W ↔ x ∈ W) ∧ ∀ (y : T) (a : ℕ) (m : ℤ), y ≠ 0 →
    W.valuation (y ^ (l ^ a) * algebraMap L T t ^ (-m)) = 1 →
    W.valuation (σ y / y - algebraMap L T (algebraMap k L (z a)) ^ m) < 1

theorem valuation_uniformizer_lt_one (W : ValuationSubring T) (V : HPlace k L) (hV : W.comap (algebraMap L T) = V.1)
    {t : L} (ht : IsUnif V t) : W.valuation (algebraMap L T t) < 1 := by
  have h := ht.1
  rw [← ValuationSubring.mem_nonunits_iff] at h
  rw [← hV, ValuationSubring.mem_nonunits_iff, comap_valuation_lt_one_iff₁₆] at h
  exact h

theorem exists_uniformizer_on_layer [IsAlgClosed k] (hL : IsFunField k L) {l : ℕ} (hl : l.Prime)
    (hN : ∀ N : Subgroup (T ≃ₐ[L] T), N.Normal → IsOpen (N : Set (T ≃ₐ[L] T)) →
      ∃ a : ℕ, N.index = l ^ a)
    (W : ValuationSubring T) (hW : W ≠ ⊤) (hk : ∀ c : k, algebraMap L T (algebraMap k L c) ∈ W)
    (V : HPlace k L) (hV : W.comap (algebraMap L T) = V.1) {t : L} (ht : IsUnif V t)
    (K : IntermediateField L T) [FiniteDimensional L K] [IsGalois L K] :
    ∃ (π : T) (b c : ℕ), π ∈ K ∧ π ≠ 0 ∧ W.valuation π < 1 ∧
      (∀ y ∈ K, y ≠ 0 → ∃ j : ℤ, W.valuation y = W.valuation π ^ j) ∧
      W.valuation (algebraMap L T t) = W.valuation π ^ (l ^ b) ∧
      (∀ w ∈ K, w ∈ W → ∃ c : k, W.valuation (w - algebraMap L T (algebraMap k L c)) < 1) ∧
      Nat.card (valuationDecompositionGroup (F' := L) (W.comap (algebraMap K T))) = l ^ b ∧
      Nat.card (K ≃ₐ[L] K) = l ^ c := by
  obtain ⟨π, hπK, hπ0, hπ1, hval, hte, hres⟩ := exists_uniformizer_layer_in_overfield hL W hW hk V hV ht K
  obtain ⟨c, hc⟩ := exists_card_aut_layer_eq_pow l hl hN K
  have hdvd : Nat.card (valuationDecompositionGroup (F' := L) (W.comap (algebraMap K T))) ∣ l ^ c := by
    rw [← hc]; exact Subgroup.card_subgroup_dvd_card _
  obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow hl).1 hdvd
  refine ⟨π, b, c, hπK, hπ0, hπ1, hval, ?_, hres, hb, hc⟩
  rw [hte, hb]

theorem valuation_pow_mul_zpow_neg_one_eq_one {W : ValuationSubring T} {π : T} (hπ0 : π ≠ 0) {l b : ℕ} {t : L}
    (hte : W.valuation (algebraMap L T t) = W.valuation π ^ (l ^ b)) :
    W.valuation (π ^ (l ^ b) * algebraMap L T t ^ (-(1 : ℤ))) = 1 := by
  have hvπ : W.valuation π ≠ 0 := (Valuation.ne_zero_iff _).2 hπ0
  rw [map_mul, map_pow, map_zpow₀, hte, zpow_neg, zpow_one, mul_inv_cancel₀ (pow_ne_zero _ hvπ)]

theorem canonicalCongruencesAt_unique [IsAlgClosed k] (hL : IsFunField k L) {l : ℕ} (hl : l.Prime) (hlk : (l : k) ≠ 0)
    (hN : ∀ N : Subgroup (T ≃ₐ[L] T), N.Normal → IsOpen (N : Set (T ≃ₐ[L] T)) →
      ∃ a : ℕ, N.index = l ^ a)
    {z : ℕ → k} (hz : ∀ a : ℕ, IsPrimitiveRoot (z a) (l ^ a) ∧ z (a + 1) ^ l = z a)
    (W : ValuationSubring T) (hW : W ≠ ⊤) (hk : ∀ c : k, algebraMap L T (algebraMap k L c) ∈ W)
    (V : HPlace k L) (hV : W.comap (algebraMap L T) = V.1) {t : L} (ht : IsUnif V t)
    (σ σ' : T ≃ₐ[L] T) (hσ : canonicalCongruencesAt W l z t σ) (hσ' : canonicalCongruencesAt W l z t σ') : σ = σ' := by
  apply algEquiv_ext_of_finite_galois_layers
  intro K hK1 hK2
  obtain ⟨π, b, c, hπK, hπ0, hπ1, hval, hte, hres, -, hc⟩ :=
    exists_uniformizer_on_layer hL hl hN W hW hk V hV ht K
  have hζ1 : W.valuation (algebraMap L T (algebraMap k L (z b))) = 1 :=
    valuation_const_eq_one₅ ((algebraMap L T).comp (algebraMap k L)) W hk (compatibleRoots_ne_zero hl.pos hz b)
  have h1 := hσ.2 π b 1 hπ0 (valuation_pow_mul_zpow_neg_one_eq_one hπ0 hte)
  have h2 := hσ'.2 π b 1 hπ0 (valuation_pow_mul_zpow_neg_one_eq_one hπ0 hte)
  rw [zpow_one] at h1 h2
  exact aut_eq_on_layer_of_tameCharacter_eq W K hk hres hπK hπ0 hval hc (hz c).1 (by push_cast; exact pow_ne_zero _ hlk)
    σ σ' (fun x _ => hσ.1 x) (fun x _ => hσ'.1 x) hζ1 h1 h2

end

end G
end PadicSections
