import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.Existence
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.TopologicalGeneration
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

namespace PadicSections
namespace G

open PadicSections.B

section
variable {k L T : Type} [Field k] [Field L] [Field T] [Algebra k L] [Algebra L T] [IsGalois L T]

def canonicalCongruences (W : ValuationSubring T) (l : ℕ) (z : ℕ → k) (si : T ≃ₐ[L] T) : Prop :=
  si ∈ valuationDecompositionGroup (F' := L) W ∧ ∀ V : HPlace k L, W.comap (algebraMap L T) = V.1 → ∀ t : L,
    IsUnif V t → ∀ (a : ℕ) (m : ℤ) (y : T), y ≠ 0 →
      W.valuation (y ^ (l ^ a) * algebraMap L T t ^ (-m)) = 1 →
      W.valuation (si y / y - algebraMap L T (algebraMap k L (z a)) ^ m) < 1

theorem valuationSubring_comap_ne_top₂ (W : ValuationSubring T) (hW : W ≠ ⊤) :
    W.comap (algebraMap L T) ≠ ⊤ := by
  intro h
  apply hW
  refine eq_top_iff.2 fun x _ => ?_
  have hsub : ∀ a : L, algebraMap L T a ∈ W := fun a => by
    have : a ∈ W.comap (algebraMap L T) := by rw [h]; exact ValuationSubring.mem_top a
    exact ValuationSubring.mem_comap.1 this
  obtain ⟨p, hm, hp⟩ := Algebra.IsIntegral.isIntegral (R := L) x
  let φ : L →+* W := (algebraMap L T).codRestrict W hsub
  have hc : (algebraMap W T).comp φ = algebraMap L T := by ext a; rfl
  have hx : IsIntegral W x := ⟨p.map φ, hm.map φ, by rw [Polynomial.eval₂_map, hc]; exact hp⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hx
  exact y.2

theorem existsUnique_canonical_decomposition_generator [IsAlgClosed k] (hL : IsFunField k L) {l : ℕ} (hl : l.Prime)
    (hlk : (l : k) ≠ 0)
    (hN : ∀ N : Subgroup (T ≃ₐ[L] T), N.Normal → IsOpen (N : Set (T ≃ₐ[L] T)) →
      ∃ a : ℕ, N.index = l ^ a)
    [CompactSpace (T ≃ₐ[L] T)] {z : ℕ → k}
    (hz : ∀ a : ℕ, IsPrimitiveRoot (z a) (l ^ a) ∧ z (a + 1) ^ l = z a)
    (W : ValuationSubring T) (hW : W ≠ ⊤) (hk : ∀ c : k, algebraMap L T (algebraMap k L c) ∈ W) :
    (∃! si : T ≃ₐ[L] T, canonicalCongruences W l z si) ∧ ∀ si : T ≃ₐ[L] T, canonicalCongruences W l z si →
      valuationDecompositionGroup (F' := L) W = (Subgroup.zpowers si).topologicalClosure := by
  let V₀ : HPlace k L := ⟨W.comap (algebraMap L T), fun c => ValuationSubring.mem_comap.2 (hk c),
    valuationSubring_comap_ne_top₂ W hW⟩
  have hV₀ : W.comap (algebraMap L T) = V₀.1 := rfl
  obtain ⟨t₀, ht₀⟩ := (PadicSections.V.CBaseT_base k L hL).2.1 V₀
  have hvt : ∀ V : HPlace k L, W.comap (algebraMap L T) = V.1 → ∀ t : L, IsUnif V t →
      W.valuation (algebraMap L T t) = W.valuation (algebraMap L T t₀) := by
    intro V hV t ht
    have hVV : V = V₀ := Subtype.ext hV.symm
    subst hVV
    have e := comap_valuation_isEquiv (algebraMap L T) W
    have h1 : V₀.1.valuation t ≤ V₀.1.valuation t₀ := ht₀.2 t ht.1
    have h2 : V₀.1.valuation t₀ ≤ V₀.1.valuation t := ht.2 t₀ ht₀.1
    exact le_antisymm ((e t t₀).1 h1) ((e t₀ t).1 h2)
  have hto : ∀ si, canonicalCongruences W l z si → canonicalCongruencesAt W l z t₀ si := fun si h =>
    ⟨h.1, fun y a m hy0 hadm => h.2 V₀ hV₀ t₀ ht₀ a m y hy0 hadm⟩
  have hfrom : ∀ si, canonicalCongruencesAt W l z t₀ si → canonicalCongruences W l z si := fun si h =>
    ⟨h.1, fun V hV t ht a m y hy0 hadm => h.2 y a m hy0 (by
      rw [map_mul, map_zpow₀, ← hvt V hV t ht, ← map_zpow₀, ← map_mul]; exact hadm)⟩
  obtain ⟨si, hsi⟩ := exists_canonicalCongruencesAt hL hl hlk hN hz W hW hk V₀ hV₀ ht₀
  refine ⟨⟨si, hfrom si hsi, fun s hs => ?_⟩, fun s hs => ?_⟩
  · exact canonicalCongruencesAt_unique hL hl hlk hN hz W hW hk V₀ hV₀ ht₀ s si (hto s hs) hsi
  · exact valuationDecompositionGroup_topologically_generated hL hl hlk hN hz W hW hk V₀ hV₀ ht₀ s (hto s hs)

end

end G
end PadicSections
