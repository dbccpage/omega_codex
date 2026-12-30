import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FiniteExtension.CharpolyPower
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.UnitRootPart

noncomputable section

namespace PadicSections
namespace G
namespace RootsOfUnityModPrimePower

open Polynomial Matrix CharpolyRootsOfUnityProduct CharpolyOfMatrixPower HR

theorem roots_field {K : Type} [Field K] {ζ : K} {k : ℕ} (hk : 0 < k) (h : IsPrimitiveRoot ζ k) :
    ∏ i ∈ Finset.range k, (1 - C (ζ ^ i) * X) = 1 - X ^ k := by
  have e : (X ^ k - C (1 : K)) = ∏ i ∈ Finset.range k, (X - C (ζ ^ i * 1)) := by
    rw [(X_pow_sub_C_splits_of_isPrimitiveRoot h (one_pow k)).eq_prod_roots_of_monic
      (monic_X_pow_sub_C _ hk.ne'), ← nthRoots, h.nthRoots_eq (one_pow k), Multiset.map_map]
    rfl
  simp only [mul_one] at e
  have r := reflect_prod ((Multiset.range k).map fun i => ζ ^ i)
  rw [Multiset.card_map, Multiset.card_range, Multiset.map_map, Multiset.map_map] at r
  have e' : ((Multiset.range k).map ((fun b => X - C b) ∘ fun i => ζ ^ i)).prod = X ^ k - C 1 := by
    rw [e, Finset.prod_eq_multiset_prod, Finset.range_val]; rfl
  rw [e', reflect_sub, reflect_monomial, revAt_le le_rfl, Nat.sub_self, reflect_C] at r
  rw [Finset.prod_eq_multiset_prod, Finset.range_val]
  simp only [Function.comp_def] at r
  rw [← r]
  simp

theorem roots_map {S R : Type} [CommRing S] [CommRing R] (f : S →+* R) {ζ : S} {k : ℕ}
    (h : ∏ i ∈ Finset.range k, (1 - C (ζ ^ i) * X) = 1 - X ^ k) :
    ∏ i ∈ Finset.range k, (1 - C (f ζ ^ i) * X) = 1 - X ^ k := by
  have := congrArg (Polynomial.map f) h
  simpa [Polynomial.map_prod] using this

theorem roots_comap {S R : Type} [CommRing S] [CommRing R] (f : S →+* R) (hf : Function.Injective f)
    {ζ : S} {k : ℕ} (h : ∏ i ∈ Finset.range k, (1 - C (f ζ ^ i) * X) = 1 - X ^ k) :
    ∏ i ∈ Finset.range k, (1 - C (ζ ^ i) * X) = 1 - X ^ k := by
  apply Polynomial.map_injective f hf
  simpa [Polynomial.map_prod] using h

theorem exists_prim (k : ℕ) (hk : 0 < k) : ∃ ζ : Qb, IsPrimitiveRoot ζ k := by
  have : NeZero (k : Qb) := ⟨by exact_mod_cast hk.ne'⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (cyclotomic k Qb) (degree_cyclotomic_pos k Qb hk).ne'
  exact ⟨z, isRoot_cyclotomic_iff.1 hz⟩

theorem mem_of_pow_eq_one (PP : ValuationSubring Qb) {x : Qb} {k : ℕ} (hk : 0 < k) (h : x ^ k = 1) :
    x ∈ PP := by
  have h1 : PP.valuation (x ^ k) ≤ 1 := by rw [h, map_one]
  rw [map_pow] at h1
  rw [← PP.valuation_le_one_iff]
  exact (pow_le_one_iff_of_nonneg zero_le hk.ne').1 h1

theorem roots_quot (PP : ValuationSubring Qb) (p c k : ℕ) (hk : 0 < k) :
    ∃ ζ : PP ⧸ Ideal.span {((p : PP) ^ c)},
      ∏ i ∈ Finset.range k, (1 - C (ζ ^ i) * X) = 1 - X ^ k := by
  obtain ⟨z, hz⟩ := exists_prim k hk
  have hm : z ∈ PP := mem_of_pow_eq_one PP hk hz.pow_eq_one
  refine ⟨Ideal.Quotient.mk _ ⟨z, hm⟩, roots_map _ (roots_comap PP.subtype Subtype.val_injective ?_)⟩
  exact roots_field hk hz

theorem nontriv (PP : ValuationSubring Qb) (p c : ℕ) (hp : PP.valuation (p : Qb) < 1) (hc : 1 ≤ c) :
    Nontrivial (PP ⧸ Ideal.span {((p : PP) ^ c)}) := by
  apply Ideal.Quotient.nontrivial_iff.2
  intro htop
  have hmem : ((p : PP) ^ c) ∈ IsLocalRing.maximalIdeal PP := by
    apply Ideal.pow_mem_of_mem _ _ _ (by omega)
    rw [ValuationSubring.valuation_lt_one_iff]
    simpa using hp
  rw [Ideal.span_singleton_eq_top] at htop
  exact (IsLocalRing.mem_maximalIdeal _).1 hmem htop

end RootsOfUnityModPrimePower
end G
end PadicSections
