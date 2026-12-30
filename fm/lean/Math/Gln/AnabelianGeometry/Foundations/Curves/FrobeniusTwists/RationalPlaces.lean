import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwists.RationalValuations
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwists.Statements

namespace PadicSections
namespace G
namespace RatFuncPlaceAction

open Polynomial RatFuncLocalRingPlace RatFuncPlaceValuation B

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem mem_push (s : ConstantPreservingAut₃ k K) (V : HPlace k K) (x : K) :
    x ∈ (HPlace.push s V).1 ↔ s.σ.symm x ∈ V.1 := Iff.rfl

theorem inMaximalIdeal_push_iff (s : ConstantPreservingAut₃ k K) (V : HPlace k K) (x : K) :
    inM (HPlace.push s V).1 x ↔ inM V.1 (s.σ.symm x) := by
  unfold inM
  rw [mem_push, mem_push, map_inv₀, _root_.map_ne_zero]

theorem gen_of_top {u : K} (h : IntermediateField.adjoin k {u} = ⊤) (f : K) :
    ∃ g h : k[X], f = aeval u g / aeval u h := by
  have hf : f ∈ IntermediateField.adjoin k {u} := by rw [h]; exact IntermediateField.mem_top
  exact (IntermediateField.mem_adjoin_simple_iff (F := k) (α := u) f).1 hf

theorem top_inv {t : K} (h : IntermediateField.adjoin k {t} = ⊤) :
    IntermediateField.adjoin k {t⁻¹} = ⊤ := by
  rw [eq_top_iff, ← h, IntermediateField.adjoin_simple_le_iff]
  have := inv_mem (IntermediateField.mem_adjoin_simple_self k t⁻¹)
  simpa using this

theorem inv_tr {t : K} (ht : Transcendental k t) : Transcendental k t⁻¹ :=
  fun h => ht (IsAlgebraic.inv_iff.1 h)

section
variable {t : K} (ht : Transcendental k t) (hg : ∀ f : K, ∃ g h : k[X], f = aeval t g / aeval t h)
  (hg' : ∀ f : K, ∃ g h : k[X], f = aeval t⁻¹ g / aeval t⁻¹ h)
include ht hg

theorem cls [IsAlgClosed k] (V : HPlace k K) :
    V = place (inv_tr ht) 0 hg' ∨ ∃ a, V = place ht a hg := by
  by_cases htV : t ∈ V.1
  · right
    obtain ⟨a, ha⟩ := exists_sub_algebraMap_inMaximalIdeal hg V htV
    exact ⟨a, place_uniq ht a hg V ha⟩
  · left
    apply place_uniq
    have hinv : t⁻¹ ∈ V.1 := (V.1.mem_or_inv_mem t).resolve_left htV
    exact ⟨by simpa using hinv, fun _ => by simpa using htV⟩

theorem place_inj {a b : k} (e : place ht a hg = place ht b hg) : a = b := by
  by_contra hab
  have h1 := (inMaximalIdeal_iff_valuation_lt_one _ _).1 (sub_algebraMap_mem_maximalIdeal_place ht a hg)
  have h2 := (inMaximalIdeal_iff_valuation_lt_one _ _).1 (sub_algebraMap_mem_maximalIdeal_place ht b hg)
  rw [e] at h1
  have h3 : (place ht b hg).1.valuation (algebraMap k K (b - a)) < 1 := by
    have e2 : algebraMap k K (b - a) = (t - algebraMap k K a) - (t - algebraMap k K b) := by
      rw [map_sub]; ring
    rw [e2]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 h2)
  rw [val_const _ (place ht b hg).2.1 (sub_ne_zero.2 (Ne.symm hab))] at h3
  exact lt_irrefl _ h3

theorem place_ne (a : k) : place ht a hg ≠ place (inv_tr ht) 0 hg' := by
  intro e
  have h1 := (sub_algebraMap_mem_maximalIdeal_place ht a hg).1
  have htV : t ∈ (place ht a hg).1 := by
    have := add_mem h1 ((place ht a hg).2.1 a); simpa using this
  rw [e] at htV
  have h2 := sub_algebraMap_mem_maximalIdeal_place (inv_tr ht) 0 hg'
  have ht0 : t ≠ 0 := by simpa using sub_ne ht 0
  simp only [map_zero, sub_zero] at h2
  exact h2.2 (inv_ne_zero ht0) (by simpa using htV)

variable (s : ConstantPreservingAut₃ k K) (Q : ℕ) (hst : s.σ t = t)
  (hc : ∀ c : k, s.σ (algebraMap k K c) = algebraMap k K (c ^ Q))
include hst hc

theorem push_place (a : k) : HPlace.push s (place ht a hg) = place ht (a ^ Q) hg := by
  apply place_uniq
  rw [inMaximalIdeal_push_iff]
  have e : s.σ.symm (t - algebraMap k K (a ^ Q)) = t - algebraMap k K a := by
    rw [RingEquiv.symm_apply_eq, map_sub, hst, hc]
  rw [e]; exact sub_algebraMap_mem_maximalIdeal_place ht a hg

theorem iter_place (j : ℕ) (a : k) :
    (HPlace.push s)^[j] (place ht a hg) = place ht (a ^ (Q ^ j)) hg := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, push_place ht hg s Q hst hc, ← pow_mul, ← pow_succ]

omit hg hc in
theorem push_inf : HPlace.push s (place (inv_tr ht) 0 hg') = place (inv_tr ht) 0 hg' := by
  apply place_uniq
  rw [inMaximalIdeal_push_iff]
  have e : s.σ.symm (t⁻¹ - algebraMap k K 0) = t⁻¹ - algebraMap k K 0 := by
    rw [RingEquiv.symm_apply_eq, map_sub, map_inv₀, hst, map_zero, map_zero]
  rw [e]; exact sub_algebraMap_mem_maximalIdeal_place _ 0 hg'

end

theorem roots_card [IsAlgClosed k] (p : ℕ) [CharP k p] (q : ℕ) (hpq : p ∣ q) (hq : 1 < q) :
    {a : k | a ^ q = a}.Finite ∧ {a : k | a ^ q = a}.ncard = q := by
  have hdeg := FiniteField.X_pow_card_sub_X_natDegree_eq k hq
  have hne : (X ^ q - X : k[X]) ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hdeg; omega
  have hR : {a : k | a ^ q = a} = ((X ^ q - X : k[X]).rootSet k) := by
    ext a
    rw [Set.mem_setOf_eq, mem_rootSet]
    simp [hne, sub_eq_zero]
  rw [hR]
  refine ⟨Set.toFinite _, ?_⟩
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    card_rootSet_eq_natDegree (galois_poly_separable p q hpq) (IsAlgClosed.splits _), hdeg]

end RatFuncPlaceAction
end G
end PadicSections
