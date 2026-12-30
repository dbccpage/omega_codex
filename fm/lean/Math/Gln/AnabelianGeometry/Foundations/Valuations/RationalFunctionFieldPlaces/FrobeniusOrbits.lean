import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.FinitelyManyBadPoints

noncomputable section

attribute [local instance] Classical.propDecidable

namespace PadicSections
namespace G
namespace FiniteFieldFrobeniusOrbit

open Polynomial HE LineArithmeticStep ConstantResidueUnique

variable (p : ℕ) [Fact p.Prime]

theorem aeval_pow (α : RatFuncZModClosure p) (g : Polynomial (ZMod p)) (k : ℕ) :
    aeval (α ^ (p ^ k)) g = (aeval α g) ^ (p ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, pow_mul, ExceptionalPlacesFinite₂.aeval_frob, ih]

def FrobeniusFixedPointPolynomial (m : ℕ) : Polynomial (RatFuncZModClosure p) := X ^ (p ^ m) - X

theorem PX_ne_zero (m : ℕ) (hm : 1 ≤ m) : FrobeniusFixedPointPolynomial p m ≠ 0 :=
  FiniteField.X_pow_card_pow_sub_X_ne_zero (RatFuncZModClosure p) (by omega) (Fact.out : p.Prime).one_lt

theorem mem_roots_PX_iff {m : ℕ} (hm : 1 ≤ m) (t : RatFuncZModClosure p) : t ∈ (FrobeniusFixedPointPolynomial p m).roots.toFinset ↔ t ^ (p ^ m) = t := by
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (PX_ne_zero p m hm), Polynomial.IsRoot.def, FrobeniusFixedPointPolynomial,
    eval_sub, eval_pow, eval_X, sub_eq_zero]

theorem card_roots_PX_le {m : ℕ} (hm : 1 ≤ m) : (FrobeniusFixedPointPolynomial p m).roots.toFinset.card ≤ p ^ m := by
  refine (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ?_)
  rw [FrobeniusFixedPointPolynomial, Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;>
    simp [Nat.one_lt_pow (by omega : m ≠ 0) (Fact.out : p.Prime).one_lt]

theorem pow_eq_self_iff_aeval_and_card_roots_PX {m : ℕ} {α : RatFuncZModClosure p} (h : ChebotarevFiniteFieldSplit.Orb p m α) :
    (∀ t : RatFuncZModClosure p, t ^ (p ^ m) = t ↔ ∃ g : Polynomial (ZMod p), t = aeval α g) ∧
      (FrobeniusFixedPointPolynomial p m).roots.toFinset.card = p ^ m := by
  classical
  obtain ⟨hm, hα, hmin⟩ := h
  have hint : IsIntegral (ZMod p) α := by
    refine ⟨X ^ (p ^ m) - X, ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub (by
        rw [Polynomial.degree_X]
        exact_mod_cast Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt)
    · simp [hα]
  set F := IntermediateField.adjoin (ZMod p) ({α} : Set (RatFuncZModClosure p))
  have hfin : FiniteDimensional (ZMod p) F := IntermediateField.adjoin.finiteDimensional hint
  have : Finite F := Module.finite_of_finite (ZMod p)
  have : Fintype F := Fintype.ofFinite F
  set e := Module.finrank (ZMod p) F
  have hcard : Fintype.card F = p ^ e := by
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  have hαF : α ∈ F := IntermediateField.mem_adjoin_simple_self _ _
  have hpow : ∀ x : F, x ^ (p ^ e) = x := fun x => by rw [← hcard]; exact FiniteField.pow_card x
  have he : m ≤ e := by
    by_contra hlt
    push Not at hlt
    have he1 : 0 < e := Module.finrank_pos
    exact hmin e he1 hlt (by
      have := congrArg (fun x : F => (x : RatFuncZModClosure p)) (hpow ⟨α, hαF⟩)
      simpa using this)
  have hFpoly : ∀ x ∈ F, ∃ g : Polynomial (ZMod p), x = aeval α g := by
    intro x hx
    have : x ∈ (aeval α : Polynomial (ZMod p) →ₐ[ZMod p] RatFuncZModClosure p).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval,
        ← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]
      exact hx
    obtain ⟨g, rfl⟩ := this
    exact ⟨g, rfl⟩
  have hpolyS : ∀ g : Polynomial (ZMod p), (aeval α g) ^ (p ^ m) = aeval α g := fun g => by
    rw [← aeval_pow, hα]
  set Sf := (FrobeniusFixedPointPolynomial p m).roots.toFinset
  set Ff : Finset (RatFuncZModClosure p) := Finset.univ.map (Function.Embedding.subtype (· ∈ F))
  have hFf : ∀ x, x ∈ Ff ↔ x ∈ F := fun x => by simp [Ff]
  have hFfc : Ff.card = p ^ e := by rw [Finset.card_map, Finset.card_univ, hcard]
  have hsub : Ff ⊆ Sf := by
    intro x hx
    rw [mem_roots_PX_iff p hm]
    obtain ⟨g, rfl⟩ := hFpoly x ((hFf x).mp hx)
    exact hpolyS g
  have hle : Sf.card ≤ Ff.card := by
    rw [hFfc]; exact (card_roots_PX_le p hm).trans (Nat.pow_le_pow_right (Fact.out : p.Prime).pos he)
  have heq := Finset.eq_of_subset_of_card_le hsub hle
  refine ⟨fun t => ⟨fun ht => ?_, fun ⟨g, hg⟩ => hg ▸ hpolyS g⟩, ?_⟩
  · have : t ∈ Sf := (mem_roots_PX_iff p hm t).mpr ht
    rw [← heq, hFf] at this
    exact hFpoly t this
  · have h1 : Sf.card ≤ p ^ m := card_roots_PX_le p hm
    have h2 : p ^ m ≤ Sf.card := by
      rw [← heq, hFfc]; exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos he
    omega

theorem orb_exists {α : RatFuncZModClosure p} (h : α ∈ kF p) : ∃ m, ChebotarevFiniteFieldSplit.Orb p m α := by
  classical
  have hex : ∃ n, 1 ≤ n ∧ α ^ (p ^ n) = α := h
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun i hi hlt he => ?_⟩
  exact Nat.find_min hex hlt ⟨hi, he⟩

end FiniteFieldFrobeniusOrbit
end G
end PadicSections
