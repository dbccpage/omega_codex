import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.Constants
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.SplitPlaces
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.Specialization

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusConjugatePoints

open Polynomial HE LineArithmeticStep ConstantResidueUnique

variable (p : ℕ) [Fact p.Prime]

theorem fixed_mem (e : RatFuncZModClosure p) (he : e ^ p = e) : ∃ x : ZMod p, algebraMap (ZMod p) (RatFuncZModClosure p) x = e := by
  classical
  by_contra hne
  push Not at hne
  set S : Finset (RatFuncZModClosure p) := Finset.univ.image (algebraMap (ZMod p) (RatFuncZModClosure p))
  have hS : S.card = p := by
    rw [Finset.card_image_of_injective _ (algebraMap (ZMod p) (RatFuncZModClosure p)).injective,
      Finset.card_univ, ZMod.card]
  have heS : e ∉ S := by
    intro h
    obtain ⟨x, -, hx⟩ := Finset.mem_image.mp h
    exact hne x hx
  set P : Polynomial (RatFuncZModClosure p) := X ^ p - X
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hPd : P.natDegree = p := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hp1]
  have hP0 : P ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at hPd; omega
  have hsub : insert e S ⊆ P.roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
    simp only [P, eval_sub, eval_pow, eval_X]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · rw [he, sub_self]
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hz
      rw [← map_pow, ZMod.pow_card, sub_self]
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem heS, hS] at h1
  have h2 := (Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P)
  omega

theorem prod_frob (a : RatFuncZModClosure p) (m : ℕ) (ha : a ^ (p ^ m) = a) :
    (∏ k ∈ Finset.range m, (X - C (a ^ (p ^ k)))).map (frobenius (RatFuncZModClosure p) p) =
      ∏ k ∈ Finset.range m, (X - C (a ^ (p ^ k))) := by
  rw [Polynomial.map_prod]
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, frobenius_def, ← pow_mul,
    ← pow_succ]
  have h0 : (X - C (a ^ (p ^ 0)) : Polynomial (RatFuncZModClosure p)) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  apply mul_right_cancel₀ h0
  rw [← Finset.prod_range_succ' (fun k => (X - C (a ^ (p ^ k)) : Polynomial (RatFuncZModClosure p))),
    Finset.prod_range_succ, ha, pow_zero, pow_one]

theorem pi_exists (a : RatFuncZModClosure p) (m : ℕ) (ha : a ^ (p ^ m) = a) :
    ∃ z : RatFunc (ZMod p), algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p) z =
      ∏ k ∈ Finset.range m, (cX p - a ^ (p ^ k)) := by
  set Q : Polynomial (RatFuncZModClosure p) := ∏ k ∈ Finset.range m, (X - C (a ^ (p ^ k)))
  have hQ := prod_frob p a m ha
  have hl : Q ∈ Polynomial.lifts (algebraMap (ZMod p) (RatFuncZModClosure p)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    obtain ⟨x, hx⟩ := fixed_mem p (Q.coeff n) (by
      have := congrArg (fun P => P.coeff n) hQ
      simpa only [Polynomial.coeff_map, frobenius_def] using this)
    exact ⟨x, hx⟩
  obtain ⟨q, hq⟩ := Polynomial.mem_lifts _ |>.mp hl
  refine ⟨aeval (RatFunc.X : RatFunc (ZMod p)) q, ?_⟩
  rw [← Polynomial.aeval_algebraMap_apply]
  have : algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p) RatFunc.X = cX p := rfl
  rw [this, Polynomial.aeval_def, ← Polynomial.eval_map, hq]
  simp only [Q, Polynomial.eval_prod, eval_sub, eval_X, eval_C]

theorem lt_comap (W W' : ValuationSubring (RatFuncZModClosure p))
    (h : W.comap (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p)) =
      W'.comap (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p))) (z : RatFunc (ZMod p)) :
    W.valuation (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p) z) < 1 ↔
      W'.valuation (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p) z) < 1 := by
  rw [SplitPlaceFixedPolynomial.lt_one_iff, SplitPlaceFixedPolynomial.lt_one_iff, ← map_inv₀]
  have : ∀ V : ValuationSubring (RatFuncZModClosure p), (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p) z⁻¹ ∈ V ↔
      z⁻¹ ∈ V.comap (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p))) := fun V => Iff.rfl
  rw [this W, this W', h]

theorem pow_mod (a : RatFuncZModClosure p) (m : ℕ) (ha : a ^ (p ^ m) = a) (k : ℕ) :
    a ^ (p ^ k) = a ^ (p ^ (k % m)) := by
  have h1 : a ^ (p ^ (m * (k / m))) = a := FrobeniusPeriodicSubfield.iter p ha (k / m)
  calc a ^ (p ^ k) = a ^ (p ^ (m * (k / m) + k % m)) := by rw [Nat.div_add_mod k m]
    _ = (a ^ (p ^ (m * (k / m)))) ^ (p ^ (k % m)) := by rw [pow_add, pow_mul]
    _ = a ^ (p ^ (k % m)) := by rw [h1]

theorem conj_close (a : RatFuncZModClosure p) (hak : a ∈ kF p) (m : ℕ) (hm : 1 ≤ m) (ha : a ^ (p ^ m) = a)
    (W W' : ValuationSubring (RatFuncZModClosure p))
    (h : W.comap (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p)) =
      W'.comap (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p))) (k : ℕ)
    (hW : W.valuation (cX p - a ^ (p ^ k)) < 1) :
    ∃ j < m, W'.valuation (cX p - a ^ (p ^ j)) < 1 := by
  classical
  have hpk : ∀ j, a ^ (p ^ j) ∈ kF p := fun j => (kF p).pow_mem hak _
  have hX : cX p ∈ W := PolynomialResidueEval.cX_mem_valuationSubring p W (hpk k) hW
  have hX' : cX p ∈ W' := by
    have : RatFunc.X ∈ W.comap (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p)) := hX
    rw [h] at this; exact this
  obtain ⟨z, hz⟩ := pi_exists p a m ha
  have hk' : k % m ∈ Finset.range m := Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
  have hπ : W.valuation (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p) z) < 1 := by
    rw [hz, ← Finset.mul_prod_erase _ _ hk', map_mul, ← pow_mod p a m ha k]
    have hrest : ∏ j ∈ (Finset.range m).erase (k % m), (cX p - a ^ (p ^ j)) ∈ W :=
      Subring.prod_mem _ fun j _ => W.sub_mem hX (mem_valuationSubring_of_mem_kF p W (hpk j))
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).mpr hrest)) hW
  rw [lt_comap p W W' h z, hz, map_prod] at hπ
  by_contra hne
  push Not at hne
  have h1 : ∀ j ∈ Finset.range m, W'.valuation (cX p - a ^ (p ^ j)) = 1 := fun j hj =>
    le_antisymm ((W'.valuation_le_one_iff _).mpr (W'.sub_mem hX' (mem_valuationSubring_of_mem_kF p W' (hpk j))))
      (hne j (Finset.mem_range.mp hj))
  rw [Finset.prod_eq_one h1] at hπ
  exact lt_irrefl _ hπ

end FrobeniusConjugatePoints
end G
end PadicSections
