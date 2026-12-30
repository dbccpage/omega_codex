import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.JacobianHomomorphisms.FrobeniusFixedField
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels

section TIb
variable {κ B : Type} [Field κ] [Field B] [Algebra κ B]

theorem exists_map_algebraMap_eq_algebraMap₂ {l : ℕ} (hl : l.Prime) [CharP κ l] [IsAlgClosed κ] (hFb : PadicSections.V.IsAlgebraicOverFiniteField κ)
    (T : B →+* B) (c : κ) : ∃ r : κ, T (algebraMap κ B c) = algebraMap κ B r := by
  obtain ⟨m, hm0, hm⟩ := PadicSections.G.JacobianFrobeniusFixedField.orbit_fin hl c (hFb c)
  have hq : 1 < l ^ m := Nat.one_lt_pow hm0.ne' hl.one_lt
  have hf0 : (X ^ (l ^ m) - X : κ[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero (K' := κ) hq
  have hroot : ((X ^ (l ^ m) - X : κ[X]).map (algebraMap κ B)).IsRoot (T (algebraMap κ B c)) := by
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, IsRoot, eval_sub, eval_pow, eval_X]
    rw [← map_pow, ← map_pow, hm, sub_self]
  obtain ⟨r, hr⟩ := (IsAlgClosed.splits (X ^ (l ^ m) - X : κ[X])).mem_range_of_isRoot hf0 hroot
  exact ⟨r, hr.symm⟩

def InducedResidueRingHom {l : ℕ} (hl : l.Prime) [CharP κ l] [IsAlgClosed κ] (hFb : PadicSections.V.IsAlgebraicOverFiniteField κ)
    (T : B →+* B) : κ →+* κ where
  toFun c := (exists_map_algebraMap_eq_algebraMap₂ hl hFb T c).choose
  map_one' := by
    apply (algebraMap κ B).injective
    rw [← (exists_map_algebraMap_eq_algebraMap₂ hl hFb T 1).choose_spec]; simp
  map_mul' x y := by
    apply (algebraMap κ B).injective
    rw [← (exists_map_algebraMap_eq_algebraMap₂ hl hFb T (x * y)).choose_spec, map_mul, map_mul, map_mul,
      ← (exists_map_algebraMap_eq_algebraMap₂ hl hFb T x).choose_spec, ← (exists_map_algebraMap_eq_algebraMap₂ hl hFb T y).choose_spec]
  map_zero' := by
    apply (algebraMap κ B).injective
    rw [← (exists_map_algebraMap_eq_algebraMap₂ hl hFb T 0).choose_spec]; simp
  map_add' x y := by
    apply (algebraMap κ B).injective
    rw [← (exists_map_algebraMap_eq_algebraMap₂ hl hFb T (x + y)).choose_spec, map_add, map_add, map_add,
      ← (exists_map_algebraMap_eq_algebraMap₂ hl hFb T x).choose_spec, ← (exists_map_algebraMap_eq_algebraMap₂ hl hFb T y).choose_spec]

theorem algebraMap_inducedResidueRingHom {l : ℕ} (hl : l.Prime) [CharP κ l] [IsAlgClosed κ] (hFb : PadicSections.V.IsAlgebraicOverFiniteField κ)
    (T : B →+* B) (c : κ) : algebraMap κ B (InducedResidueRingHom hl hFb T c) = T (algebraMap κ B c) :=
  (exists_map_algebraMap_eq_algebraMap₂ hl hFb T c).choose_spec.symm

theorem exists_map_eq_frobenius_pow_on_finset {l : ℕ} (hl : l.Prime) [CharP κ l] [IsAlgClosed κ] (hFb : PadicSections.V.IsAlgebraicOverFiniteField κ)
    (T : B →+* B) (hT : ∀ c : κ, c ^ l ^ 2 = c → T (algebraMap κ B c) = algebraMap κ B c) (C : Finset κ) :
    ∃ j : ℕ, ∀ c ∈ C, T (algebraMap κ B c) = algebraMap κ B c ^ ((l ^ 2) ^ j) := by
  let K0 := PadicSections.G.JacobianFrobeniusFixedField.fixF (κ := κ) hl 2
  have hcomm : ∀ c : K0, InducedResidueRingHom hl hFb T (c : κ) = c := by
    intro c
    apply (algebraMap κ B).injective
    have hc : (c : κ) ^ l ^ 2 = c := c.2
    rw [algebraMap_inducedResidueRingHom, hT _ hc]
  let dA : κ →ₐ[K0] κ := { toRingHom := InducedResidueRingHom hl hFb T, commutes' := hcomm }
  have : Algebra.IsAlgebraic K0 κ :=
    ⟨fun x => (IsIntegral.tower_top (R := ℤ) (hFb x) : IsIntegral K0 x).isAlgebraic⟩
  have hbij := Algebra.IsAlgebraic.algHom_bijective dA
  obtain ⟨j, hj⟩ := PadicSections.G.JacobianFrobeniusFixedField.frob_pow hl (fun x => hFb x) 2 two_pos (AlgEquiv.ofBijective dA hbij) C
  refine ⟨j, fun c hc => ?_⟩
  rw [← algebraMap_inducedResidueRingHom hl hFb T c, ← map_pow]
  congr 1
  exact hj c hc

end TIb
end PadicSections.G.LocalCurveModels
