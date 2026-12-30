import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Hyperelliptic.Defs
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPicardDivisibility.AlgebraicResidueField

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace AlgebraicGoodReduction

universe u

open AlgebraicResidueField

def cu {Om F : Type u} [Field Om] [Field F] [Algebra Om F] {p q : Om[X]} (C : KCurve Om F p)
    (h : p = q) : KCurve Om F q := ⟨C.x, C.y, h ▸ C.eq, C.tr, C.gen⟩

variable {Om : Type u} [Field Om] [CharZero Om] (O : ValuationSubring Om)
  (h1 : ∀ c : Om, IsAlgebraic ℚ c → c ∈ O)
  (h2 : ∀ z ∈ O, ∃ c : Om, IsAlgebraic ℚ c ∧ O.valuation (z - c) < 1)
  {f : Om[X]} (hf : ∀ i, IsAlgebraic ℚ (f.coeff i))

include hf in
theorem ex0 : ∃ q : (algebraicClosure ℚ Om)[X], q.map (algebraMap _ Om) = f := by
  have : f ∈ Polynomial.lifts (algebraMap (algebraicClosure ℚ Om) Om) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨_, mem_algebraicClosure_iff.2 (hf n)⟩, rfl⟩
  exact (Polynomial.mem_lifts f).1 this

def f0 : (algebraicClosure ℚ Om)[X] := (ex0 hf).choose

theorem f0_map : (f0 hf).map (algebraMap _ Om) = f := (ex0 hf).choose_spec

def integralPolynomial : O[X] := (f0 hf).map (ι O h1)

theorem integralModelPoly_map_algebraMap : (integralPolynomial O h1 hf).map (algebraMap O Om) = f := by
  rw [integralPolynomial, Polynomial.map_map]
  exact f0_map hf

theorem integralModelPoly_map_residue : (integralPolynomial O h1 hf).map (IsLocalRing.residue O) = (f0 hf).map (e O h1 h2).toRingHom := by
  rw [integralPolynomial, Polynomial.map_map, res_comp_ι O h1 h2]

theorem integralModelPoly_map_residue_map : ((integralPolynomial O h1 hf).map (IsLocalRing.residue O)).map (j O h1 h2) = f := by
  rw [integralModelPoly_map_residue O h1 h2, Polynomial.map_map, j_comp_res_e]
  exact f0_map hf

theorem deg_f0 : (f0 hf).natDegree = f.natDegree := by
  conv_rhs => rw [← f0_map hf]
  rw [natDegree_map_eq_of_injective (algebraMap (algebraicClosure ℚ Om) Om).injective]

theorem sep_f0 (hs : Squarefree f) : (f0 hf).Separable := by
  have : f.Separable := PerfectField.separable_iff_squarefree.2 hs
  rw [← f0_map hf] at this
  exact (Polynomial.separable_map _).1 this

include h2 in
theorem smooth_res {g : ℕ} (hs : KSmooth f g) :
    KSmooth ((integralPolynomial O h1 hf).map (IsLocalRing.residue O)) g := by
  refine ⟨hs.1, ?_, ?_, ?_⟩
  · intro h
    apply hs.2.1
    have := congrArg (j O h1 h2) h
    rw [map_ofNat, map_zero] at this
    exact this
  · rw [integralModelPoly_map_residue O h1 h2]
    exact ((Polynomial.separable_map _).2 (sep_f0 hf hs.2.2.1)).squarefree
  · rw [integralModelPoly_map_residue O h1 h2, natDegree_map_eq_of_injective (e O h1 h2).toRingHom.injective, deg_f0]
    exact hs.2.2.2

include h1 in
theorem two_unit : IsUnit (2 : O) := by
  have h2' : ((2 : Om))⁻¹ ∈ O := h1 _ (by
    simpa using isAlgebraic_algebraMap (R := ℚ) (A := Om) ((2 : ℚ)⁻¹))
  refine IsUnit.of_mul_eq_one (a := (2 : O)) ⟨_, h2'⟩ ?_
  apply Subtype.ext
  show ((2 : O) : Om) * (2 : Om)⁻¹ = 1
  rw [show ((2 : O) : Om) = 2 from map_ofNat (algebraMap O Om) 2]
  exact mul_inv_cancel₀ two_ne_zero

include h2 in
theorem good {g : ℕ} (hs : KSmooth f g) : HasHyperellipticGoodReduction O (integralPolynomial O h1 hf) g := by
  have hd : (integralPolynomial O h1 hf).natDegree = f.natDegree := by
    rw [integralPolynomial, natDegree_map_eq_of_injective (ι O h1).injective, deg_f0]
  have hd' : ((integralPolynomial O h1 hf).map (IsLocalRing.residue O)).natDegree = f.natDegree := by
    rw [integralModelPoly_map_residue O h1 h2, natDegree_map_eq_of_injective (e O h1 h2).toRingHom.injective, deg_f0]
  refine ⟨hs.1, two_unit O h1, ?_, (smooth_res O h1 h2 hf hs).2.2.1, ?_⟩
  · rw [hd]; rcases hs.2.2.2 with h | h <;> omega
  · rw [hd']; rcases hs.2.2.2 with h | h <;> omega

end AlgebraicGoodReduction
end K
end PadicSections

end
