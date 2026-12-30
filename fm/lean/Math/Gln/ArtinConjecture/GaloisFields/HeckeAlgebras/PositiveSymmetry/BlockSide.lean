import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.MonoidAction
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.PositiveSymmetry.PositiveDiagonal
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.PositiveSymmetry.GlobalCount
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalCommutativity.GlobalRepresentatives
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.RestrictToPlaces
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PositiveMonoidSymmetry
open ArtinGalois.Fam ArtinGaloisProofs.DoubleCosetLeftReps

variable {B : Base} {D : Datum B}

def pw (D : Datum B) (w : RamanujanSelberg.Pl D.K) (i : Fin D.N) : Prop := if Str D w then i.val < B.b + 1 else B.b + 1 ≤ i.val

lemma pw_iff_not_pw_iff (w : RamanujanSelberg.Pl D.K) (i j : Fin D.N) :
    (pw D w i ↔ ¬ pw D w j) ↔ (i.val < B.b + 1 ↔ ¬ j.val < B.b + 1) := by
  unfold pw; by_cases hs : Str D w
  · simp only [hs, if_true]
  · simp only [hs, if_false]; omega

lemma mem_parahoric_iff_mem_parahoricSideSet (w : RamanujanSelberg.Pl D.K) (a : LocalGeneralLinear D w) : a ∈ BlockCongruenceSubgroup D w (B.b + 1) 1 ↔ a ∈ ParahoricSideSet (pw D w) := by
  unfold BlockCongruenceSubgroup ParahoricSideSet pw
  by_cases hs : Str D w
  · simp only [hs, if_true, Set.mem_setOf_eq, Nat.cast_one, not_lt, and_imp]
  · simp only [hs, if_false, Set.mem_setOf_eq, Nat.cast_one, not_le, and_imp]

lemma positive_localComponent_of_isLocAt_diagonal (w : RamanujanSelberg.Pl D.K) (J : Subgroup (LocalGeneralLinear D w)) (hJ : ∀ g, g ∈ J ↔ g ∈ ParahoricSideSet (pw D w)) (k : ℕ)
    (x : w.adicCompletion D.K) (hx0 : x ≠ 0) (hx : Valued.v x < 1) (t : FiniteAdelicGL₁₁ D) (ht : IsLocAt D w (dgK D w k x) t) :
    Pos (mkS (pw D w) J hJ) (atW D w t) := by
  refine positive_of_diagonal_valuation_le (pw D w) J hJ (d := fun j' : Fin D.N => if j'.val < k then (if Str D w then x else x⁻¹) else 1)
    ht.1 (fun i => by split_ifs <;> simp [hx0]) ?_
  have hx1 : Valued.v x ≤ 1 := hx.le
  have hxi : 1 ≤ Valued.v x⁻¹ := by
    have := valued_inv_le_valued_inv (w := w) (a := 1) (b := x) one_ne_zero hx0 (by rw [Valuation.map_one]; exact hx1)
    rwa [inv_one, Valuation.map_one] at this
  intro i j hi hj
  unfold pw at hi hj
  by_cases hs : Str D w
  · simp only [hs, if_true, not_lt] at hi hj ⊢
    by_cases hj' : j.val < k
    · rw [if_pos hj', if_pos (by omega)]
    · rw [if_neg hj', Valuation.map_one]; split_ifs
      · exact hx1
      · rw [Valuation.map_one]
  · simp only [hs, if_false, not_le] at hi hj ⊢
    by_cases hi' : i.val < k
    · rw [if_pos hi', if_pos (by omega)]
    · rw [if_neg hi', Valuation.map_one]; split_ifs
      · exact hxi
      · rw [Valuation.map_one]

lemma mem_L0 (w : RamanujanSelberg.Pl D.K) (J : Subgroup (LocalGeneralLinear D w)) (hJ : ∀ g, g ∈ J ↔ g ∈ ParahoricSideSet (pw D w)) (g : LocalGeneralLinear D w) :
    g ∈ (mkS (pw D w) J hJ).L0 ↔ g ∈ IntegralBlockLevi D w (B.b + 1) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, fun i j hij => entry_eq_zero_of_mem_LKs (pw D w) h1 ((pw_iff_not_pw_iff w i j).2 hij)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1⟩
    show g.val * CoordinateProjection D w (pw D w) = CoordinateProjection D w (pw D w) * g.val
    ext i j
    rw [mul_coordinateProjection_apply, coordinateProjection_mul_apply]
    by_cases hd : (pw D w i ↔ ¬ pw D w j)
    · rw [h2 i j ((pw_iff_not_pw_iff w i j).1 hd), mul_zero, zero_mul]
    · by_cases hi : pw D w i
      · have hj : pw D w j := by by_contra hj; exact hd ⟨fun _ => hj, fun _ => hi⟩
        rw [if_pos hi, if_pos hj, one_mul, mul_one]
      · have hj : ¬ pw D w j := by intro hj; exact hd ⟨fun h => absurd h hi, fun h => absurd hj h⟩
        rw [if_neg hi, if_neg hj, zero_mul, mul_zero]

end ArtinGaloisProofs.PositiveMonoidSymmetry
