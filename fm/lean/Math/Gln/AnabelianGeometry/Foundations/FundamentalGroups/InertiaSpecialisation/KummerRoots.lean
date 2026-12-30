import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaSpecialisation.CanonicalGeneratorReduction
import Gln.AnabelianGeometry.Foundations.Valuations.GaussRing.OfSpecialisationDatum
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.DependentFormBasic

noncomputable section

namespace PadicSections
namespace G

open B GenusZeroSpecialisation HR SpecialisationDatum

def ExistsCompatibleLocalCoordinates : Prop :=
  ∀ (K : Type) [Field K] (p l n : ℕ) (a : Fin n → Option (HE.Cl K)) (u : ValuationSubring (HE.Cl K)),
    l.Prime → 3 ≤ n → PtNorm a → Good p l u a → ∀ (D : Dat l a u) (i : Fin n)
    (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a))
    (Wb : towerPlace (ClosureResidueField u) (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u))) l (ptS (abar u a))),
    Over l a (a i) W → Over l (abar u a) (abar u a i) Wb →
    ∃ (s : RatFunc (HE.Cl K)) (sb : RatFunc (ClosureResidueField u)) (hs : algebraMap _ (MarkedLineTower l a) s ∈ D.w),
      (∀ V : HPlace (HE.Cl K) (RatFunc (HE.Cl K)), W.1.comap (algebraMap _ _) = V.1 → IsUnif V s) ∧
      (∀ Vb : HPlace (ClosureResidueField u) (RatFunc (ClosureResidueField u)), Wb.1.comap (algebraMap _ _) = Vb.1 → IsUnif Vb sb) ∧
      (algebraMap _ (MarkedLineTower l a) s)⁻¹ ∈ D.w ∧
      D.j (IsLocalRing.residue D.w ⟨_, hs⟩) = algebraMap (RatFunc (ClosureResidueField u)) _ sb ∧
      (∀ b : ℕ, ∃ y : MarkedLineTower l a, y ^ (l ^ b) = algebraMap _ _ s) ∧
      (∀ b : ℕ, ∃ yb : MarkedLineTower l (abar u a), yb ^ (l ^ b) = algebraMap _ _ sb)

namespace KummerRootsOfCoordinates

theorem root_const {k F : Type} [Field k] [IsAlgClosed k] [Field F] (f : k →+* F) (x : F) (N : ℕ)
    (hN : 1 ≤ N) (hx : x ^ N = 1) : ∃ c : k, x = f c := by
  letI : Algebra k F := f.toAlgebra
  have hint : IsIntegral k x := by
    refine ⟨Polynomial.X ^ N - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 (by omega), ?_⟩
    simp [hx]
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hint)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k x hdeg
  exact ⟨c, hc.symm⟩

theorem val_pow_one {E : Type} [Field E] (W : ValuationSubring E) (z : E) (N : ℕ)
    (hN : N ≠ 0) (h : W.valuation z ^ N = 1) : W.valuation z = 1 := by
  rcases lt_trichotomy (W.valuation z) 1 with hlt | heq | hgt
  · exact absurd h (ne_of_lt (pow_lt_one₀ zero_le hlt hN))
  · exact heq
  · exact absurd h (ne_of_gt (one_lt_pow₀ hgt hN))

end KummerRootsOfCoordinates

open KummerRootsOfCoordinates in
theorem existsCompatibleKummerRoots_of (hS : ExistsCompatibleLocalCoordinates) : ExistsCompatibleKummerRoots := by
  intro K _ p l n a u hl hn ha hu D i W Wb hW hWb b
  obtain ⟨s, sb, hs, hU, hUb, hinv, hj, hr, hrb⟩ := hS K p l n a u hl hn ha hu D i W Wb hW hWb
  obtain ⟨y0, hy0⟩ := hr b
  obtain ⟨yb', hyb'⟩ := hrb b
  have hN0 : l ^ b ≠ 0 := pow_ne_zero _ hl.ne_zero
  obtain ⟨Vb, -, hVb⟩ := hWb
  have hsb0 : sb ≠ 0 := ne_zero_of_isUnif₉ Vb sb (hUb Vb hVb)
  have hs0 : algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) s ≠ 0 := by
    obtain ⟨V, -, hV⟩ := hW
    exact (map_ne_zero _).2 (ne_zero_of_isUnif₉ V s (hU V hV))
  have hsv : D.w.valuation (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) s) = 1 := by
    have a1 := (D.w.valuation_le_one_iff _).2 hs
    have a2 := (D.w.valuation_le_one_iff _).2 hinv
    refine le_antisymm a1 ?_
    calc (1 : _) = D.w.valuation (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) s) *
          D.w.valuation (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) s)⁻¹ := by
          rw [← map_mul, mul_inv_cancel₀ hs0, map_one]
      _ ≤ _ := mul_le_of_le_one_right' a2
  have hyv : D.w.valuation y0 = 1 := val_pow_one D.w y0 _ hN0 (by rw [← map_pow, hy0, hsv])
  have hy : y0 ∈ D.w := (D.w.valuation_le_one_iff _).1 hyv.le
  set yj := D.j (IsLocalRing.residue D.w ⟨y0, hy⟩) with hyj
  have hyjN : yj ^ (l ^ b) = algebraMap (RatFunc (ClosureResidueField u)) _ sb := by
    rw [hyj, ← map_pow, ← map_pow, ← hj]
    congr 2
    exact Subtype.ext (by simpa using hy0)
  have hyb0 : (yb' : AlgebraicClosure (RatFunc (ClosureResidueField u))) ≠ 0 := by
    intro h
    have h' : yb' = 0 := Subtype.ext h
    rw [h', zero_pow hN0] at hyb'
    exact hsb0 ((algebraMap (RatFunc (ClosureResidueField u)) (MarkedLineTower l (abar u a))).injective (by rw [← hyb', map_zero]))
  have hybN : (yb' : AlgebraicClosure (RatFunc (ClosureResidueField u))) ^ (l ^ b) = algebraMap (RatFunc (ClosureResidueField u)) _ sb := by
    have := congrArg (fun z : MarkedLineTower l (abar u a) => (z : AlgebraicClosure (RatFunc (ClosureResidueField u)))) hyb'
    simpa using this
  have hsbc : algebraMap (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u))) sb ≠ 0 :=
    (map_ne_zero _).2 hsb0
  have : IsAlgClosed (ClosureResidueField u) := GrdNineADropBasic_res_algClosed u
  obtain ⟨c, hc⟩ := root_const ((algebraMap (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u)))).comp
    (algebraMap (ClosureResidueField u) (RatFunc (ClosureResidueField u)))) (yj / yb') (l ^ b) (Nat.one_le_iff_ne_zero.2 hN0)
    (by rw [div_pow, hyjN, hybN, div_self hsbc])
  have hcN : c ^ (l ^ b) = 1 := by
    apply ((algebraMap (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u)))).comp
      (algebraMap (ClosureResidueField u) (RatFunc (ClosureResidueField u)))).injective
    rw [map_pow, ← hc, map_one, div_pow, hyjN, hybN, div_self hsbc]
  refine ⟨s, y0, hy, sb, cM l (abar u a) c * yb', hU, hy0, hUb, ?_, ?_⟩
  · rw [mul_pow, hyb', cM, ← map_pow, ← map_pow, hcN, map_one, map_one, one_mul]
  · have e1 : ((cM l (abar u a) c * yb' : MarkedLineTower l (abar u a)) : AlgebraicClosure (RatFunc (ClosureResidueField u))) =
        ((algebraMap (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u)))).comp
          (algebraMap (ClosureResidueField u) (RatFunc (ClosureResidueField u)))) c * (yb' : AlgebraicClosure (RatFunc (ClosureResidueField u))) := rfl
    rw [e1, ← hc, div_mul_cancel₀ _ hyb0]

end G
end PadicSections
