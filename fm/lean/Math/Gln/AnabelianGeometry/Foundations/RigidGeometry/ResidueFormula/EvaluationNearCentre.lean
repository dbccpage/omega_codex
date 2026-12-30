import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TranslationPoints.Additivity
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TranslationPoints.Part01
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.SubringEvaluation
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmCancellation.Part05
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreLift.ParameterNorm
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordFunctionClass.Monomial
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section D
variable {l : ℕ} [Fact l.Prime] {r : ℕ} {O K : Type} [NormedCommRing O] [NormedCommRing K] {D : PolarGapData r O}
  (C : PolarGapLaurentChart D ℂ_[l] K)

theorem discEval_zero_eq_coeff_zero (x : K) (j : Fin (r + 1)) : C.ev x j 0 = C.co x j 0 := by
  unfold Lr.ev
  rw [tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

theorem norm_discEval_sub_centre_lt_one (x : K) (hx : ‖x‖ ≤ 1) (j : Fin (r + 1)) (z : ℂ_[l]) (hz : ‖z‖ < 1) :
    ‖C.ev x j z - C.ev x j 0‖ < 1 := by
  have h := hasSum_co_mul_pow_ev C.toLr x j hz
  have h1 := (hasSum_nat_add_iff' 1).mpr h
  simp only [Finset.sum_range_one, pow_zero, mul_one, Nat.cast_zero] at h1
  rw [discEval_zero_eq_coeff_zero, ← h1.tsum_eq]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg z) fun n => ?_) hz
  rw [norm_mul, norm_pow]
  have hc : ‖C.co x j (↑(n + 1))‖ ≤ 1 := (C.nr x 1 zero_le_one).mp hx j _
  have hz1 : ‖z‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hz.le
  calc ‖C.co x j ↑(n + 1)‖ * ‖z‖ ^ (n + 1) ≤ 1 * (1 * ‖z‖) := by
        rw [pow_succ]; gcongr
    _ = ‖z‖ := by simp

theorem norm_discEval_centre_eq_one_of_unit (hL1 : L1) (x : K) (hx : x ∈ C.B) (hn : ‖x‖ ≤ 1) (hu : Un C.B x) (j : Fin (r + 1)) :
    ‖C.ev x j 0‖ = 1 := by
  obtain ⟨y, hyB, hxy, hyn⟩ := hu
  have h0 : ‖(0 : ℂ_[l])‖ < 1 := by simp
  have hm := ((hL1 r ℂ_[l] K C.toLr).2.2.1 x y j 0 (((C.ft x).2.1).mp hx) (((C.ft y).2.1).mp hyB) h0).2
  rw [hxy, show (1 : K) = C.c 1 from (map_one C.c).symm, laurentEval_const] at hm
  have h1 : ‖C.ev x j 0‖ ≤ 1 := (norm_laurentEval_le C.toLr x j h0).trans hn
  have h2 : ‖C.ev y j 0‖ ≤ 1 := (norm_laurentEval_le C.toLr y j h0).trans hyn
  have h3 : ‖C.ev x j 0‖ * ‖C.ev y j 0‖ = 1 := by rw [← norm_mul, ← hm, norm_one]
  refine le_antisymm h1 ?_
  by_contra hlt'
  have hlt := not_le.mp hlt'
  have : ‖C.ev x j 0‖ * ‖C.ev y j 0‖ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) h2) hlt
  linarith


end D

section T
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ]
  {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {S : Sv P r} {S' : Sv P r'}

theorem norm_discEval_coordinates_near_centre (hL1 : L1) (hL3 : L3) (T : Tm E S S') (p : Fin (r + 1) → ℂ_[l] → Pt E.la.1)
    (hp : ∀ j z, ‖z‖ < 1 → HasAffineCoordinates₂ (p j z) (S.C.ev (T.p 1).1 j z) (S.C.ev (T.p 1).2 j z)) (j : Fin (r + 1)) (z : ℂ_[l])
    (hz : ‖z‖ < 1) :
    p j z - p j 0 ∈ NearOriginSubgroup E.la.1 1 ∧ IsAwayFromConstantTerms S' T.x T.e (S.C.ev (T.p 1).1 j 0) ∧ ‖S.C.ev (T.p 1).2 j 0‖ = 1 ∧
      ‖S.C.ev (T.p 1).1 j z - S.C.ev (T.p 1).1 j 0‖ < 1 ∧ ‖S.C.ev (T.p 1).2 j z - S.C.ev (T.p 1).2 j 0‖ < 1 := by
  have hSh := T.sh.1
  have hp1B := T.sh.2.2.2.1
  have hu12 := T.sh.2.2.2.2.1
  have hp2B := T.sh.2.2.2.2.2.1
  obtain ⟨hr1, hr2, -, -, hun⟩ := T.on 1
  have h0 : ‖(0 : ℂ_[l])‖ < 1 := by simp
  have hx1 : ‖S.C.ev (T.p 1).1 j z - S.C.ev (T.p 1).1 j 0‖ < 1 := norm_discEval_sub_centre_lt_one S.C _ hr1.1 j z hz
  have hy1 : ‖S.C.ev (T.p 1).2 j z - S.C.ev (T.p 1).2 j 0‖ < 1 := norm_discEval_sub_centre_lt_one S.C _ hr2.1 j z hz
  have hy0 : ‖S.C.ev (T.p 1).2 j 0‖ = 1 := norm_discEval_centre_eq_one_of_unit S.C hL1 _ hp2B hr2.1 hu12 j
  have hx0 : ‖S.C.ev (T.p 1).1 j 0‖ ≤ 1 := (norm_laurentEval_le S.C.toLr _ j h0).trans hr1.1
  have hOf : IsAwayFromConstantTerms S' T.x T.e (S.C.ev (T.p 1).1 j 0) := by
    refine ⟨hx0, fun j' hj' => ?_⟩
    have hU := hun j' hj'
    rw [if_neg (by decide : (1 : Fin 3) ≠ 0)] at hU
    set t := S'.C.co T.x j' 0
    have ht : ‖t‖ ≤ 1 := (S'.C.nr T.x 1 zero_le_one).mp hSh.2.2.1 j' 0
    have hcB : S.C.c t ∈ S.C.B := ((hL3 r (IntegerSubring₃ k) ℂ_[l] S.K S.D S.C).2.1 t 0).2.1
    have hwB : (T.p 1).1 - S.C.c t ∈ S.C.B := sub_mem hp1B hcB
    have hwn : ‖(T.p 1).1 - S.C.c t‖ ≤ 1 := by
      have := S.C.um.1
      have hc : ‖S.C.c t‖ ≤ 1 :=
        ((S.C.nr (S.C.c t) ‖t‖ (norm_nonneg _)).mpr (fun j i => by rw [S.C.cs]; split_ifs <;> simp)).trans ht
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hr1.1 (by rw [norm_neg]; exact hc))
    have h1 := norm_discEval_centre_eq_one_of_unit S.C hL1 _ hwB hwn hU j
    rw [discEval_zero_eq_coeff_zero, map_sub, Pi.sub_apply, Pi.sub_apply, S.C.cs, if_pos rfl] at h1
    rw [discEval_zero_eq_coeff_zero]; exact h1
  refine ⟨?_, hOf, hy0, hx1, hy1⟩
  by_cases heq : p j z = p j 0
  · rw [heq, sub_self]; exact zero_mem _
  have h2 : ‖(2 : ℂ_[l])‖ = 1 := norm_two_eq_one_of_residue_ne_zero b (E.ok.2.1.1.1)
  obtain ⟨hla1, hla2⟩ := norm_lift_parameter_eq_one E
  obtain ⟨xg, yg, hc, hg1, hg2, -⟩ := nearPointDifferenceSize_holds ℂ_[l] E.la.1 inferInstance h2 hla1 hla2 (p j 0) (p j z) _ _ _ _
    (hp j 0 h0) (hp j z hz) hx0 hy0 hx1 hy1 heq
  refine AddSubgroup.subset_closure fun x y hxy => ?_
  obtain ⟨rfl, rfl⟩ := coords_unique₂ hc hxy
  exact ⟨hg1, by rw [one_mul]; exact hg2⟩

end T
end PadicSections.G.LocalCurveModels
