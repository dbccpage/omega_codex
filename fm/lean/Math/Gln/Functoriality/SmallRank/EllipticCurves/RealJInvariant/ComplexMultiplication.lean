import Gln.Functoriality.SmallRank.EllipticCurves.RealJInvariant.Statement
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.Main
import Gln.Functoriality.SmallRank.EllipticCurves.RealJInvariant.HasseWeil
import Gln.Functoriality.SmallRank.EllipticCurves.RealJInvariant.AutomorphicInduction
section
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
namespace TotallyRealModularity
namespace ExceptionalJInvariantCM
variable {F : Type} [Field F]

theorem fix (S : WeierstrassCurve F) [S.IsShortNF] (u : Fˣ) (h4 : (u : F) ^ 4 * S.a₄ = S.a₄)
    (h6 : (u : F) ^ 6 * S.a₆ = S.a₆) : (⟨u, 0, 0, 0⟩ : VariableChange F) • S = S := by
  have e4 : ((u⁻¹ : Fˣ) : F) ^ 4 * S.a₄ = S.a₄ := by
    conv_lhs => rw [← h4]
    rw [← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]
  have e6 : ((u⁻¹ : Fˣ) : F) ^ 6 * S.a₆ = S.a₆ := by
    conv_lhs => rw [← h6]
    rw [← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]
  ext
  · simp [variableChange_a₁]
  · simp [variableChange_a₂, a₂_of_isShortNF]
  · simp [variableChange_a₃]
  · simpa [variableChange_a₄] using e4
  · simpa [variableChange_a₆] using e6

theorem exists_unit [IsAlgClosed F] [CharZero F] (S : WeierstrassCurve F) [S.IsElliptic] [S.IsShortNF]
    (hj : S.j = 0 ∨ S.j = 1728) :
    ∃ u : Fˣ, (u : F) ^ 12 = 1 ∧ (u : F) ^ 2 ≠ 1 ∧ (⟨u, 0, 0, 0⟩ : VariableChange F) • S = S := by
  have hD : 4 * S.a₄ ^ 3 + 27 * S.a₆ ^ 2 ≠ 0 := by
    intro h
    have := S.isUnit_Δ.ne_zero
    rw [Δ_of_isShortNF, h] at this
    simp at this
  rw [j_of_isShortNF] at hj
  rcases hj with hj | hj
  · have ha : S.a₄ = 0 := by
      rcases div_eq_zero_iff.1 hj with h | h
      · simpa using h
      · exact absurd h hD
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : F) (n := 2) (by norm_num)
    have h2 : (2 : F) ≠ 0 := two_ne_zero
    have h3 : (3 : F) ≠ 0 := three_ne_zero
    set w : F := (-1 + s) / 2 with hw
    have hq : w ^ 2 + w + 1 = 0 := by
      rw [hw]; field_simp; linear_combination hs
    have hc : w ^ 3 = 1 := by linear_combination (w - 1) * hq
    have hw0 : w ≠ 0 := by
      intro h; rw [h] at hc; simp at hc
    refine ⟨Units.mk0 w hw0, ?_, ?_, fix S _ ?_ ?_⟩
    · simp only [Units.val_mk0]
      calc w ^ 12 = (w ^ 3) ^ 4 := by ring
        _ = 1 := by rw [hc, one_pow]
    · simp only [Units.val_mk0]
      intro h
      have e : w = -2 := by linear_combination hq - h
      rw [e] at h
      apply h3
      linear_combination h
    · simp [ha]
    · simp only [Units.val_mk0]
      have : w ^ 6 = 1 := by
        calc w ^ 6 = (w ^ 3) ^ 2 := by ring
          _ = 1 := by rw [hc, one_pow]
      rw [this, one_mul]
  · have ha : S.a₆ = 0 := by
      rw [div_eq_iff hD] at hj
      have : (27 * 1728 : F) * S.a₆ ^ 2 = 0 := by linear_combination -hj
      simpa using this
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : F) (n := 2) (by norm_num)
    have hs0 : s ≠ 0 := by
      intro h; rw [h] at hs; norm_num at hs
    refine ⟨Units.mk0 s hs0, ?_, ?_, fix S _ ?_ ?_⟩
    · simp only [Units.val_mk0]
      calc s ^ 12 = (s ^ 2) ^ 6 := by ring
        _ = 1 := by rw [hs]; norm_num
    · simp only [Units.val_mk0]
      rw [hs]
      intro h
      have : (2 : F) = 0 := by linear_combination -h
      exact two_ne_zero this
    · simp only [Units.val_mk0]
      have : s ^ 4 = 1 := by
        calc s ^ 4 = (s ^ 2) ^ 2 := by ring
          _ = 1 := by rw [hs]; norm_num
      rw [this, one_mul]
    · simp [ha]

theorem exists_pt [IsAlgClosed F] [CharZero F] (E : WeierstrassCurve F) [E.IsElliptic] (x : F) :
    ∃ y, E.toAffine.Nonsingular x y := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq
    (4 * (x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆) + (E.a₁ * x + E.a₃) ^ 2) (n := 2) (by norm_num)
  refine ⟨(s - E.a₁ * x - E.a₃) / 2, ?_⟩
  rw [← equation_iff_nonsingular, equation_iff]
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  field_simp
  linear_combination hs

theorem core (hP : EllipticTateModule.T.PointMapAdditive) (h1 : EllipticTateModule.T.N1) [IsAlgClosed F] [CharZero F] (E : WeierstrassCurve F)
    [E.IsElliptic] (C : VariableChange F) (hC : C • E = E) (h12 : (C.u : F) ^ 12 = 1)
    (h2 : (C.u : F) ^ 2 ≠ 1) :
    ∃ f : EllipticTateModule.Pt E →+ EllipticTateModule.Pt E, (∀ x y h, ∃ h', f (.some x y h) =
        .some ((C.u : F) ^ 2 * x + C.r) ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) h') ∧
      ∀ n : ℤ, ∃ P, f P ≠ n • P := by
  obtain ⟨e, he, -⟩ := (hP F F E).2 C E hC.symm
  refine ⟨e.toAddMonoidHom, he, fun n => ?_⟩
  by_contra hn
  push Not at hn
  replace hn : ∀ P, e P = n • P := hn
  set a : F := (C.u : F) ^ 2 with ha
  set φ : F → F := fun x => a * x + C.r with hφ
  have hΔ : E.Δ ≠ 0 := E.isUnit_Δ.ne_zero
  have iter : ∀ (k : ℕ) (x y : F) (h : E.toAffine.Nonsingular x y), ∃ y' h',
      (n ^ k) • (Point.some x y h : EllipticTateModule.Pt E) = Point.some (φ^[k] x) y' h' := by
    intro k x y h
    induction k with
    | zero => exact ⟨y, h, by simp⟩
    | succ k ih =>
      obtain ⟨y', h', e'⟩ := ih
      obtain ⟨h'', e''⟩ := he _ y' h'
      have hx : φ^[k + 1] x = a * φ^[k] x + C.r := Function.iterate_succ_apply' _ _ _
      rw [hx]
      refine ⟨_, h'', ?_⟩
      rw [pow_succ', mul_smul, e', ← hn]
      exact e''
  have ha1 : 1 - a ≠ 0 := fun h => h2 (by linear_combination -h)
  have h24 : a ^ 12 = 1 := by
    calc a ^ 12 = ((C.u : F) ^ 12) ^ 2 := by rw [ha]; ring
      _ = 1 := by rw [h12, one_pow]
  have hit : ∀ (k : ℕ) (x : F), φ^[k] x - C.r / (1 - a) = a ^ k * (x - C.r / (1 - a)) := by
    intro k x
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc, ← ih]
      simp only [hφ]
      field_simp
      ring
  have h12x : ∀ x, φ^[12] x = x := fun x => by
    have := hit 12 x
    rw [h24, one_mul] at this
    exact sub_left_injective this
  have kill : ∀ P : EllipticTateModule.Pt E, (n ^ 24 - 1) • P = 0 := by
    intro P
    have hf : (n ^ 24 - 1 : ℤ) = (n ^ 12 + 1) * (n ^ 12 - 1) := by ring
    have hg : (n ^ 24 - 1 : ℤ) = (n ^ 12 - 1) * (n ^ 12 + 1) := by ring
    match P with
    | .zero => exact smul_zero _
    | .some x y h =>
      obtain ⟨y', h', e'⟩ := iter 12 x y h
      generalize hz : φ^[12] x = z at h' e'
      rw [h12x] at hz
      subst hz
      rcases Y_eq_of_X_eq h'.1 h.1 rfl with hy | hy
      · subst hy
        rw [hf, mul_smul, sub_smul, e', one_smul, sub_self, smul_zero]
      · subst hy
        have : (n ^ 12) • (Point.some x y h : EllipticTateModule.Pt E) = - Point.some x y h := by
          rw [e', Point.neg_some]
        rw [hg, mul_smul, add_smul, this, one_smul, neg_add_cancel, smul_zero]
  by_cases hm : n ^ 24 - 1 = 0
  · have hn1 : n = 1 ∨ n = -1 := by
      have h3 : n.natAbs ^ 24 = 1 := by
        have : (n ^ 24).natAbs = 1 := by
          rw [sub_eq_zero.1 hm]; rfl
        rwa [Int.natAbs_pow] at this
      have h4 : n.natAbs = 1 := by
        rcases Nat.pow_eq_one.1 h3 with h | h
        · exact h
        · omega
      omega
    have fixx : ∀ x, φ x = x := by
      intro x
      obtain ⟨y, h⟩ := exists_pt E x
      obtain ⟨h', e'⟩ := he x y h
      rw [hn] at e'
      rcases hn1 with rfl | rfl
      · rw [one_smul] at e'
        exact (Point.some.inj e').1.symm
      · rw [neg_one_zsmul, Point.neg_some] at e'
        exact (Point.some.inj e').1.symm
    have f0 := fixx 0
    have f1 := fixx 1
    simp only [hφ] at f0 f1
    apply ha1
    linear_combination f0 - f1
  · have hN : (n ^ 24 - 1).natAbs ≠ 0 := Int.natAbs_ne_zero.2 hm
    have hall : ∀ P : EllipticTateModule.Pt E, (n ^ 24 - 1).natAbs • P = 0 := by
      intro P
      have h3 := kill P
      rw [← natCast_zsmul]
      rcases Int.natAbs_eq (n ^ 24 - 1) with h | h
      · rw [← h]; exact h3
      · have : (((n ^ 24 - 1).natAbs : ℤ)) = -(n ^ 24 - 1) := by omega
        rw [this, neg_smul, h3, neg_zero]
    have hfin := (h1 F E _ hΔ hN).2.1
    have hinf := EllipticTateModule.RationalEndomorphismKernelCount.pt_inf h1 E hΔ
    have : Finite (EllipticTateModule.Pt E) :=
      Finite.of_injective (fun P => (⟨P, hall P⟩ : {P : EllipticTateModule.Pt E // (n ^ 24 - 1).natAbs • P = 0}))
        (fun P Q h => congrArg Subtype.val h)
    exact not_finite (EllipticTateModule.Pt E)

end ExceptionalJInvariantCM

theorem j0 : HasCMOfJZeroOr1728 := by
  intro K _ _ W _ hj
  let Ω := AlgebraicClosure K
  have h2 : (2 : Ω) ≠ 0 := two_ne_zero
  have h3 : (3 : Ω) ≠ 0 := three_ne_zero
  let _ : Invertible (2 : Ω) := invertibleOfNonzero h2
  let _ : Invertible (3 : Ω) := invertibleOfNonzero h3
  let E : WeierstrassCurve Ω := W.baseChange Ω
  have : E.IsElliptic := inferInstanceAs (W.map (algebraMap K Ω)).IsElliptic
  have hjE : E.j = 0 ∨ E.j = 1728 := by
    have : E.j = algebraMap K Ω W.j := map_j W (algebraMap K Ω)
    rcases hj with h | h
    · left; rw [this, h, map_zero]
    · right; rw [this, h, map_ofNat]
  obtain ⟨D, hD⟩ := E.exists_variableChange_isShortNF
  obtain ⟨u, hu12, hu2, hu⟩ := ExceptionalJInvariantCM.exists_unit (D • E) (by rwa [variableChange_j])
  let C : VariableChange Ω := D⁻¹ * ⟨u, 0, 0, 0⟩ * D
  have hCu : (C.u : Ω) = u := by
    have : C.u = u := by
      simp only [C, VariableChange.mul_def, VariableChange.inv_def]
      rw [mul_comm D.u⁻¹ u, mul_assoc, mul_comm, inv_mul_cancel, one_mul]
    rw [this]
  have hC : C • E = E := by
    simp only [C]
    rw [mul_smul, mul_smul, hu, inv_smul_smul]
  obtain ⟨f, hf, hn⟩ := ExceptionalJInvariantCM.core EllipticTateModule.L.pm EllipticTateModule.L.n1 E C hC (by rwa [hCu]) (by rwa [hCu])
  refine ⟨f, ?_, hn⟩
  refine ⟨MvPolynomial.C ((C.u : Ω) ^ 2) * MvPolynomial.X 0 + MvPolynomial.C C.r, 1,
    MvPolynomial.C ((C.u : Ω) ^ 3) * MvPolynomial.X 1 +
      MvPolynomial.C ((C.u : Ω) ^ 2 * C.s) * MvPolynomial.X 0 + MvPolynomial.C C.t, 1, ?_⟩
  apply (Set.finite_singleton (0 : EllipticTateModule.Pts W)).subset
  intro P hP
  match P, hP with
  | .zero, _ => rfl
  | .some x y h, hP =>
    exfalso
    apply hP
    obtain ⟨h', e⟩ := hf x y h
    refine ⟨x, y, h, rfl, by simp, by simp, ?_⟩
    simpa using ⟨h', e⟩

end TotallyRealModularity
end
end
section
namespace TotallyRealModularity
theorem realJInvariantModularity_holds : RealJInvariantModularity := realJInvariantModularityOfInputs_holds gm modFld bcX trEq' baseChangeInductionTraces_holds CyclicBaseChange.T.op.bcW tw1 gSpl tw2 totallyRealApproximation_holds qCh exS'
theorem realJAll : RealJModularityCMField := realJAllOf realJModularityAwayFrom0And1728_holds realJInvariantModularity_holds j0 EllipticTateModule.mainCM (EllipticTateModule.UnitaryHeckeCharacterCM.partialLFunction_entire RankinSelbergTheory.Main.part BaseChangeAndInduction.Main.glob)
end TotallyRealModularity
end
