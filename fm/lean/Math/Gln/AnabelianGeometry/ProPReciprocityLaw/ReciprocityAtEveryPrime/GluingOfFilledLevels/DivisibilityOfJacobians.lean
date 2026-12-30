import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.GenusComparison
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.ConstantExtension.LargeConstantField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.DivisorClasses.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Gluing

open Forms.Rigidity

theorem exists_primePow_dvd_ord_sub {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F]
    [IsFunctionField k F] {D : Place k F →₀ ℤ} (hD : (D.sum fun _ m => m) = 0) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∃ f : F, f ≠ 0 ∧ ∀ v : Place k F, (p : ℤ) ^ e ∣ v.ord f - D v := by
  have := Fact.mk hp
  obtain ⟨_, _, _, -⟩ := libraryGenus k F
  obtain ⟨f, hf, h⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.degree_zero_divisible_of_large_constants p AbsoluteGrothendieck.CurveSurfaceGroup.large_constant_extension_holds k F e (D.equivMapDomain Place.toLibrary)
    (by simp [AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.deg, hD])
  exact ⟨f, hf, fun v => by simpa [v.ord_toLibrary hf] using h v.toLibrary⟩

theorem exists_dvd_ord_sub_of_degree_zero (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (F : Type) [Field F]
    [Algebra k F] [IsFunctionField k F] (D : Place k F →₀ ℤ) (n : ℕ) (hn : 0 < n) (hD : (D.sum fun _ m => m) = 0) :
    ∃ f : F, f ≠ 0 ∧ ∀ v : Place k F, (n : ℤ) ∣ v.ord f - D v := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p e hp => simpa using exists_primePow_dvd_ord_sub hD hp e
  | coprime a b ha hb hab iha ihb =>
    obtain ⟨f, hf, hfD⟩ := iha (by omega)
    obtain ⟨g, hg, hgD⟩ := ihb (by omega)
    obtain ⟨s, t, hst⟩ := Nat.isCoprime_iff_coprime.2 hab
    refine ⟨f ^ (t * b) * g ^ (s * a), mul_ne_zero (zpow_ne_zero _ hf) (zpow_ne_zero _ hg), fun v => ?_⟩
    obtain ⟨x, hx⟩ := hfD v
    obtain ⟨y, hy⟩ := hgD v
    rw [v.ord_mul (zpow_ne_zero _ hf) (zpow_ne_zero _ hg), v.ord_zpow, v.ord_zpow, Nat.cast_mul]
    exact ⟨t * x + s * y, by linear_combination t * b * hx + s * a * hy + D v * hst⟩

theorem jacobiansAreDivisible (K : Type) [Field K] [NumberField K] :
    ∀ (F : Type) [Field F] [Algebra (AlgebraicClosure K) F] [IsFunctionField (AlgebraicClosure K) F]
      (D : Place (AlgebraicClosure K) F →₀ ℤ) (n : ℕ), 0 < n → (D.sum fun _ m => m) = 0 →
      ∃ f : F, f ≠ 0 ∧ ∀ v : Place (AlgebraicClosure K) F, (n : ℤ) ∣ v.ord f - D v :=
  exists_dvd_ord_sub_of_degree_zero _

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Gluing
