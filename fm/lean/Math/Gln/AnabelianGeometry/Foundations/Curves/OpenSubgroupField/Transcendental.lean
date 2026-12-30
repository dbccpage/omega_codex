import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTower.Basic
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.Galois
import Gln.AnabelianGeometry.Foundations.Curves.OpenSubgroupField.IntegralConstants

noncomputable section
namespace PadicSections
namespace G

theorem isIntegral_int_of_pow_eq_self {R : Type} [CommRing R] (y : R) (N : ℕ) (hN : 1 < N) (h : y ^ N = y) :
    IsIntegral ℤ y := by
  refine ⟨Polynomial.X ^ N - Polynomial.X, Polynomial.monic_X_pow_sub ?_, ?_⟩
  · rw [Polynomial.degree_X]; exact_mod_cast hN
  · simp [h]

theorem one_lt_natCard_pow_of_one_le {ka : Type} [Field ka] [Finite ka] {n : ℕ} (hn : 1 ≤ n) :
    1 < Nat.card ka ^ n :=
  Nat.one_lt_pow (by omega) Finite.one_lt_card

theorem charP_algebraicClosure_ringChar_of_finite (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] :
    CharP (AlgebraicClosure K) (ringChar ka) :=
  charP_of_injective_ringHom ((algebraMap K (AlgebraicClosure K)).comp (algebraMap ka K)).injective _

section
variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] {l : ℕ}
  {H : Subgroup (Gal ka K l)} {k : Type} [Field k] [Algebra k (FixedFieldInfDelta H)]

theorem isIntegral_int_of_isConst (hk : TIsConst H k) (c : k) : IsIntegral ℤ c := by
  obtain ⟨n, hn, hy⟩ := (hk (algebraMap k (FixedFieldInfDelta H) c)).1 ⟨c, rfl⟩
  have h2 : (algebraMap k (FixedFieldInfDelta H) c) ^ (Nat.card ka ^ n) = algebraMap k (FixedFieldInfDelta H) c := by
    apply Subtype.ext; apply Subtype.ext; simpa using hy
  have h3 := isIntegral_int_of_pow_eq_self _ _ (one_lt_natCard_pow_of_one_le (ka := ka) hn) h2
  exact (isIntegral_algHom_iff ((algebraMap k (FixedFieldInfDelta H)).toIntAlgHom)
    (algebraMap k (FixedFieldInfDelta H)).injective).1 h3

theorem isConstM_of_isIntegral_int (a : FixedFieldInfDelta H) (ha : IsIntegral ℤ a) : IsConstM (a : M ka K l) := by
  haveI := charP_algebraicClosure_ringChar_of_finite ka K
  apply mem_constSet_of_isIntegral_int
  exact ha.map ((((algebraMap (M ka K l) (AlgebraicClosure K)).comp
    (algebraMap (FixedFieldInfDelta H) (M ka K l)))).toIntAlgHom)

theorem mem_range_algebraMap_fixedField_of_isAlgebraic (hk : TIsConst H k) (a : FixedFieldInfDelta H) (ha : IsAlgebraic k a) :
    a ∈ Set.range (algebraMap k (FixedFieldInfDelta H)) := by
  haveI : Algebra.IsIntegral ℤ k := ⟨isIntegral_int_of_isConst hk⟩
  exact (hk a).2 (isConstM_of_isIntegral_int a (isIntegral_trans a ha.isIntegral))

theorem transcendental_algebraMap_fixedField (hk : TIsConst H k) (x0 : K) (hx : Transcendental ka x0) :
    Transcendental k (algebraMap K (FixedFieldInfDelta H) x0) := by
  intro halg
  haveI : Algebra.IsIntegral ℤ k := ⟨isIntegral_int_of_isConst hk⟩
  obtain ⟨n, hn, hy⟩ := isConstM_of_isIntegral_int (H := H) _ (isIntegral_trans _ halg.isIntegral)
  have h2 : x0 ^ (Nat.card ka ^ n) = x0 := by
    apply (algebraMap K (AlgebraicClosure K)).injective
    simpa using hy
  exact hx (isIntegral_int_of_pow_eq_self _ _ (one_lt_natCard_pow_of_one_le (ka := ka) hn) h2).tower_top.isAlgebraic

end

end G
end PadicSections
