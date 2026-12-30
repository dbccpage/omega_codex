import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerDatum.RationalFunctionForm

noncomputable section

namespace PadicSections
namespace G
namespace KummerCharacterFamilies

variable {K : Type} [Field K]

def LR (K : Type) [Field K] (l : ℕ) : Subgroup (HE.Cl K)ˣ where
  carrier := {u | ∃ j : ℕ, u ^ (l ^ j) = 1}
  one_mem' := ⟨0, one_pow _⟩
  mul_mem' := by
    rintro a b ⟨i, hi⟩ ⟨j, hj⟩
    refine ⟨i + j, ?_⟩
    rw [mul_pow, pow_add, pow_mul, hi, one_pow, mul_comm (l ^ i), pow_mul, hj, one_pow, one_mul]
  inv_mem' := by
    rintro a ⟨i, hi⟩
    exact ⟨i, by rw [inv_pow, hi, inv_one]⟩

abbrev Fam (K : Type) [Field K] (l : ℕ) : Type := ℕ → HE.GK K → LR K l

def LocallyTorsionFamilies (K : Type) [Field K] (p l : ℕ) : Subgroup (Fam K l) where
  carrier := {f | ∃ n : ℕ, 1 ≤ n ∧ ∃ U : Set (HE.GK K), IsOpen U ∧ (1 : HE.GK K) ∈ U ∧
    ∀ b, 1 ≤ b → ∀ g ∈ U, g ∈ HE.barPart (K := K) p ⊤ → f b g ^ n = 1}
  one_mem' := ⟨1, le_rfl, Set.univ, isOpen_univ, trivial, fun _ _ _ _ _ => by simp⟩
  mul_mem' := by
    rintro a c ⟨n, hn, U, hU, h1, hf⟩ ⟨n', hn', U', hU', h1', hf'⟩
    refine ⟨n * n', Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)),
      U ∩ U', hU.inter hU', ⟨h1, h1'⟩, fun b hb g hg hgb => ?_⟩
    rw [Pi.mul_apply, Pi.mul_apply, mul_pow, pow_mul, hf b hb g hg.1 hgb, one_pow, mul_comm n,
      pow_mul, hf' b hb g hg.2 hgb, one_pow, one_mul]
  inv_mem' := by
    rintro a ⟨n, hn, U, hU, h1, hf⟩
    exact ⟨n, hn, U, hU, h1, fun b hb g hg hgb => by rw [Pi.inv_apply, Pi.inv_apply, inv_pow,
      hf b hb g hg hgb, inv_one]⟩

abbrev FamiliesModLocallyTorsion (K : Type) [Field K] (p l : ℕ) : Type := Fam K l ⧸ LocallyTorsionFamilies K p l

def guard (l : ℕ) (v : HE.Cl K) : LR K l :=
  haveI := Classical.propDecidable (v ≠ 0 ∧ ∃ j : ℕ, v ^ (l ^ j) = 1)
  if h : v ≠ 0 ∧ ∃ j : ℕ, v ^ (l ^ j) = 1 then
    ⟨Units.mk0 v h.1, by obtain ⟨j, hj⟩ := h.2; exact ⟨j, Units.ext (by simpa using hj)⟩⟩
  else 1

def lpE (l : ℕ) (D : HE.Datum K) (b : ℕ) : ℕ :=
  (HE.Qb l D b - 1) / l ^ padicValNat l (HE.Qb l D b - 1)

def rt (l : ℕ) (D : HE.Datum K) (b : ℕ) (y : HE.Cl K) : HE.Cl K :=
  if h : 0 < HE.Qb l D b - 1 then Classical.choose (IsAlgClosed.exists_pow_nat_eq y h) else 1

def brF (l : ℕ) (D : HE.Datum K) (y : HE.Cl K) : Fam K l := fun b g =>
  guard l ((g (rt l D b y) / rt l D b y) ^ lpE l D b)

def primaryPartCharacterFamily (l : ℕ) (D : HE.Datum K) (ch : ℕ → ℕ → D.Om → HE.GK K → HE.Cl K) (m : ℕ) (x : D.Om) :
    Fam K l := fun b g => guard l (ch m b x g ^ lpE l D b)

end KummerCharacterFamilies

open KummerCharacterFamilies in
def ConstantOfTrivialKummerFamily : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D →
    ∀ y : HE.Cl K, y ≠ 0 → brF l D y ∈ LocallyTorsionFamilies K p l → y ∈ HE.kSet (K := K) p

open KummerCharacterFamilies in
def KummerZeroIffTrivialFamily : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m m' (x : D.Om), x ∈ D.Omm m → x ∈ D.Omm m' → x ≠ 0 →
      (HE.KummerClassVanishes p l D m x ↔ primaryPartCharacterFamily l D ch m' x ∈ LocallyTorsionFamilies K p l)

end G
end PadicSections
