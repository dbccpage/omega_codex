import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.PlaceCorrespondence.FunctionFields
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CompatibleCharacters.Statements
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.Main02
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.DegenerateKummerCase.FieldSizes
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.Evaluation
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.EvaluationMap

noncomputable section

namespace PadicSections
namespace G

open HE

def LevelPowerExponents.xi {K : Type} [Field K] (l : ℕ) (D : Datum K) (ch : ℕ → ℕ → D.Om → GK K → Cl K)
    (m : ℕ) (h : D.Om) : ℕ → GK K → Cl K :=
  fun c g => ch m (c + 1) h g ^ ((Qb l D (c + 1) - 1) / l ^ c)

theorem LevelPowerExponents.levPow {K : Type} [Field K] {p l : ℕ} {D : Datum K} {io : D.Om → Cl K}
    {ch : ℕ → ℕ → D.Om → GK K → Cl K} (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) [CharP D.Om p]
    (hO : OmAx l D) (hKo : EmbeddingWithCharacters p l D io ch) {m b b' e : ℕ} (hb : 1 ≤ b) (hbb : b ≤ b')
    {x : D.Om} (hx : x ∈ D.Omm m) (hx0 : x ≠ 0) {g : GK K}
    (hg : g ∈ barPart (K := K) p (D.Km m).fixingSubgroup) (he : l ^ e ∣ Qb l D b - 1) :
    ch m b x g ^ ((Qb l D b - 1) / l ^ e) = ch m b' x g ^ ((Qb l D b' - 1) / l ^ e) := by
  have hxL : x ∈ LevelCompositumField l D m b := (le_sup_left : D.Omm m ≤ LevelCompositumField l D m b) hx
  have hgb' := mem_levelGroup_of_mem_barPart p l D hp hl hpl m b' (le_trans hb hbb) g hg
  rw [← hKo.2.2.2.2.1 m b m b' hb le_rfl hbb x hxL hx0 g hgb', ← pow_mul,
    arith_a _ _ l e he (Qb_sub_one_dvd_of_le p l D hp hl hpl b b' hb hbb)
      (prime_pow_dvd_Qb_sub_one p l D hp hl hpl hO b hb).1 hl.pos]

theorem LevelPowerExponents.divMulL (A l c : ℕ) (hl : 0 < l) (h : l ^ (c + 1) ∣ A) :
    A / l ^ (c + 1) * l = A / l ^ c := by
  obtain ⟨t, rfl⟩ := h
  rw [Nat.mul_div_cancel_left _ (pow_pos hl _), pow_succ, mul_assoc,
    Nat.mul_div_cancel_left _ (pow_pos hl _), mul_comm]

theorem LevelPowerExponents.powOne {M : Type} [Monoid M] {x : M} {a b : ℕ} (h : x ^ a = 1) (hab : a ∣ b) :
    x ^ b = 1 := by
  obtain ⟨k, rfl⟩ := hab
  rw [pow_mul, h, one_pow]

end G
end PadicSections

end
