import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.FieldStatements
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerReadings.ReadingPrimitiveRootPowers
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusDegree.FrobeniusQuotient

noncomputable section

namespace PadicSections
namespace G

open HE

variable {K : Type} [Field K] (p l : ℕ) [hp : Fact p.Prime] (D : Datum K)

theorem kummer_character_value_eq (io : D.Om → Cl K) (hI : IsEquivariantConstantEmbedding p D io) (ch : ℕ → ℕ → D.Om → GK K → Cl K)
    (t : D.Om) (m : ℕ) (e1 : D.Om → RatFuncZModClosure p) (MD : ProfiniteCorrespondenceDatum (D.Km m).fixingSubgroup (RatFuncZModGaloisGroup p))
    (hStar : CoStar p l D io ch t m e1 MD) (b' : ℕ) (hb' : 1 ≤ b') (r k : ℕ)
    (hk : 0 < k) (hkr : k * r = Qb l D b' - 1) (ζ : RatFuncZModClosure p) (be : RatFuncZModGaloisGroup p → ZMod r) (w w' : RatFuncZModClosure p) (hw0 : w ≠ 0)
    (hw' : w' ^ k = w)
    (apply_eq_root_pow_mul : ∀ σ ∈ LevelConstantsFixingSubgroup p l D e1 m b', σ w = ζ ^ (be σ).val * w)
    (hconj : ∀ (g x : RatFuncZModGaloisGroup p), x ∈ LevelConstantsFixingSubgroup p l D e1 m b' → g * x * g⁻¹ ∈ LevelConstantsFixingSubgroup p l D e1 m b')
    (g : RatFuncZModGaloisGroup p) (P Q : Polynomial D.Om)
    (hPQ : ∀ n, P.coeff n ∈ LevelConstants p l D m b' ∧ Q.coeff n ∈ LevelConstants p l D m b')
    (hPt : P.eval t ≠ 0) (hQt : Q.eval t ≠ 0)
    (hrat : (cMapE1 p D e1 P).eval (cX p) / (cMapE1 p D e1 Q).eval (cX p) = g⁻¹ (w ^ r))
    (y : GK K) (x : RatFuncZModGaloisGroup p) (hyx : (y, x) ∈ PartnerPairLimitSetOfLevel p l D e1 t m b') (z : D.Om) (hz : z ∈ algebraicConstants p D)
    (hzy : io z = ch m b' (P.eval t / Q.eval t) y) :
    g ((e1 z) ^ k) = ζ ^ (be (g * x * g⁻¹)).val := by
  have hw'0 : w' ≠ 0 := by
    rintro rfl
    apply hw0
    rw [← hw']
    exact zero_pow hk.ne'
  have hpow : (g⁻¹ w') ^ (Qb l D b' - 1) =
      (cMapE1 p D e1 P).eval (cX p) / (cMapE1 p D e1 Q).eval (cX p) := by
    rw [hrat, ← map_pow, ← hkr, pow_mul, hw']
  have hg0 : g⁻¹ w' ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (g⁻¹).injective]; exact hw'0
  obtain ⟨z', hz', he, hch⟩ := hStar m b' le_rfl hb' y x hyx P Q hPQ hPt hQt (g⁻¹ w') hg0 hpow
  have hzz : z = z' := hI.1 hz hz' (hzy.trans hch)
  subst hzz
  have hx := (LevelConstantsFixedEval.mem_GLa_and_mem_CGUp_of_mem_partnerPairLimitSet p l D e1 t m b' y x hyx).2
  rw [he]
  exact kummer_quotient_pow_eq_primitiveRoot_pow g x w w' ζ k _ hw' hw0 (apply_eq_root_pow_mul _ (hconj g x hx))

end G
end PadicSections
