import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerReadings.ReadingKummerCharacter
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceLevels.ConstantFieldFinite

noncomputable section

namespace PadicSections
namespace G

open HE

variable {K : Type} [Field K] (p l : ℕ) [hp : Fact p.Prime] (D : Datum K)

theorem eval_mem_subfield_of_coeff_mem₃ (S : Subfield D.Om) (P : Polynomial D.Om) (hP : ∀ n, P.coeff n ∈ S)
    (t : D.Om) (ht : t ∈ S) : P.eval t ∈ S := by
  rw [Polynomial.eval_eq_sum_range]
  exact S.sum_mem fun i _ => S.mul_mem (hP i) (S.pow_mem ht i)

structure KummerCharSetting (io : D.Om → Cl K) (ch : ℕ → ℕ → D.Om → GK K → Cl K) (t : D.Om) (m : ℕ)
    (e1 : D.Om → RatFuncZModClosure p) (MD : ProfiniteCorrespondenceDatum (D.Km m).fixingSubgroup (RatFuncZModGaloisGroup p)) (b' r k : ℕ) (ζ : RatFuncZModClosure p)
    (be : RatFuncZModGaloisGroup p → ZMod r) (w w' : RatFuncZModClosure p) : Prop where
  hI : IsEquivariantConstantEmbedding p D io
  hE : IsConstantFieldEmbedding p D e1
  hStar : CoStar p l D io ch t m e1 MD
  hb' : 1 ≤ b'
  hk : 0 < k
  hkr : k * r = Qb l D b' - 1
  hr : r.Prime
  hζ : IsPrimitiveRoot ζ r
  hw0 : w ≠ 0
  hw' : w' ^ k = w
  apply_eq_root_pow_mul : ∀ σ ∈ LevelConstantsFixingSubgroup p l D e1 m b', σ w = ζ ^ (be σ).val * w
  hconj : ∀ (g x : RatFuncZModGaloisGroup p), x ∈ LevelConstantsFixingSubgroup p l D e1 m b' → g * x * g⁻¹ ∈ LevelConstantsFixingSubgroup p l D e1 m b'

variable {p l D}
variable {io : D.Om → Cl K} {ch : ℕ → ℕ → D.Om → GK K → Cl K} {t : D.Om} {m : ℕ}
  {e1 : D.Om → RatFuncZModClosure p} {MD : ProfiniteCorrespondenceDatum (D.Km m).fixingSubgroup (RatFuncZModGaloisGroup p)} {b' r k : ℕ} {ζ : RatFuncZModClosure p}
  {be : RatFuncZModGaloisGroup p → ZMod r} {w w' : RatFuncZModClosure p}

theorem exists_const_kummer_value_eq_pow (S : KummerCharSetting p l D io ch t m e1 MD b' r k ζ be w w') (g : RatFuncZModGaloisGroup p)
    (P Q : Polynomial D.Om) (hPQ : ∀ n, P.coeff n ∈ LevelConstants p l D m b' ∧ Q.coeff n ∈ LevelConstants p l D m b')
    (hPt : P.eval t ≠ 0) (hQt : Q.eval t ≠ 0)
    (hrat : (cMapE1 p D e1 P).eval (cX p) / (cMapE1 p D e1 Q).eval (cX p) = g⁻¹ (w ^ r))
    (y : GK K) (x : RatFuncZModGaloisGroup p) (hyx : (y, x) ∈ PartnerPairLimitSetOfLevel p l D e1 t m b') :
    ∃ z ∈ algebraicConstants p D, io z = ch m b' (P.eval t / Q.eval t) y ∧
      g ((e1 z) ^ k) = ζ ^ (be (g * x * g⁻¹)).val := by
  have hw'0 : w' ≠ 0 := by
    rintro rfl; apply S.hw0; rw [← S.hw']; exact zero_pow S.hk.ne'
  have hpow : (g⁻¹ w') ^ (Qb l D b' - 1) =
      (cMapE1 p D e1 P).eval (cX p) / (cMapE1 p D e1 Q).eval (cX p) := by
    rw [hrat, ← map_pow, ← S.hkr, pow_mul, S.hw']
  have hg0 : g⁻¹ w' ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (g⁻¹).injective]; exact hw'0
  obtain ⟨z, hz, -, hch⟩ := S.hStar m b' le_rfl S.hb' y x hyx P Q hPQ hPt hQt (g⁻¹ w') hg0 hpow
  exact ⟨z, hz, hch.symm, kummer_character_value_eq p l D io S.hI ch t m e1 MD S.hStar b' S.hb' r k S.hk S.hkr ζ be
    w w' S.hw0 S.hw' S.apply_eq_root_pow_mul S.hconj g P Q hPQ hPt hQt hrat y x hyx z hz hch.symm⟩

theorem character_conj_eq_of_partners (S : KummerCharSetting p l D io ch t m e1 MD b' r k ζ be w w') (g : RatFuncZModGaloisGroup p)
    (P Q : Polynomial D.Om) (hPQ : ∀ n, P.coeff n ∈ LevelConstants p l D m b' ∧ Q.coeff n ∈ LevelConstants p l D m b')
    (hPt : P.eval t ≠ 0) (hQt : Q.eval t ≠ 0)
    (hrat : (cMapE1 p D e1 P).eval (cX p) / (cMapE1 p D e1 Q).eval (cX p) = g⁻¹ (w ^ r))
    (y : GK K) (x x' : RatFuncZModGaloisGroup p) (hyx : (y, x) ∈ PartnerPairLimitSetOfLevel p l D e1 t m b')
    (hyx' : (y, x') ∈ PartnerPairLimitSetOfLevel p l D e1 t m b') : be (g * x * g⁻¹) = be (g * x' * g⁻¹) := by
  haveI : NeZero r := ⟨S.hr.ne_zero⟩
  obtain ⟨z, hz, hzc, hzv⟩ := exists_const_kummer_value_eq_pow S g P Q hPQ hPt hQt hrat y x hyx
  obtain ⟨z', hz', hzc', hzv'⟩ := exists_const_kummer_value_eq_pow S g P Q hPQ hPt hQt hrat y x' hyx'
  have : z = z' := S.hI.1 hz hz' (hzc.trans hzc'.symm)
  subst this
  exact primitiveRoot_pow_val_injective₂ S.hζ _ _ (hzv.symm.trans hzv')

theorem character_conj_add_of_partners_mul [CharP D.Om p] (S : KummerCharSetting p l D io ch t m e1 MD b' r k ζ be w w')
    (hKo : EmbeddingWithCharacters p l D io ch) (htm : t ∈ D.Omm m) (g : RatFuncZModGaloisGroup p)
    (P Q : Polynomial D.Om) (hPQ : ∀ n, P.coeff n ∈ LevelConstants p l D m b' ∧ Q.coeff n ∈ LevelConstants p l D m b')
    (hPt : P.eval t ≠ 0) (hQt : Q.eval t ≠ 0)
    (hrat : (cMapE1 p D e1 P).eval (cX p) / (cMapE1 p D e1 Q).eval (cX p) = g⁻¹ (w ^ r))
    (y₁ y₂ : GK K) (x₁ x₂ x₃ : RatFuncZModGaloisGroup p) (h₁ : (y₁, x₁) ∈ PartnerPairLimitSetOfLevel p l D e1 t m b')
    (h₂ : (y₂, x₂) ∈ PartnerPairLimitSetOfLevel p l D e1 t m b') (h₃ : (y₁ * y₂, x₃) ∈ PartnerPairLimitSetOfLevel p l D e1 t m b') :
    be (g * x₃ * g⁻¹) = be (g * x₁ * g⁻¹) + be (g * x₂ * g⁻¹) := by
  haveI : NeZero r := ⟨S.hr.ne_zero⟩
  obtain ⟨z₁, hz₁, hc₁, hv₁⟩ := exists_const_kummer_value_eq_pow S g P Q hPQ hPt hQt hrat _ _ h₁
  obtain ⟨z₂, hz₂, hc₂, hv₂⟩ := exists_const_kummer_value_eq_pow S g P Q hPQ hPt hQt hrat _ _ h₂
  obtain ⟨z₃, hz₃, hc₃, hv₃⟩ := exists_const_kummer_value_eq_pow S g P Q hPQ hPt hQt hrat _ _ h₃
  have hLf : P.eval t / Q.eval t ∈ LevelCompositumField l D m b' :=
    (LevelCompositumField l D m b').div_mem
      (eval_mem_subfield_of_coeff_mem₃ D (LevelCompositumField l D m b') P (fun n => (hPQ n).1.1) t (le_sup_left (a := D.Omm m) htm))
      (eval_mem_subfield_of_coeff_mem₃ D (LevelCompositumField l D m b') Q (fun n => (hPQ n).2.1) t (le_sup_left (a := D.Omm m) htm))
  have hmul := (hKo.2.1 m b' S.hb' _ hLf (div_ne_zero hPt hQt)).1 y₁
    (LevelConstantsFixedEval.mem_GLa_and_mem_CGUp_of_mem_partnerPairLimitSet p l D e1 t m b' _ _ h₁).1 y₂ (LevelConstantsFixedEval.mem_GLa_and_mem_CGUp_of_mem_partnerPairLimitSet p l D e1 t m b' _ _ h₂).1
  have hz12 : z₁ * z₂ ∈ algebraicConstants p D := (LevelConstantsFiniteness.constantsSubfield p D).mul_mem hz₁ hz₂
  have h3 : z₃ = z₁ * z₂ := by
    apply S.hI.1 hz₃ hz12
    rw [hc₃, hmul, ← hc₁, ← hc₂, (S.hI.2.2.2.1 _ hz₁ _ hz₂).2]
  have hv : ζ ^ (be (g * x₃ * g⁻¹)).val = ζ ^ (be (g * x₁ * g⁻¹)).val * ζ ^ (be (g * x₂ * g⁻¹)).val := by
    rw [← hv₃, ← hv₁, ← hv₂, h3, (S.hE.2.2.2 _ hz₁ _ hz₂).2, mul_pow, map_mul]
  apply primitiveRoot_pow_val_injective₂ S.hζ
  rw [hv, primitiveRoot_pow_val_add₄ S.hζ]

theorem character_conj_eq_zero_of_eq_one (S : KummerCharSetting p l D io ch t m e1 MD b' r k ζ be w w') (g : RatFuncZModGaloisGroup p)
    (P Q : Polynomial D.Om) (hPQ : ∀ n, P.coeff n ∈ LevelConstants p l D m b' ∧ Q.coeff n ∈ LevelConstants p l D m b')
    (hPt : P.eval t ≠ 0) (hQt : Q.eval t ≠ 0)
    (hrat : (cMapE1 p D e1 P).eval (cX p) / (cMapE1 p D e1 Q).eval (cX p) = g⁻¹ (w ^ r))
    (y : GK K) (x : RatFuncZModGaloisGroup p) (hyx : (y, x) ∈ PartnerPairLimitSetOfLevel p l D e1 t m b')
    (hone : ch m b' (P.eval t / Q.eval t) y = 1) : be (g * x * g⁻¹) = 0 := by
  haveI : NeZero r := ⟨S.hr.ne_zero⟩
  obtain ⟨z, hz, hzc, hzv⟩ := exists_const_kummer_value_eq_pow S g P Q hPQ hPt hQt hrat y x hyx
  have h1 : (1 : D.Om) ∈ algebraicConstants p D := ⟨1, le_rfl, one_pow _⟩
  have : z = 1 := S.hI.1 hz h1 (by rw [hzc, hone, S.hI.2.2.1])
  subst this
  apply primitiveRoot_pow_val_injective₂ S.hζ
  rw [← hzv, S.hE.2.2.1, one_pow, map_one, ZMod.val_zero, pow_zero]

end G
end PadicSections
