import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerReadings.ReadingAdditive
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerReadings.RationalFunctionRepresentation
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.FrobeniusConjugation
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CharacterExistence.GoodValuation

noncomputable section

namespace PadicSections
namespace G

open HE

variable {K : Type} [Field K] {p l : ℕ} [hp : Fact p.Prime] {D : Datum K}

theorem constantEmbedding_smul {io : D.Om → Cl K} (hI : IsEquivariantConstantEmbedding p D io) {e1 : D.Om → RatFuncZModClosure p}
    (hE : IsConstantFieldEmbedding p D e1) (s : GK K) (a : ProfiniteInteger) (hs : CDegIs p s a) (γ : RatFuncZModGaloisGroup p) (hγ : CDegIs p γ a)
    (c : D.Om) (hc : c ∈ algebraicConstants p D) : e1 (s • c) = γ (e1 c) := by
  obtain ⟨N, hN, hcN⟩ := hc
  have hN' : 0 < N := hN
  have hio : io c ^ (p ^ N) = io c := by rw [← FrobeniusValueDerivation.constantsMap_pow p D io hI ⟨N, hN, hcN⟩, hcN]
  have he : e1 c ^ (p ^ N) = e1 c := by rw [← FrobeniusValueDerivation.e1_pow p D e1 hE ⟨N, hN, hcN⟩, hcN]
  set j := (a.1 ⟨N, hN'⟩).val
  have h1 : s • c = c ^ (p ^ j) := by
    apply hI.1 (GoodEvaluation.kOm_smul ⟨N, hN, hcN⟩ s) (FrobeniusValueDerivation.algebraicConstants_pow_mem p D ⟨N, hN, hcN⟩ _)
    rw [hI.2.2.2.2 s c ⟨N, hN, hcN⟩, FrobeniusValueDerivation.constantsMap_pow p D io hI ⟨N, hN, hcN⟩,
      hs ⟨N, hN'⟩ _ (hI.2.1 ⟨N, hN, hcN⟩) hio]
  rw [h1, FrobeniusValueDerivation.e1_pow p D e1 hE ⟨N, hN, hcN⟩, hγ ⟨N, hN'⟩ _ (hE.2.1 ⟨N, hN, hcN⟩) he]

theorem eval_map_smul_of_fixed (s : GK K) (P : Polynomial D.Om) (t : D.Om) (hst : s • t = t) :
    (P.map (MulSemiringAction.toRingHom (GK K) D.Om s)).eval t = s • P.eval t := by
  have h := Polynomial.hom_eval₂ P (RingHom.id D.Om) (MulSemiringAction.toRingHom (GK K) D.Om s) t
  rw [RingHom.comp_id] at h
  have : (MulSemiringAction.toRingHom (GK K) D.Om s) t = t := hst
  calc (P.map (MulSemiringAction.toRingHom (GK K) D.Om s)).eval t
      = P.eval₂ (MulSemiringAction.toRingHom (GK K) D.Om s) t := Polynomial.eval_map _ _
    _ = P.eval₂ (MulSemiringAction.toRingHom (GK K) D.Om s)
          ((MulSemiringAction.toRingHom (GK K) D.Om s) t) := by rw [this]
    _ = _ := h.symm
    _ = s • P.eval t := rfl

theorem eval_map_galois_X (γ : RatFuncZModGaloisGroup p) (f : Polynomial (RatFuncZModClosure p)) :
    (f.map (γ : RatFuncZModClosure p →+* RatFuncZModClosure p)).eval (cX p) = γ (f.eval (cX p)) := by
  have h := Polynomial.hom_eval₂ f (RingHom.id (RatFuncZModClosure p)) (γ : RatFuncZModClosure p →+* RatFuncZModClosure p) (cX p)
  rw [RingHom.comp_id] at h
  have hX : (γ : RatFuncZModClosure p →+* RatFuncZModClosure p) (cX p) = cX p := γ.commutes _
  rw [Polynomial.eval_map, ← hX, ← h, hX]
  rfl

theorem cMapE1_map_eq_map {io : D.Om → Cl K} (hI : IsEquivariantConstantEmbedding p D io) {e1 : D.Om → RatFuncZModClosure p}
    (hE : IsConstantFieldEmbedding p D e1) (he0 : e1 0 = 0) (s : GK K) (a : ProfiniteInteger) (hs : CDegIs p s a) (γ : RatFuncZModGaloisGroup p)
    (hγ : CDegIs p γ a) (P : Polynomial D.Om) (hP : ∀ n, P.coeff n ∈ algebraicConstants p D) :
    cMapE1 p D e1 (P.map (MulSemiringAction.toRingHom (GK K) D.Om s)) =
      (cMapE1 p D e1 P).map (γ : RatFuncZModClosure p →+* RatFuncZModClosure p) := by
  ext n
  rw [coeff_map_constantEmbedding p D e1 he0, Polynomial.coeff_map, Polynomial.coeff_map,
    coeff_map_constantEmbedding p D e1 he0]
  exact constantEmbedding_smul hI hE s a hs γ hγ _ (hP n)

variable {io : D.Om → Cl K} {ch : ℕ → ℕ → D.Om → GK K → Cl K} {t : D.Om} {m : ℕ}
  {e1 : D.Om → RatFuncZModClosure p} {MD : ProfiniteCorrespondenceDatum (D.Km m).fixingSubgroup (RatFuncZModGaloisGroup p)} {b' r k : ℕ} {ζ : RatFuncZModClosure p}
  {be : RatFuncZModGaloisGroup p → ZMod r} {w w' : RatFuncZModClosure p}

theorem character_conj_partner_conj (S : KummerCharSetting p l D io ch t m e1 MD b' r k ζ be w w') (hKo : EmbeddingWithCharacters p l D io ch)
    (htm : t ∈ D.Omm m) (hO : OmAx l D) (s : GK K) (hsK : s ∈ (D.Km m).fixingSubgroup)
    (a : ProfiniteInteger) (hs : CDegIs p s a) (γ : RatFuncZModGaloisGroup p) (hγ : CDegIs p γ a) (g : RatFuncZModGaloisGroup p)
    (P Q : Polynomial D.Om) (hPQ : ∀ n, P.coeff n ∈ LevelConstants p l D m b' ∧ Q.coeff n ∈ LevelConstants p l D m b')
    (hPt : P.eval t ≠ 0) (hQt : Q.eval t ≠ 0)
    (hrat : (cMapE1 p D e1 P).eval (cX p) / (cMapE1 p D e1 Q).eval (cX p) = g⁻¹ (w ^ r))
    (y : GK K) (x x' : RatFuncZModGaloisGroup p) (hyx : (y, x) ∈ PartnerPairLimitSetOfLevel p l D e1 t m b')
    (hyx' : (s * y * s⁻¹, x') ∈ PartnerPairLimitSetOfLevel p l D e1 t m b') :
    be ((g * γ⁻¹) * x' * (g * γ⁻¹)⁻¹) = be (g * x * g⁻¹) := by
  haveI : NeZero r := ⟨S.hr.ne_zero⟩
  set φ := MulSemiringAction.toRingHom (GK K) D.Om s with hφ
  have hst : s • t = t := hO.2.2.2.2.2.2.2.2.1 m s hsK t htm
  have he0 : e1 0 = 0 := by
    have h0 : (0 : D.Om) ∈ algebraicConstants p D := ⟨1, le_rfl, zero_pow (pow_pos hp.out.pos 1).ne'⟩
    have h := (S.hE.2.2.2 0 h0 0 h0).1
    rw [add_zero] at h
    simpa using h
  have hPQ' : ∀ n, (P.map φ).coeff n ∈ LevelConstants p l D m b' ∧ (Q.map φ).coeff n ∈ LevelConstants p l D m b' := by
    intro n
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    exact ⟨⟨smul_mem_levelField hO s (hPQ n).1.1, GoodEvaluation.kOm_smul (hPQ n).1.2 s⟩,
      ⟨smul_mem_levelField hO s (hPQ n).2.1, GoodEvaluation.kOm_smul (hPQ n).2.2 s⟩⟩
  have hPt' : (P.map φ).eval t ≠ 0 := by
    rw [eval_map_smul_of_fixed s P t hst]
    exact fun h => hPt ((map_eq_zero_iff φ φ.injective).1 h)
  have hQt' : (Q.map φ).eval t ≠ 0 := by
    rw [eval_map_smul_of_fixed s Q t hst]
    exact fun h => hQt ((map_eq_zero_iff φ φ.injective).1 h)
  have hrat' : (cMapE1 p D e1 (P.map φ)).eval (cX p) / (cMapE1 p D e1 (Q.map φ)).eval (cX p) =
      (g * γ⁻¹)⁻¹ (w ^ r) := by
    rw [cMapE1_map_eq_map S.hI S.hE he0 s a hs γ hγ P (fun n => (hPQ n).1.2),
      cMapE1_map_eq_map S.hI S.hE he0 s a hs γ hγ Q (fun n => (hPQ n).2.2), eval_map_galois_X, eval_map_galois_X,
      ← map_div₀, hrat, mul_inv_rev, inv_inv, AlgEquiv.mul_apply]
  obtain ⟨z, hz, hzc, hzv⟩ := exists_const_kummer_value_eq_pow S g P Q hPQ hPt hQt hrat y x hyx
  obtain ⟨z'', hz'', hzc'', hzv''⟩ :=
    exists_const_kummer_value_eq_pow S (g * γ⁻¹) (P.map φ) (Q.map φ) hPQ' hPt' hQt' hrat' (s * y * s⁻¹) x' hyx'
  have hLf : P.eval t / Q.eval t ∈ LevelCompositumField l D m b' :=
    (LevelCompositumField l D m b').div_mem
      (eval_mem_subfield_of_coeff_mem₃ D (LevelCompositumField l D m b') P (fun n => (hPQ n).1.1) t (le_sup_left (a := D.Omm m) htm))
      (eval_mem_subfield_of_coeff_mem₃ D (LevelCompositumField l D m b') Q (fun n => (hPQ n).2.1) t (le_sup_left (a := D.Omm m) htm))
  have heqv := hKo.2.2.2.1 m b' S.hb' _ hLf (div_ne_zero hPt hQt) s y
    (LevelConstantsFixedEval.mem_GLa_and_mem_CGUp_of_mem_partnerPairLimitSet p l D e1 t m b' _ _ hyx).1
  have hsm : s • (P.eval t / Q.eval t) = (P.map φ).eval t / (Q.map φ).eval t := by
    rw [eval_map_smul_of_fixed s P t hst, eval_map_smul_of_fixed s Q t hst]
    exact map_div₀ φ _ _
  rw [hsm] at heqv
  have hzz : z'' = s • z := by
    apply S.hI.1 hz'' (GoodEvaluation.kOm_smul hz s)
    rw [hzc'', heqv, ← hzc, S.hI.2.2.2.2 s z hz]
  rw [hzz, constantEmbedding_smul S.hI S.hE s a hs γ hγ z hz, ← map_pow, AlgEquiv.mul_apply,
    ← AlgEquiv.mul_apply γ⁻¹ γ, inv_mul_cancel, AlgEquiv.one_apply, hzv] at hzv''
  exact primitiveRoot_pow_val_injective₂ S.hζ _ _ hzv''.symm

end G
end PadicSections
