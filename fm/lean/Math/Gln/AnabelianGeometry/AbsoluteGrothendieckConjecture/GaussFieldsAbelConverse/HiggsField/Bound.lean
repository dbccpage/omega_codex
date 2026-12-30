import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.HiggsField.CoefficientVector
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.LocalHypotheses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.IndexBound

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.HiggsFieldBound

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.GaussFields.KummerTowerAverages AbsoluteGrothendieck.GaussFieldAbelConverse Polynomial Filter Topology

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem et_deg_le (S : gaussFieldSetting p CC) {x : CC} {F : Polynomial CC}
    (hG : GenOver S.FF0 (Subfield.closure ((S.FF0 : Set CC) ∪ {S.x})) x F) :
    F.natDegree ≤ S.F.natDegree := by
  have hxi := gaussFieldSetting_isIntegral_generator S
  have hxF : x ∈ S.FF := by
    rw [S.FF_eq, hG.2.2.2.2]
    exact Subfield.subset_closure (Or.inr rfl)
  have hxE : x ∈ (IntermediateField.adjoin S.FF0 {S.x} : Set CC) := by
    rw [← coe_FF_eq_adjoin_x]; exact hxF
  have := IntermediateField.adjoin.finiteDimensional hxi
  let xe : IntermediateField.adjoin S.FF0 {S.x} := ⟨x, hxE⟩
  have h1 : (minpoly S.FF0 xe).natDegree ≤
      Module.finrank S.FF0 (IntermediateField.adjoin S.FF0 {S.x}) := minpoly.natDegree_le xe
  rw [IntermediateField.minpoly_eq, IntermediateField.adjoin.finrank hxi] at h1
  have h1' : (minpoly S.FF0 x).natDegree ≤ (minpoly S.FF0 S.x).natDegree := h1
  have hl : S.F ∈ Polynomial.lifts (algebraMap S.FF0 CC) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨S.F.coeff n, (S.F_coeff n).1⟩, rfl⟩
  obtain ⟨q, hq, hqd, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl S.F_monic
  have h2 : (minpoly S.FF0 S.x).natDegree ≤ S.F.natDegree := by
    rw [← hqd]
    exact natDegree_le_natDegree
      (minpoly.min _ _ hqm (by rw [aeval_def, eval₂_eq_eval_map, hq, S.F_root]))
  have hxint : IsIntegral S.FF0 x :=
    (IntermediateField.isIntegral_iff (x := xe)).1 (IsIntegral.of_finite _ _)
  have h3 : F.natDegree ≤ (minpoly S.FF0 x).natDegree := by
    have := hG.2.2.2.1 ((minpoly S.FF0 x).map (algebraMap S.FF0 CC))
      ((Polynomial.map_ne_zero_iff (algebraMap S.FF0 CC).injective).2 (minpoly.ne_zero hxint))
      (fun n => by rw [coeff_map]; exact ((minpoly S.FF0 x).coeff n).2)
      (by rw [eval_map, ← aeval_def, minpoly.aeval])
    rwa [natDegree_map_eq_of_injective (algebraMap S.FF0 CC).injective] at this
  omega

theorem et_D_bound (hDS : IntegralGeneratorDifferentBound) (S : gaussFieldSetting p CC) {D : Fin S.g → CC → CC}
    (hD : isLogDerivations S D) (j : Fin S.g) {a : CC} (ha : a ∈ S.FF) :
    ‖D j a‖ ≤ (p : ℝ) ^ (9 * ((S.F.natDegree : ℝ) - 1)) * ‖a‖ := by
  have hC : S.C' ≤ S.FF0 := fun c hc => C'_le_FF0 S hc
  have hdense : closure {s : CC | isAlgebraicOverSubfield S.FF0 s} = Set.univ := by
    rw [← (dense_K S S.FF0 le_rfl).closure_eq]
    congr 1
    ext s
    show isAlgebraicOverSubfield S.FF0 s ↔ IsAlgebraic S.FF0 s
    rw [isAlgebraicOverSubfield_iff_isIntegral, isAlgebraic_iff_isIntegral]
  obtain ⟨x, F, hG, hF⟩ := hDS p CC S.C' S.FF0 S.x S.norm_p S.C'_algClosed hC
    (gaussFieldSetting_isClosed_baseField S) hdense (isAlgebraicOverSubfield_iff_isIntegral.2 (gaussFieldSetting_isIntegral_generator S))
  have hdeg := et_deg_le S hG
  have hGF : S.FF = Subfield.closure ((S.FF0 : Set CC) ∪ {x}) := S.FF_eq.trans hG.2.2.2.2
  let S' : gaussFieldSetting p CC :=
    { S with
      x := x
      F := F
      F_monic := hG.1
      F_coeff := hG.2.1
      F_root := hG.2.2.1
      F_min := hG.2.2.2.1
      FF_eq := hGF }
  obtain ⟨hbd, -, hde, -⟩ := logDerivationsBoundedCommuting_thm p CC S' D hD
  have h1 : ‖D j a‖ ≤ ‖S'.de‖⁻¹ ^ 3 * ‖a‖ := norm_derivation_le_inv_pow_three_mul (S := S') hde hbd j ha
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  have hpos : 0 < (p : ℝ) ^ (-(3 * ((F.natDegree : ℝ) - 1))) := Real.rpow_pos_of_pos hp0 _
  have hi : ‖S'.de‖⁻¹ ≤ (p : ℝ) ^ (3 * ((F.natDegree : ℝ) - 1)) := by
    have := inv_anti₀ hpos hF
    rw [Real.rpow_neg hp0.le, inv_inv] at this
    exact this
  have hm : (F.natDegree : ℝ) ≤ S.F.natDegree := by exact_mod_cast hdeg
  have hc : ‖S'.de‖⁻¹ ^ 3 ≤ (p : ℝ) ^ (9 * ((S.F.natDegree : ℝ) - 1)) := by
    calc ‖S'.de‖⁻¹ ^ 3 ≤ ((p : ℝ) ^ (3 * ((F.natDegree : ℝ) - 1))) ^ 3 := by
          gcongr
      _ = (p : ℝ) ^ (9 * ((F.natDegree : ℝ) - 1)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
          congr 1
          push_cast
          ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  calc ‖D j a‖ ≤ ‖S'.de‖⁻¹ ^ 3 * ‖a‖ := h1
    _ ≤ _ := by gcongr

theorem et_eta_bd (apply_eq_root_pow_mul : KummerStatement) (hDS : IntegralGeneratorDifferentBound) {S : gaussFieldSetting p CC} {ε : ℕ → CC}
    {r : Fin S.g → ℕ → CC} {κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]} {D : Fin S.g → CC → CC}
    (hK : isKummerData S ε r κ) (hD : isLogDerivations S D) {P : isometricAutFixing S.FF → ℤ_[p]} (hP : Hom S.FF P)
    (j : Fin S.g) : ‖eta S ε D P j‖ ≤ (p : ℝ) ^ (9 * ((S.F.natDegree : ℝ) - 1)) := by
  obtain ⟨β, x', hβ, he⟩ := et_beta hK hP
  obtain ⟨f, hf⟩ := apply_eq_root_pow_mul p CC S ε P hK.1 hP
  have ht := et_tendsto_beta hK hD hβ he hf j
  rw [et_eta_eq apply_eq_root_pow_mul hK hD hP hβ he]
  refine le_of_tendsto ht.norm (Filter.Eventually.of_forall fun k => ?_)
  obtain ⟨rf, κf, hf'⟩ := hf
  obtain ⟨hfk, hf0, -⟩ := hf' k
  rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hf0)]
  exact et_D_bound hDS S hD j hfk

end AbsoluteGrothendieck.GaussFieldAbelConverse.HiggsFieldBound

end
