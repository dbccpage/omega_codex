import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.IndexPStep.NoPthRoot
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.IndexPStep.CoordinateInversion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.IndexPStep.TransformedLawTriangular
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.IndexPStep.CharacterInCoordinates

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPowerSeries

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem st_Step : PrincipalUnitNormalForm p → AdditivePolynomialReduction p → ScaledPthPowerStep p → CharPPolynomialMapStep p → TriangularSubstitutionAutomorphism → PolynomialSpanOverAdditiveSubring p →
    FreenessStatement p → StepProperties p := by
  intro hA hQ hB hC hPA hPD hFr K _ _ _ _ _ g Z F E ps hpn hZ hL hT hE1 hEa hps hps1 hEp hEn
  have pr : p.Prime := Fact.out
  have h0F : ∀ i, constantCoeff (F i) = 0 := fun i => (hT i).2.2.1
  have hs := hZ.hasSubst
  obtain ⟨hnr, cps⟩ := st_noRoot hZ hE1 hEp hEn
  obtain ⟨q, f, β, hq, hq0, hq1, hβp, hβ, hf, hf0, hf1, hbad, hpsq⟩ :=
    hA K g ps hpn hps cps hps1 hnr
  obtain ⟨q', hq', hqq, hq1'⟩ := exists_inv hq hq1
  have hq1'' : gn (q' - 1) < 1 := hq1' ▸ hq1
  have hpos : 0 < ‖(p : K)‖ := by rw [hpn]; exact inv_pos.2 (Nat.cast_pos.2 pr.pos)
  have hβ0 : β ≠ 0 := by
    intro h
    rw [h, norm_zero, zero_pow (by have := pr.two_le; omega)] at hβp
    linarith
  have hlaw := st_psLaw hZ hL h0F hEa hEp
  obtain ⟨η, hη, hη1, hH, hgn⟩ := exists_gaussNorm_additive_defect_sub_lt_one hB hT hβp hβ hq hq1 hq' hq1'' hf hf1.le hpsq hqq hlaw
  have hp1 : ‖(p : K)‖ < 1 := by
    rw [hpn]; exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 pr.one_lt)
  obtain ⟨r⟩ := exists_red hp1
  obtain ⟨fb, Fb, ηb, j, κ, φ, hfb, hFb, hηb, hTP, hκ, hfbe, hφ, hηs⟩ :=
    exists_isRed_triangular_shape r hC hZ hL hT hf hf1 hbad hη hη1 hβp hgn
  rw [hfbe] at hfb
  obtain ⟨B₀, -, -, hB0e, hyp88⟩ := st_B0 r hFr hPA hf0 hfb hκ hφ
  have hU0 : ∀ i, constantCoeff
      (Function.update (X : Fin g → MvPowerSeries (Fin g) K) j f i) = 0 := by
    intro i
    by_cases h : i = j
    · subst h; simpa using hf0
    · simp [Function.update_of_ne h]
  have hB00 : constantCoeff B₀ = 0 := by
    have h := congrArg constantCoeff hB0e
    rwa [constantCoeff_subst_of_zero hU0, constantCoeff_X] at h
  have hcq' : constantCoeff q' = 1 := by
    have h := congrArg constantCoeff hqq
    rwa [map_mul, hq0, one_mul, map_one] at h
  have hZn0 : constantCoeff (C β⁻¹ * (E * subst Z q' - 1)) = 0 := by
    rw [map_mul, map_sub, map_mul, constantCoeff_subst_of_zero hZ.1, hE1, hcq']; simp
  have hQZ := scaledPthPowerSeries_eq_subst hs hβ0 hpsq hqq hEp
  have hcomp := st_newCoord hZ hf0 hZn0 hB0e hQZ
  have hAred := isRed_coordinateChange_update r hQ hβp hβ hφ hB00 hyp88
  have hZ'0 : ∀ i, constantCoeff (Function.update Z j (C β⁻¹ * (E * subst Z q' - 1)) i) = 0 := by
    intro i
    by_cases h : i = j
    · subst h; simpa using hZn0
    · simpa [Function.update_of_ne h] using hZ.1 i
  obtain ⟨hZ', -⟩ := coord_of_comp hZ hZ'0 (fun i => (hAred i).1) hcomp
  have hη0 : constantCoeff η = 0 := by
    have h := congrArg constantCoeff hH
    rw [map_sub, map_mul, map_mul, map_one, map_mul, constantCoeff_C] at h
    have e1 : constantCoeff (inL q) = 1 := by
      rw [inL, constantCoeff_subst_of_zero (fun _ => constantCoeff_X _), hq0]
    have e2 : constantCoeff (inR q) = 1 := by
      rw [inR, constantCoeff_subst_of_zero (fun _ => constantCoeff_X _), hq0]
    rw [e1, e2, constantCoeff_subst_of_zero h0F, hcq'] at h
    norm_num at h
    exact h.resolve_left hβ0
  obtain ⟨he1, he2, he3⟩ := st_e hZ hZ'0 (fun i => (hAred i).1) (fun i => (hAred i).2.1)
    (fun i => (hAred i).2.2.1) hcomp hβ0 hβ hq hq1 hqq (Function.update_self _ _ _)
  refine ⟨_, st_Fn (Function.update (X : Fin g → MvPowerSeries (Fin g) K) j
    (subst (Function.update (X : Fin g → MvPowerSeries (Fin g) K) j (ScaledPthPowerSeries p β (X j))) B₀)) F η β j,
    _, j, β, q', _, hZ', ?_, ?_, fun i => ⟨(hAred i).2.1, (hAred i).2.2.1,
    (hAred i).1, hcomp i⟩, he1, he2, he3, hβ0, hq', gaussNorm_le_one_of_sub_one_lt hq' hq1'',
    Function.update_self _ _ _, st_lastFree r hFr hPD hκ hφ (fun i => (hAred i).1)
      (fun i => (hAred i).2)⟩
  · exact st_newLaw hZ hL h0F hZ'0 (fun i => (hAred i).1) hcomp hβ0 (Function.update_self _ _ _)
      (fun i h => Function.update_of_ne h _ _) hEa hH hqq
  · exact st_newTri r hT hFb hTP (fun i => (hAred i).1) (fun i => (hAred i).2)
      (fun i h => Function.update_of_ne h _ _) (st_Abs p κ _ hφ) hηb hηs hη0 hβ0 hβ

end

end AbsoluteGrothendieck.UltrametricPolydiscs
