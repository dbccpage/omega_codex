import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.OrthonormalBases.TraceNormsKey
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.OrthonormalBases.UniformiserIndependence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.OrthonormalBases.Basic

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases

noncomputable section

open Polynomial

variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
  [IsAlgClosed L] [CharZero L]

omit [IsUltrametricDist L] [CompleteSpace L] [IsAlgClosed L] [CharZero L] in
theorem isIntegral_of_subfield_le {K' F : Subfield L} (hKF : K' ≤ F) {v : L} (h : IsIntegral K' v) :
    IsIntegral F v := by
  obtain ⟨P, hPm, hPv⟩ := h
  refine ⟨P.map (Subfield.inclusion hKF), hPm.map _, ?_⟩
  rw [eval₂_map]
  exact hPv

omit [IsUltrametricDist L] [CompleteSpace L] [IsAlgClosed L] [CharZero L] in
theorem exists_eq_sum_mul_pow_of_mem_adjoin (Ph0 : Subfield L) {vp : L} (hvp : IsIntegral Ph0 vp) {e : ℕ}
    (hdeg : (minpoly Ph0 vp).natDegree ≤ e) (c : L)
    (hc : c ∈ IntermediateField.adjoin Ph0 ({vp} : Set L)) :
    ∃ a : Fin e → L, (∀ i, a i ∈ Ph0) ∧ c = ∑ i, a i * vp ^ (i : ℕ) := by
  set pb := IntermediateField.adjoin.powerBasis hvp with hpb
  obtain ⟨f, hfd, hcf⟩ := pb.exists_eq_aeval ⟨c, hc⟩
  have hdim : pb.dim = (minpoly Ph0 vp).natDegree := IntermediateField.adjoin.powerBasis_dim hvp
  have hgen : ((pb.gen : IntermediateField.adjoin Ph0 ({vp} : Set L)) : L) = vp := by
    rw [hpb, IntermediateField.adjoin.powerBasis_gen]; rfl
  have hcL : c = aeval vp f := by
    have h1 := congrArg (fun z : IntermediateField.adjoin Ph0 ({vp} : Set L) => (z : L)) hcf
    simp only at h1
    rw [h1]
    have h2 := (Polynomial.aeval_algHom_apply (IntermediateField.val _) pb.gen f)
    simp only [IntermediateField.coe_val] at h2
    rw [← h2, hgen]
  refine ⟨fun i => (f.coeff i : L), fun i => (f.coeff i).2, ?_⟩
  rw [hcL, aeval_eq_sum_range' (n := e) (by omega)]
  rw [← Fin.sum_univ_eq_sum_range (fun i => f.coeff i • vp ^ i)]
  simp [Algebra.smul_def]
  rfl

omit [IsUltrametricDist L] [CompleteSpace L] [IsAlgClosed L] [CharZero L] in
theorem minpoly_deg_le {K' Ph0 : Subfield L} (hKP : K' ≤ Ph0) {vp : L} {e : ℕ}
    (hrel : ∃ a : Fin e → L, (∀ i, a i ∈ K') ∧ vp ^ e = ∑ i, a i * vp ^ (i : ℕ)) :
    (minpoly Ph0 vp).natDegree ≤ e := by
  classical
  obtain ⟨a, ha, hae⟩ := hrel
  set Q : Ph0[X] := X ^ e - ∑ i : Fin e, C (⟨a i, hKP (ha i)⟩ : Ph0) * X ^ (i : ℕ) with hQ
  have hlow : (∑ i : Fin e, C (⟨a i, hKP (ha i)⟩ : Ph0) * X ^ (i : ℕ)).degree < (X ^ e : Ph0[X]).degree := by
    rw [degree_X_pow]; exact degree_sum_fin_lt _
  have hQdeg : Q.degree = e := by rw [hQ, degree_sub_eq_left_of_degree_lt hlow, degree_X_pow]
  have hQ0 : Q ≠ 0 := by intro h; rw [h, degree_zero] at hQdeg; exact WithBot.bot_ne_coe hQdeg
  have hQv : aeval vp Q = 0 := by
    rw [hQ, map_sub, map_sum]
    simp only [map_mul, aeval_C, map_pow, aeval_X]
    rw [hae, sub_eq_zero]
    rfl
  have h := minpoly.degree_le_of_ne_zero Ph0 vp hQ0 hQv
  rw [hQdeg] at h
  exact natDegree_le_of_degree_le h

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases
