import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussProlongation.MinpolyCoefficients
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section
variable {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ]

theorem residueField_isAlgebraicOverFiniteField (b : ConstantFieldWithResidueMap l Ω κ) : PadicSections.V.IsAlgebraicOverFiniteField κ := by
  intro x
  obtain ⟨c, rfl⟩ := b.ok.2.1 x
  have hz : IsAlgebraic ℚ_[l] (b.j c) := (b.ok.2.2.2 _).1 ⟨c, rfl⟩
  have h1 : ‖b.j c‖ ≤ 1 := (b.ok.2.2.1 c).1 c.2
  have hco := norm_minpoly_coeff_le_one₂ (b.j c) hz h1
  set P := minpoly ℚ_[l] (b.j c) with hP
  have hl : P.map (algebraMap ℚ_[l] ℂ_[l]) ∈ lifts (b.j.comp b.O.subtype) := by
    rw [lifts_iff_coeff_lifts]; intro n; rw [coeff_map]
    obtain ⟨d, hd⟩ := (b.ok.2.2.2 _).2 (isAlgebraic_algebraMap (P.coeff n))
    refine ⟨⟨d, (b.ok.2.2.1 d).2 ?_⟩, hd⟩
    rw [hd, norm_algebraMap']; exact hco n
  obtain ⟨Q, hQ, -, hQm⟩ := lifts_and_natDegree_eq_and_monic hl ((minpoly.monic hz.isIntegral).map _)
  have hQc : Q.eval c = 0 := by
    apply Subtype.ext; apply b.j.injective
    have e1 : (b.j.comp b.O.subtype) (Q.eval c) = (Q.map (b.j.comp b.O.subtype)).eval (b.j c) := by
      rw [eval_map]; exact (eval₂_at_apply _ _).symm
    have e2 : (P.map (algebraMap ℚ_[l] ℂ_[l])).eval (b.j c) = 0 := by
      rw [eval_map, ← aeval_def]; exact minpoly.aeval _ _
    simpa [hQ, e2] using e1
  have hZ : Q.map b.r ∈ lifts (Int.castRingHom κ) := by
    rw [lifts_iff_coeff_lifts]; intro n; rw [coeff_map]
    have hq : b.j (Q.coeff n) = algebraMap ℚ_[l] ℂ_[l] (P.coeff n) := by
      have := congrArg (fun p => p.coeff n) hQ; simpa [coeff_map] using this
    let x : ℤ_[l] := ⟨P.coeff n, hco n⟩
    refine ⟨(x.zmodRepr : ℤ), ?_⟩
    have hm : ‖x - (x.zmodRepr : ℤ_[l])‖ < 1 :=
      PadicInt.mem_nonunits.1 ((IsLocalRing.mem_maximalIdeal _).1 (PadicInt.sub_zmodRepr_mem x))
    have hk := residue_eq_zero_of_norm_lt_one₂ b (Q.coeff n - (x.zmodRepr : b.O)) (by
      have : b.j ((Q.coeff n - (x.zmodRepr : b.O) : b.O) : Ω) =
          algebraMap ℚ_[l] ℂ_[l] ((x - (x.zmodRepr : ℤ_[l]) : ℤ_[l]) : ℚ_[l]) := by
        have hx : ((x : ℚ_[l])) = P.coeff n := rfl
        rw [PadicInt.coe_sub, PadicInt.coe_natCast, hx, map_sub, map_natCast, ← hq]
        push_cast; rw [map_sub, map_natCast]
      rw [this, norm_algebraMap', ← PadicInt.norm_def]; exact hm)
    rw [map_sub, sub_eq_zero] at hk
    simp [hk]
  obtain ⟨q, hqmap, -, hqm⟩ := lifts_and_natDegree_eq_and_monic hZ (hQm.map _)
  refine ⟨q, hqm, ?_⟩
  have : (Q.map b.r).eval (b.r c) = 0 := by
    rw [eval_map, eval₂_at_apply, hQc, map_zero]
  rw [← hqmap, eval_map] at this
  simpa [algebraMap_int_eq, eval₂_eq_eval_map] using this

theorem residueFieldCharAlgebraic_holds : ResidueFieldCharAlgebraic := fun _ _ _ _ _ _ b => ⟨residueDatum_charP b, residueField_isAlgebraicOverFiniteField b⟩
end
end PadicSections.G.LocalCurveModels
