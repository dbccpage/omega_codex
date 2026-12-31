import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.BaseField
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.StatementNotation

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Norm
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem MvPolynomial

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} (s : SrcAtEveryPrime z)

def thetaBaseField₂AtEveryPrime : Subfield s.G.CC := initialGaussSubfield s.G

theorem constants_mem_thetaBaseField₂_atEveryPrime {c : s.G.CC} (hc : c ∈ s.G.C') : c ∈ thetaBaseField₂AtEveryPrime s :=
  Subfield.subset_closure (Or.inl hc)

theorem theta_mem_thetaBaseField₂_atEveryPrime (j : Fin (M.d + 1)) : s.G.θ (Fin.castAdd M.e j) ∈ thetaBaseField₂AtEveryPrime s :=
  Subfield.subset_closure (Or.inr ⟨j, rfl⟩)

theorem base_constants_mem_thetaBaseField_atEveryPrime {c : s.G.CC} (hc : c ∈ s.S.C) : c ∈ thetaBaseField₂AtEveryPrime s := by
  apply constants_mem_thetaBaseField₂_atEveryPrime
  obtain ⟨x, rfl⟩ := (s.O.memIffMemRangeEmbedding c).1 hc
  rw [s.io_eq]
  exact (s.G.memIffMemRangeEmbedding _).2 ⟨x, rfl⟩

theorem radius_scalar_mem_thetaBaseField_atEveryPrime (l : Fin s.S.e) : s.S.vr' l ∈ thetaBaseField₂AtEveryPrime s := base_constants_mem_thetaBaseField_atEveryPrime s (s.S.K'_le_C (s.S.vr'_mem l))

theorem base_tau_mem_thetaBaseField_atEveryPrime (j : Fin (s.S.d + 1)) : s.S.ta j ∈ thetaBaseField₂AtEveryPrime s := by
  have e : j = Fin.cast (congrArg (· + 1) s.O.hd).symm (Fin.cast (congrArg (· + 1) s.O.hd) j) := by
    ext; simp
  rw [e, s.ta_eq]
  exact div_mem (theta_mem_thetaBaseField₂_atEveryPrime s _) (theta_mem_thetaBaseField₂_atEveryPrime s _)

theorem natCast_mem_thetaBaseField₂_atEveryPrime (k : ℕ) : (k : s.G.CC) ∈ thetaBaseField₂AtEveryPrime s := natCast_mem _ k

theorem thetaBaseField_le_gaussField₂_atEveryPrime : thetaBaseField₂AtEveryPrime s ≤ s.G.FF := by
  intro x hx
  have h : x ∈ Subfield.closure ((s.G.C' : Set s.G.CC) ∪ Set.range s.G.θ) := by
    refine (Subfield.closure_mono ?_) hx
    rintro y (hy | ⟨j, rfl⟩)
    · exact Or.inl hy
    · exact Or.inr ⟨_, rfl⟩
  have : x ∈ (s.G.FF : Set s.G.CC) := by rw [s.G.FF_eq]; exact subset_closure h
  exact this

theorem thetaBaseField_le_base_field_atEveryPrime : thetaBaseField₂AtEveryPrime s ≤ s.S.F' := s.hF ▸ thetaBaseField_le_gaussField₂_atEveryPrime s

theorem norm_eval_upsilon_eq_mvGaussNorm₂_atEveryPrime (P : MvPolynomial (Fin s.S.e) s.G.CC) (hP : ∀ I, P.coeff I ∈ thetaBaseField₂AtEveryPrime s) :
    ‖MvPolynomial.eval (fun l : Fin s.S.e => s.G.θ (Fin.natAdd (M.d + 1) (Fin.cast s.O.he l))) P‖ =
      mvGaussNorm P := by
  classical
  set e : Fin s.S.e ≃ Fin M.e := finCongr s.O.he
  have he : ∀ l, Fin.cast s.O.he l = e l := fun l => rfl
  have hinj : Function.Injective e := e.injective
  have hev : MvPolynomial.eval (fun l : Fin s.S.e => s.G.θ (Fin.natAdd (M.d + 1) (Fin.cast s.O.he l))) P =
      MvPolynomial.eval (fun l : Fin M.e => s.G.θ (Fin.natAdd (M.d + 1) l)) (rename e P) := by
    rw [eval_rename]; rfl
  have hco : ∀ m, (rename e P).coeff m = P.coeff (Finsupp.mapDomain e.symm m) := by
    intro m
    have : m = Finsupp.mapDomain e (Finsupp.mapDomain e.symm m) := by
      rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
    conv_lhs => rw [this]
    exact coeff_rename_mapDomain _ hinj _ _
  rw [hev, norm_eval_lastGaussVariables_eq_mvGaussNorm s.G (rename e P) (fun I => by rw [hco]; exact hP _)]
  apply le_antisymm
  · exact mvGaussNorm_le (mvGaussNorm_nonneg _) fun m => by (first | (unfold MvPolynomial.coeff at *; (rw [hco])) | ((repeat rewrite [← MvPolynomial.coeff]); (rw [hco])) | ((first | rewrite [hco] | (unfold MvPolynomial.coeff; rewrite [hco]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [hco]) | (have hh_ := hco; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @hco; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [hco] | simp only [hco] | skip); (try with_reducible rfl))); exact norm_coeff_le_mvGaussNorm _ _
  · refine mvGaussNorm_le (mvGaussNorm_nonneg _) fun m => ?_
    rw [← coeff_rename_mapDomain _ hinj]
    exact norm_coeff_le_mvGaussNorm _ _

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Norm

end
