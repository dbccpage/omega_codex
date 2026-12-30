import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.Defs
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.Defs
open NumberField Matrix Module
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.C
namespace AdaptedBasis₂
open TwistedTraceFormula.C.MinorNorms
variable {N k l : ℕ}
section loc
theorem gramDet_inv_mul_eq_dual {E : Type} [Field E] (φ : E →+* ℂ) (g : GL (Fin N) ℂ) (M : Matrix (Fin N) (Fin k ⊕ Fin l) E)
    (L : Matrix (Fin k ⊕ Fin l) (Fin N) E) (h : M * L = 1) (h' : L * M = 1) (e0 : Fin k ⊕ Fin l ≃ Fin N) :
    auxiliaryConstruction₅ ((g⁻¹).val * (cM M).map φ) =
      (‖(g⁻¹).val.det‖ * ‖φ (M.submatrix e0 id).det‖) ^ 2 * auxiliaryConstruction₅ (g.valᵀ * (dL L).map φ) := by
  have h1 : M.map φ * L.map φ = 1 := by rw [← Matrix.map_mul, h]; simp
  have h2 : L.map φ * M.map φ = 1 := by rw [← Matrix.map_mul, h']; simp
  have := gramDet_jacobi_complementary_minor _ _ (mL g h1) (lM g h2) e0
  rw [cM_act, dL_mul_eq_transpose_mul, det_act, norm_mul] at this
  rw [RingHom.map_det]
  exact this
theorem maxMinorNorm_inv_mul_eq_dual {E F : Type} [Field E] [NormedField F] [IsUltrametricDist F] (φ : E →+* F) (g : GL (Fin N) F)
    (M : Matrix (Fin N) (Fin k ⊕ Fin l) E)
    (L : Matrix (Fin k ⊕ Fin l) (Fin N) E) (h : M * L = 1) (e0 : Fin k ⊕ Fin l ≃ Fin N) :
    muF ((g⁻¹).val * (cM M).map φ) =
      (‖(g⁻¹).val.det‖ * ‖φ (M.submatrix e0 id).det‖) * muF (g.valᵀ * (dL L).map φ) := by
  have h1 : M.map φ * L.map φ = 1 := by rw [← Matrix.map_mul, h]; simp
  have := maxMinorNorm_jacobi_complementary_minor _ _ (mL g h1) e0
  rw [cM_act, dL_mul_eq_transpose_mul, det_act, norm_mul] at this
  rw [RingHom.map_det]
  exact this
theorem norm_inv_det {F : Type} [NormedField F] (g : GL (Fin N) F) : ‖(g⁻¹).val.det‖ = ‖g.val.det‖⁻¹ := by
  have : (g⁻¹).val.det * g.val.det = 1 := by
    rw [← det_mul, ← Units.val_mul]; simp
  exact eq_inv_of_mul_eq_one_left (by rw [← norm_mul, this, norm_one])
end loc
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem rvG_apply (R : Type) [CommRing R] (Z : GL (Fin N) R) (a c : Fin N) :
    (rvG N R Z).val a c = Z.val a.rev c.rev := rfl
theorem rvG_star_mul_columnMatrix_bP {R : Type} [CommRing R] [StarRing R] (φ : E →+* R) (hφ : ∀ e, φ (star e) = star (φ e))
    (Z : GL (Fin N) R) (Q : Matrix (Fin N) (Fin l) E) :
    (rvG N R (star Z)).val * (columnMatrix₄ (bP Q)).map φ = ((Z.valᵀ * Q.map φ).submatrix Fin.rev id).map star := by
  ext a j
  simp only [mul_apply, rvG_apply, map_apply, submatrix_apply, id, transpose_apply, star_sum, Units.coe_star,
    star_apply, columnMatrix₄, of_apply, bP, hφ, star_mul', Fin.rev_rev]
  rw [← Equiv.sum_comp Fin.revPerm]
  simp
theorem gramDet_submatrix_rev_map_star (Z : Matrix (Fin N) (Fin k) ℂ) : auxiliaryConstruction₅ ((Z.submatrix Fin.rev id).map star) = auxiliaryConstruction₅ Z := by
  unfold auxiliaryConstruction₅
  congr 1
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) Fin.revPerm) _ _ fun s => ?_
  have e : (((Z.submatrix Fin.rev id).map star).submatrix s id).det =
      starRingEnd ℂ ((Z.submatrix (Fin.rev ∘ s) id).det) := by
    rw [RingHom.map_det]; rfl
  have e2 : (Equiv.arrowCongr (Equiv.refl _) Fin.revPerm) s = Fin.rev ∘ s := rfl
  rw [e, e2, RCLike.norm_conj]
theorem qv_conjPlace (w : Pl E) : SymplecticTransfer.qv (UnitaryLift.cP w) = SymplecticTransfer.qv w := by
  unfold SymplecticTransfer.qv
  congr 1
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv _ _ (IsCMField.ringOfIntegersComplexConj E).toRingEquiv
    (Ideal.map_comap_of_surjective _ (IsCMField.ringOfIntegersComplexConj E).surjective _).symm).toEquiv
theorem norm_star (u : Pl E) (d : AutomorphicRepresentationsGL.FiniteAdeles₄ E) : ‖AutomorphicRepresentationsGL.ev (UnitaryLift.cP u) (star d)‖ = ‖AutomorphicRepresentationsGL.ev u d‖ := by
  have h := (UnitaryLift.cA E).val d u
  show ‖(UnitaryLift.cA E).c d (AutomorphyLiftingStatement.conjPlace E u)‖ = ‖d u‖
  by_cases hx : d u = 0
  · rw [hx, map_zero] at h
    have : (UnitaryLift.cA E).c d (AutomorphyLiftingStatement.conjPlace E u) = 0 := (Valuation.zero_iff _).1 h
    rw [this, hx, norm_zero, norm_zero]
  · have e := (WithZero.exp_log ((Valuation.ne_zero_iff Valued.v).2 hx)).symm
    rw [SymplecticTransfer.norm_of_val u e, SymplecticTransfer.norm_of_val (AutomorphyLiftingStatement.conjPlace E u) (h.trans e)]
    exact congrArg (· ^ _) (qv_conjPlace u)
theorem nuC_thJ_eq_gramDet_transpose (w : AutomorphicRepresentationsGL.CP E) (x : AutomorphicRepresentationsGL.GA E (Fin N)) (Q : Matrix (Fin N) (Fin l) E) :
    nuC w ((thJ x).1.2 w) (columnMatrix₄ (bP Q)) = auxiliaryConstruction₅ ((x.1.2 w).valᵀ * Q.map (AutomorphicRepresentationsGL.coE w)) := by
  rw [nuC_eq_gramDet]
  have e : (((thJ x).1.2 w)⁻¹) = rvG N ℂ (star (x.1.2 w)) := by
    show (rvG N ℂ (star (x.1.2 w))⁻¹)⁻¹ = _
    rw [map_inv, inv_inv]
  rw [e, rvG_star_mul_columnMatrix_bP (AutomorphicRepresentationsGL.coE w) (fun a => IsCMField.complexEmbedding_complexConj E _ a), gramDet_submatrix_rev_map_star]
theorem nuF_thJ_eq_maxMinorNorm_transpose (u : Pl E) (x : AutomorphicRepresentationsGL.GA E (Fin N)) (Q : Matrix (Fin N) (Fin l) E) :
    nuF (UnitaryLift.cP u) (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev (UnitaryLift.cP u)) (thJ x).2) (columnMatrix₄ (bP Q)) =
      muF ((GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev u) x.2).valᵀ * Q.map (toV u)) := by
  set A : Matrix (Fin N) (Fin l) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := x.2.valᵀ * Q.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) with hA
  have e : ((thJ x).2)⁻¹ = rvG N (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (star x.2) := by
    show (rvG N (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (star x.2)⁻¹)⁻¹ = _
    rw [map_inv, inv_inv]
  have e1 : ((GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev (UnitaryLift.cP u)) (thJ x).2)⁻¹).val * (columnMatrix₄ (bP Q)).map (toV (UnitaryLift.cP u)) =
      (((A.submatrix Fin.rev id).map star).map (AutomorphicRepresentationsGL.ev (UnitaryLift.cP u))) := by
    rw [← rvG_star_mul_columnMatrix_bP (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (fun a => ((UnitaryLift.cA E).ext a).symm), ← e, ← map_inv, Matrix.map_mul]
    rfl
  have e2 : (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev u) x.2).valᵀ * Q.map (toV u) = A.map (AutomorphicRepresentationsGL.ev u) := by
    rw [hA, Matrix.map_mul, transpose_map]
    rfl
  rw [nuF_eq_maxMinorNorm, e1, e2]
  unfold muF
  refine Eq.trans ?_ (Equiv.iSup_comp (g := fun s : Fin l → Fin N => ‖((A.map (AutomorphicRepresentationsGL.ev u)).submatrix s id).det‖)
    (Equiv.arrowCongr (Equiv.refl _) Fin.revPerm))
  refine congrArg _ (funext fun s => ?_)
  have d1 : ((((A.submatrix Fin.rev id).map star).map (AutomorphicRepresentationsGL.ev (UnitaryLift.cP u))).submatrix s id).det =
      AutomorphicRepresentationsGL.ev (UnitaryLift.cP u) (star (A.submatrix (Fin.rev ∘ s) id).det) := by
    have : star (A.submatrix (Fin.rev ∘ s) id).det = ((A.submatrix (Fin.rev ∘ s) id).map star).det := by
      exact RingHom.map_det (starRingEnd (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) _
    rw [this, RingHom.map_det]; rfl
  have d2 : (((A.map (AutomorphicRepresentationsGL.ev u)).submatrix ((Equiv.arrowCongr (Equiv.refl _) Fin.revPerm) s) id)).det =
      AutomorphicRepresentationsGL.ev u (A.submatrix (Fin.rev ∘ s) id).det := by
    rw [RingHom.map_det]; rfl
  rw [d1, d2, norm_star]
end AdaptedBasis₂
open AdaptedBasis₂ MinorNorms
theorem isEmpty_realPlace_of_isCMField (E : Type) [Field E] [NumberField E] [IsCMField E] : IsEmpty (AutomorphicRepresentationsGL.RP E) :=
  ⟨fun w => absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _))⟩
theorem dual_aux {E : Type} [Field E] [NumberField E] [IsCMField E] {N k l : ℕ} (x : AutomorphicRepresentationsGL.GA E (Fin N))
    (M : Matrix (Fin N) (Fin k ⊕ Fin l) E) (L : Matrix (Fin k ⊕ Fin l) (Fin N) E) (e0 : Fin k ⊕ Fin l ≃ Fin N)
    (h : M * L = 1) (h' : L * M = 1) (hb : HasNonzeroMaximalMinor (cM M)) (hb' : HasNonzeroMaximalMinor (columnMatrix₄ (bP (dL L)))) :
    degB (thJ x) (columnMatrix₄ (bP (dL L))) = degB x (cM M) - Real.log (AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet x)) := by
  set d := (M.submatrix e0 id).det with hd
  have hd0 : d ≠ 0 := det_ne M L h e0
  have hC : ∀ w : AutomorphicRepresentationsGL.CP E, Real.log (nuC w ((thJ x).1.2 w) (columnMatrix₄ (bP (dL L)))) =
      Real.log (nuC w (x.1.2 w) (cM M)) + 2 * Real.log ‖(x.1.2 w).val.det‖ - 2 * Real.log ‖AutomorphicRepresentationsGL.coE w d‖ := by
    intro w
    have hp : 0 < nuC w ((thJ x).1.2 w) (columnMatrix₄ (bP (dL L))) := by
      rw [nuC_eq_gramDet]; exact gramDet_inv_mul_pos _ _ (nz_map _ hb')
    have e := gramDet_inv_mul_eq_dual (AutomorphicRepresentationsGL.coE w) (x.1.2 w) M L h h' e0
    rw [← hd, ← nuC_eq_gramDet, ← nuC_thJ_eq_gramDet_transpose w x, norm_inv_det] at e
    have n1 : 0 < ‖(x.1.2 w).val.det‖ := norm_pos_iff.2 ((x.1.2 w).isUnit.map detMonoidHom).ne_zero
    have n2 : 0 < ‖AutomorphicRepresentationsGL.coE w d‖ := norm_pos_iff.2 ((map_ne_zero _).2 hd0)
    rw [e, Real.log_mul (by positivity) hp.ne', Real.log_pow, Real.log_mul (by positivity) n2.ne', Real.log_inv]
    push_cast; ring
  have hF : ∀ u : Pl E, Real.log (nuF (UnitaryLift.cP u) (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev (UnitaryLift.cP u)) (thJ x).2) (columnMatrix₄ (bP (dL L)))) =
      Real.log (nuF u (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev u) x.2) (cM M)) + Real.log ‖AutomorphicRepresentationsGL.ev u x.2.val.det‖ -
        Real.log ‖toV u d‖ := by
    intro u
    have hp : 0 < nuF (UnitaryLift.cP u) (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev (UnitaryLift.cP u)) (thJ x).2) (columnMatrix₄ (bP (dL L))) := by
      rw [nuF_eq_maxMinorNorm]; exact maxMinorNorm_inv_mul_pos _ _ (nz_map _ hb')
    have e := maxMinorNorm_inv_mul_eq_dual (toV u) (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev u) x.2) M L h e0
    rw [← hd, ← nuF_eq_maxMinorNorm, ← nuF_thJ_eq_maxMinorNorm_transpose u x (dL L), norm_inv_det] at e
    have ed : AutomorphicRepresentationsGL.ev u x.2.val.det = (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev u) x.2).val.det := RingHom.map_det _ _
    have n1 : 0 < ‖(GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev u) x.2).val.det‖ :=
      norm_pos_iff.2 ((GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev u) x.2).isUnit.map detMonoidHom).ne_zero
    have n2 : 0 < ‖toV u d‖ := norm_pos_iff.2 ((map_ne_zero _).2 hd0)
    rw [e, Real.log_mul (by positivity) hp.ne', Real.log_mul (by positivity) n2.ne', Real.log_inv, ed]
    ring
  let cE : Pl E ≃ Pl E := ⟨UnitaryLift.cP, UnitaryLift.cP, AutomorphyLiftingStatement.cPl_cPl, AutomorphyLiftingStatement.cPl_cPl⟩
  have hs1 := finite_support_log_nuF x.2 (cM M) hb
  have hs2 : (Function.support fun v : Pl E => Real.log ‖AutomorphicRepresentationsGL.ev v x.2.val.det‖).Finite := by
    have h1 := AutomorphicRepresentationsGL.ev_int (GeneralLinearGroup.det x.2).val
    have h2 := AutomorphicRepresentationsGL.ev_int (GeneralLinearGroup.det x.2)⁻¹.val
    refine (Filter.eventually_cofinite.1 ((h1.and h2).mono fun v hv => ?_)).subset fun v hv => hv
    have e : ‖AutomorphicRepresentationsGL.ev v (GeneralLinearGroup.det x.2).val‖ * ‖AutomorphicRepresentationsGL.ev v (GeneralLinearGroup.det x.2)⁻¹.val‖ = 1 := by
      rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
    have e1 : ‖AutomorphicRepresentationsGL.ev v (GeneralLinearGroup.det x.2).val‖ = 1 := by
      refine le_antisymm hv.1 ?_
      nlinarith [norm_nonneg (AutomorphicRepresentationsGL.ev v (GeneralLinearGroup.det x.2).val), hv.2]
    show Real.log ‖AutomorphicRepresentationsGL.ev v (GeneralLinearGroup.det x.2).val‖ = 0
    rw [e1, Real.log_one]
  have hs3 := finite_support_log_norm_toV d hd0
  have hsum : ∑ᶠ v, Real.log (nuF v (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) (thJ x).2) (columnMatrix₄ (bP (dL L)))) =
      ∑ᶠ v, Real.log (nuF v (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) x.2) (cM M)) +
        ∑ᶠ v, Real.log ‖AutomorphicRepresentationsGL.ev v x.2.val.det‖ - ∑ᶠ v, Real.log ‖toV v d‖ := by
    rw [← finsum_comp_equiv cE, ← finsum_add_distrib hs1 hs2, ← finsum_sub_distrib (hs1.union hs2 |>.subset
      (Function.support_add _ _)) hs3]
    exact finsum_congr hF
  have h0 := prodF d hd0
  have hab := log_ideleNorm_eq_sum (AutomorphicRepresentationsGL.adelicDet x)
  have hab1 : ∀ w, ‖((AutomorphicRepresentationsGL.adelicDet x).1.2 w : ℂ)‖ = ‖(x.1.2 w).val.det‖ := fun _ => rfl
  have hab2 : ∀ v, ‖AutomorphicRepresentationsGL.ev v (AutomorphicRepresentationsGL.adelicDet x).2.val‖ = ‖AutomorphicRepresentationsGL.ev v x.2.val.det‖ := fun _ => rfl
  simp only [hab1, hab2] at hab
  rw [hab]
  unfold degB
  simp only [hC, hsum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  haveI := isEmpty_realPlace_of_isCMField E
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at h0 ⊢
  linarith
theorem dual : DegreeDuality := by
  intro E _ _ _ N x W
  classical
  obtain ⟨l, M, L, e0, hML, hLM, hc⟩ := exists_inverse_pair_extending_finBasis W
  have hli := linearIndependent_bP_dL M L hLM
  have hsp := span_bP_dL_eq_perpJ W M L e0 hLM hc
  have h1 := (deg1 E N (thJ x)).1 (antidiagonalPerp W) l (bP (dL L)) hli hsp
  have h3 := (deg1 E N x).2.2.2.2.2
  have hb : deg x W = degB x (cM M) := by rw [hc]; rfl
  have hN : HasNonzeroMaximalMinor (cM M) := by
    rw [hc]; exact AntidiagonalForm.nz_columnMatrix_of_linearIndependent (linearIndependent_coe_finBasis W)
  rw [← h1, h3, hb]
  exact dual_aux x M L e0 hML hLM hN (AntidiagonalForm.nz_columnMatrix_of_linearIndependent hli)
end TwistedTraceFormula.C
