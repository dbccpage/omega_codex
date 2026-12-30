import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.CochainInvariance
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.CayleyTransform
import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.CasimirTensors
import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.Statements
import Gln.Functoriality.SmallRank.RealGroups.UnitaryCohomology.ProductLaplacians
import Gln.Functoriality.SmallRank.LieTheory.WignerLemma.Statement
import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.TrivialCoefficients
section
open Matrix Filter Topology
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.UCs
open UnitaryBaseChange.SmoothVectorEstimates
section
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G A ι κ} {π : UnitaryContinuousRep G}
  {δ : Type} [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ)
theorem hasDerivAt_RV_zero (Z : S.g) (y : κ → ℝ) (hZ : Z.1 = ∑ a, y a • (S.X a).1) (hK : ∀ t, S.ex Z t ∈ S.K)
    (hW : w.dW Z = ∑ a, (y a : ℂ) • w.dW (S.X a)) {x : Finset ι × δ → SmoothVectors₄ S π}
    (h : ∀ a, LeftKroneckerOperator δ _ (dLam ((S.c a).map Complex.ofReal)) x + aa π w (S.X a) x = 0) (p) :
    HasDerivAt (fun t => (SmoothCochainAction π w (S.ex Z t) x p).1) 0 0 := by
  have h1 : ∀ P Q, HasDerivAt (fun t => LC S (S.ex Z t) P Q)
      (dLam ((∑ a, y a • S.c a).map Complex.ofReal) P Q) 0 := fun P Q => by
    have := (hasDerivAt_Lam (fun t => S.adp (S.ex Z t)) (∑ a, y a • S.c a) 0 (fun i j => by
      simpa [S.toLG.ex_zero, adp_one_mul_hasDerivAt.2.1] using hasDerivAt_adp_one_parameter Z y hZ hK i j) P Q).ofReal_comp
    refine this.congr_deriv ?_
    rw [S.toLG.ex_zero, adp_one_mul_hasDerivAt.2.1, Lam_one, mul_one]
    simp [dLam, Matrix.sum_apply, mul_apply, ← eps_map Complex.ofRealHom]
  have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun q _ =>
    ((h1 p.1 q.1).fun_mul (w.hasDerivAtCoefficient Z p.2 q.2)).fun_smul (hD0 (x q).2 Z)
  simp only [RV_apply_val]
  refine h2.congr_deriv ?_
  have e : LeftKroneckerOperator δ _ (dLam ((∑ a, y a • S.c a).map Complex.ofReal)) x + aa π w Z x = 0 := by
    rw [dLam_lin, aa_eq_sum_smul w Z y hZ hW, map_sum]
    simp only [map_smul, LinearMap.sum_apply, LinearMap.smul_apply, ← Finset.sum_add_distrib, ← smul_add, h]
    simp
  have e' : ((LeftKroneckerOperator δ _ (dLam ((∑ a, y a • S.c a).map Complex.ofReal)) x + aa π w Z x) p).1 = 0 := by
    rw [e]; rfl
  refine Eq.trans ?_ e'
  simp only [S.toLG.ex_zero, LC_one, map_one, π.one, aa, LinearMap.add_apply, leftKroneckerOperator_eq, rightKroneckerOperator_eq, PP_eq_matrixTensorOperator, matrixTensorOperator_apply,
    Pi.add_apply, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul, ← Finset.sum_add_distrib, add_smul,
    ← one_kronecker_one (m := Finset ι) (n := δ), kroneckerMap_apply, D_coe, Module.End.one_apply]
  exact Finset.sum_congr rfl fun _ _ => by abel
theorem exp_fix (Z : S.g) (y : κ → ℝ) (hZ : Z.1 = ∑ a, y a • (S.X a).1) (hK : ∀ t, S.ex Z t ∈ S.K)
    (hW : w.dW Z = ∑ a, (y a : ℂ) • w.dW (S.X a)) {x : Finset ι × δ → SmoothVectors₄ S π}
    (h : ∀ a, LeftKroneckerOperator δ _ (dLam ((S.c a).map Complex.ofReal)) x + aa π w (S.X a) x = 0) (t : ℝ) :
    SmoothCochainAction π w (S.ex Z t) x = x := funext fun p => Subtype.ext (by
  have d : ∀ t, HasDerivAt (fun t => (SmoothCochainAction π w (S.ex Z t) x p).1) 0 t := fun t => by
    have a : HasDerivAt (fun s => (SmoothCochainAction π w (S.ex Z t * S.ex Z s) x p).1) 0 0 := by
      simp only [RV_map_mul₂ w (hK t) (hK _), Module.End.mul_apply, RV_apply_val w (S.ex Z t)]
      have := HasDerivAt.fun_sum (u := Finset.univ) fun q _ =>
        (cL (π.L (S.ex Z t)) (hasDerivAt_RV_zero w Z y hZ hK hW h q)).fun_const_smul (LC S (S.ex Z t) p.1 q.1 * w.W (S.ex Z t) p.2 q.2)
      simp only [map_zero, smul_zero, Finset.sum_const_zero] at this
      exact this
    have := HasDerivAt.comp_sub_const t t (by rw [sub_self]; exact a)
    simpa only [← S.toLG.ex_add, add_sub_cancel] using this
  have := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) t 0
  simpa [S.toLG.ex_zero, RV_map_one] using this)
end
theorem csInf' (n : ℕ) (δ : Type) [Fintype δ] [DecidableEq δ] (w : (complexGLSymmetricSpace n).CoefficientSystem δ) (π : LocalHarmonicAnalysis.UnitaryContinuousRep (GL (Fin n) ℂ))
    (dW : Sy.M n →ₗ[ℝ] Matrix δ δ ℂ) (hw : ∀ Z, w.dW Z = dW Z.1) (x : Finset (Sy.ιP n) × δ → SmoothVectorEstimates.SmoothVectors₄ (complexGLSymmetricSpace n) π)
    (h : ∀ a, SmoothVectorEstimates.LeftKroneckerOperator δ _ (dLam ((Sy.cc a).map Complex.ofReal)) x + SmoothVectorEstimates.aa π w ((complexGLSymmetricSpace n).X a) x = 0) : x ∈ SmoothVectorEstimates.SmoothInvariantCochains π w := by
  have fix : ∀ Z : Sy.M n, Zᴴ = -Z → SmoothVectorEstimates.SmoothCochainAction π w (AutomorphicRepresentationsGL.matrixExpGL Z 1) x = x := fun Z hZ => by
    have e := Sy.sum_ip_smul_Xv_of_skewHermitian hZ
    refine exp_fix w (S := complexGLSymmetricSpace n) ⟨Z, Submodule.mem_top⟩ (fun a => Sy.ip (Sy.SkewHermitianBasisMatrix a) Z) e.symm
      (fun t => Sy.exp_skewHermitian_mem_unitary hZ t) ?_ h 1
    simp only [hw]
    show dW Z = ∑ a, ((Sy.ip (Sy.SkewHermitianBasisMatrix a) Z : ℝ) : ℂ) • dW (Sy.SkewHermitianBasisMatrix a)
    conv_lhs => rw [← e]
    simp [map_sum]
  refine (SmoothVectorEstimates.mem_Cs w).2 fun k hk => ?_
  obtain ⟨Z₁, Z₂, h1, h2, rfl⟩ := Sy.unitary_eq_exp_mul_exp_skewHermitian hk
  have := RV_map_mul₂ w (π := π) (S := complexGLSymmetricSpace n) (Sy.exp_skewHermitian_mem_unitary h1 1) (Sy.exp_skewHermitian_mem_unitary h2 1)
  rw [this, Module.End.mul_apply, fix _ h2, fix _ h1]
end UnitaryBaseChange.UCs
end
end
section
noncomputable section
namespace UnitaryBaseChange.Wt
theorem csInf : CsInf := fun n δ _ _ w π dW hw x h => UnitaryBaseChange.UCs.csInf' n δ w π dW hw x h
end UnitaryBaseChange.Wt
end
end
section
open Matrix Complex Module Filter Topology
open scoped ComplexConjugate Kronecker ContDiff Matrix.Norms.Operator InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.Wt
open AutomorphicRepresentationsGL.Loc UnitaryBaseChange.Sy LocalHarmonicAnalysis.NumberFieldFlath
variable {n : ℕ} (Y : SymplecticTransfer.URep (GL (Fin n) ℂ))
variable {δ : Type} [Fintype δ] [DecidableEq δ] (w : (complexGLSymmetricSpace n).CoefficientSystem δ)
theorem Cs_kf {x} (hx : x ∈ SmoothVectorEstimates.SmoothInvariantCochains (LocalHarmonicAnalysis.ur Y) w) (p) : (x p).1 ∈ KFiniteVectorSpace Y := by
  have fd : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun q => (x q).1)) := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range fun q => (x q).1)) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  have e := congrFun ((SmoothVectorEstimates.mem_Co w).1 hx k⁻¹ (inv_mem hk)) p
  have e' : (x p).1 = ∑ q, (SmoothVectorEstimates.LC (complexGLSymmetricSpace n) k⁻¹ ⊗ₖ w.W k⁻¹) p q • (LocalHarmonicAnalysis.ur Y).ρ k⁻¹ (x q).1 := e.symm
  show (LocalHarmonicAnalysis.ur Y).ρ k (x p).1 ∈ _
  rw [e', map_sum]
  refine Submodule.sum_mem _ fun q _ => ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, ?_⟩)
  show (x q).1 = (LocalHarmonicAnalysis.ur Y).ρ k ((LocalHarmonicAnalysis.ur Y).ρ k⁻¹ (x q).1)
  rw [← (LocalHarmonicAnalysis.ur Y).mul, mul_inv_cancel, (LocalHarmonicAnalysis.ur Y).one]
theorem kFiniteCoefficientSpan_eq (u₀ : Y.E) : kFiniteCoefficientSpan Y u₀ = LocalHarmonicAnalysis.Lr.MatrixCoefficientModule Y u₀ := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, funext fun g => by simp [cf, SymplecticTransfer.URep.co]⟩
  · rintro _ ⟨u, rfl⟩
    exact Submodule.subset_span ⟨u.1, u.2, funext fun g => by simp [cf, SymplecticTransfer.URep.co]⟩
theorem w3S_of (CI : CsInf) : W3S := by
  intro W N d a ξ hξ Y ⟨x, hx, x0⟩ cl u₀ hu φ hp
  have hw := generalLinearCoefficientSystem_dW hξ
  have hc : IsCoef (xiU hξ) (dWm (hwA (isHW_xiU hξ))) := coef _
  let c : Finset (ιP N) × (Fin d × Fin d) → SmoothKFiniteVectors Y := fun p => ⟨⟨(x p).1, Cs_kf Y (generalLinearCoefficientSystem hξ) hx p⟩, (x p).2⟩
  have ec : Fc Y c = x := funext fun p => Subtype.ext rfl
  have hi : (generalLinearCartanBases N).Inv (SmoothKFiniteLieAction Y) (dWm (hwA (isHW_xiU hξ))) c := (inv_iff Y (generalLinearCoefficientSystem hξ) _ hw c).2 fun b => by
    rw [ec]
    have := SmoothVectorEstimates.X_id (generalLinearCoefficientSystem hξ) hx b
    exact (congrArg (· + _) this).trans (neg_add_cancel _)
  have clo : ∀ c', (generalLinearCartanBases N).Inv (SmoothKFiniteLieAction Y) (dWm (hwA (isHW_xiU hξ))) c' → (generalLinearCartanBases N).d (SmoothKFiniteLieAction Y) (dWm (hwA (isHW_xiU hξ))) c' = 0 := fun c' h' =>
    toSmoothCochain_injective Y (by
      rw [d_eq Y (generalLinearCoefficientSystem hξ) _ hw, Fc_zero_eq]
      exact cl _ (CI N _ (generalLinearCoefficientSystem hξ) (LocalHarmonicAnalysis.ur Y) _ hw _ ((inv_iff Y (generalLinearCoefficientSystem hξ) _ hw c').1 h')))
  obtain ⟨⟨S', q⟩, hp0⟩ : ∃ p, c p ≠ 0 := by
    by_contra! h
    exact x0 (by rw [← ec]; exact funext fun p => by simp [Fc, h p])
  have v0 : (c (S', q)).1 ≠ 0 := fun e => hp0 (Subtype.ext e)
  have tr : ∀ X (v : SmoothKFiniteVectors Y), (SmoothKFiniteVectors Y).subtype (SmoothKFiniteLieAction Y X v) = RealLieAction Y X ((SmoothKFiniteVectors Y).subtype v) := fun X v => rfl
  refine par_eig Y hu ((kFiniteCoefficientSpan_eq Y u₀) ▸ hp) v0 (fun m => ?_) (fun m => ?_)
  · have e := (w3v (generalLinearCartanBases N) (SmoothKFiniteLieAction Y) W (isHW_xiU hξ) hc (lieR_DQ Y) clo hi m S' q).1
    have t := intertwine_trace_pow (SmoothKFiniteVectors Y).subtype (E := holomorphicPartMatrix (A := End ℂ (SmoothKFiniteVectors Y)) (SmoothKFiniteLieAction Y)) (E' := holomorphicPartMatrix (A := End ℂ (KFiniteVectorSpace Y)) (RealLieAction Y))
      (fun a' b' v' => intertwines_holE (SmoothKFiniteVectors Y).subtype tr a' b' v') m (c (S', q))
    rw [e, map_smul] at t
    exact t.symm
  · have e := (w3v (generalLinearCartanBases N) (SmoothKFiniteLieAction Y) W (isHW_xiU hξ) hc (lieR_DQ Y) clo hi m S' q).2
    have t := intertwine_trace_pow (SmoothKFiniteVectors Y).subtype (E := antiholomorphicPartMatrix (A := End ℂ (SmoothKFiniteVectors Y)) (SmoothKFiniteLieAction Y)) (E' := antiholomorphicPartMatrix (A := End ℂ (KFiniteVectorSpace Y)) (RealLieAction Y))
      (fun a' b' v' => intertwines_antiE (SmoothKFiniteVectors Y).subtype tr a' b' v') m (c (S', q))
    rw [e, map_smul] at t
    exact t.symm
end UnitaryBaseChange.Wt
end
end
section
open MeasureTheory Matrix Filter Topology Module
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
open UnitaryBaseChange.Wt
theorem existsGeneralLinearSymmetricSpace_of_weights (N : ℕ) (h1 : W1) (h3 : W3S) (h4 : W4S) : ExistsGeneralLinearSymmetricSpace N := by
  intro I _ inst d ξ a hw
  obtain ⟨lo⟩ : Nonempty (LinearOrder I) :=
    ⟨LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective⟩
  obtain rfl : inst = lo.toDecidableEq := Subsingleton.elim _ _
  refine ⟨I → Matrix (Fin N) (Fin N) ℂ, Σₗ _ : I, Sy.ιP N, Σ _ : I, Sy.ιK N, ∀ i, Fin (d i) × Fin (d i), inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    symP N I, cfP hw, ?_, archimedeanWeightProperties_pi hw h1 h3 h4⟩
  exact generalLinearSymmetricSpaceData_pi ξ _ (fun i => generalLinearCoefficientSystem_I_mul_I _) fun i g => generalLinearCoefficientSystem_tr _ g
theorem existsGeneralLinearSymmetricSpace_holds (N : ℕ) : ExistsGeneralLinearSymmetricSpace N :=
  have h3 : W3S := w3S_of csInf
  existsGeneralLinearSymmetricSpace_of_weights N w1 h3 (ExteriorWeightCohomology.w4 h3)
end UnitaryBaseChange
end
end
