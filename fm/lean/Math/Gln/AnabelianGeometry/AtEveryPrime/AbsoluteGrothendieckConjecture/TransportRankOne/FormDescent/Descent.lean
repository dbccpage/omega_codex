import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.FormDescent.Descent
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.BaseChange.CrossCoefficients
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.IndependenceFromDescent
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.FormDescent.PullbackOfForm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.FormDescent.IntertwiningActions
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.FormDescent.WeightOneCombinations

namespace AbsoluteGrothendieck.TransportRankOne.FormDescentKernel
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0
  AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂ AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem h2_Desc_atEveryPrime (hEx : GenusZeroDataExistAtEveryPrime p) : weightFormsDescendAtEveryPrime p := by
  intro X M M' z k' π hV hπ n la c' hwt hker
  have hp : 2 ≤ p := by
    have h1 := (Fact.out : p.Prime).two_le
    have h2 : 2 ≤ p := X.hyp.1.1
    omega
  have hle : M'.V ≤ M.V := fun v hv => ((hV v).1 hv).1
  obtain ⟨f0, hf0⟩ := h2_desc_vec_atEveryPrime k' π hV hπ _ hker
  obtain ⟨act, c, up, U, hP, -, hB, hc, -⟩ := (((hEx.2.2.2 X).2.2 M).2.2.2.2 z).2
  obtain ⟨z'⟩ := ((hEx.2.2.2 X).2.2 M').2.1
  have hsp := (((hEx.2.2.2 X).2.2 M').2.2.2.2 z').1
  obtain ⟨act', C, UP, U', hP', -, hB', hC, -⟩ := (((hEx.2.2.2 X).2.2 M').2.2.2.2 z').2
  have hHT := hB.1
  have hHT' := hB'.1
  have hI := latticeMap_intertwines_actions_atEveryPrime π hle hπ act act' hP hP'
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (linearFormMatrixInv c up).mulVec f0 := ⟨_, rfl⟩
  have hexp : f0 = ∑ j, μ (Fin.castAdd M.e j) • z.c j +
      ∑ l, μ (Fin.natAdd (M.d + 1) l) • (fun i => up l (Pi.single i 1)) := by
    have hMN : (linearFormMatrix c up).mulVec μ = f0 := by
      rw [hμ, Matrix.mulVec_mulVec, linearFormMatrix_mul_linearFormMatrixInv hHT, Matrix.one_mulVec]
    funext i
    rw [← hMN]
    simp only [Matrix.mulVec, dotProduct, linearFormMatrix, Fin.sum_univ_add, appendedLinearForms, Fin.append_left,
      Fin.append_right, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_)
      (Finset.sum_congr rfl fun j _ => ?_)) (Finset.sum_congr rfl fun l _ => mul_comm _ _)
    all_goals rw [single_one_eq_toV, hc, form_single_one₂, mul_comm]
  have hup : ∀ l, pullbackFormCoords π (fun i => up l (Pi.single i 1)) ∈
      Submodule.span ℂ_[p] (Set.range fun m i => UP m (Pi.single i 1)) := by
    intro l
    have heq : pullbackFormCoords π (fun i => up l (Pi.single i 1)) = ∑ m, ps_mu C UP c up 1 (fun i k => π (Pi.single i 1) k)
        (Fin.natAdd (M.d + 1) l) (Fin.natAdd (M'.d + 1) m) • (fun i => UP m (Pi.single i 1)) := by
      funext i
      have e1 := ps_expand hHT' (ps_form (appendedLinearForms c up (Fin.natAdd (M.d + 1) l)) 1
        (fun i k => π (Pi.single i 1) k)) (ps_form_cont (continuous_appendedLinearForms hHT _) 1 _) (Pi.single i 1)
      have hz : ∀ j, ps_mu C UP c up 1 (fun i k => π (Pi.single i 1) k) (Fin.natAdd (M.d + 1) l)
          (Fin.castAdd M'.e j) = 0 := fun j => pullback_cross_coeff_natAdd_castAdd_eq_zero_atEveryPrime hp hHT' hHT isCj_one_refl hI j l
      rw [Fin.sum_univ_add] at e1
      change _ = ∑ k, ps_mu C UP c up 1 (fun i k => π (Pi.single i 1) k) (Fin.natAdd (M.d + 1) l)
          (Fin.castAdd M'.e k) * _ + ∑ k, ps_mu C UP c up 1 (fun i k => π (Pi.single i 1) k)
          (Fin.natAdd (M.d + 1) l) (Fin.natAdd (M'.d + 1) k) * _ at e1
      simp only [hz, zero_mul, Finset.sum_const_zero, zero_add] at e1
      have e2 : ps_form (appendedLinearForms c up (Fin.natAdd (M.d + 1) l)) 1 (fun i k => π (Pi.single i 1) k)
          (Pi.single i 1) = pullbackFormCoords π (fun i => up l (Pi.single i 1)) i := by
        show (1 : padicAbsGaloisGroup p)⁻¹ • appendedLinearForms c up (Fin.natAdd (M.d + 1) l)
          (vM p (fun i k => π (Pi.single i 1) k) (Pi.single i 1)) = form _ (π (Pi.single i 1))
        rw [inv_one]
        erw [one_smul]
        rw [← h2_form_F (up l) (hHT.2.2.2.1 l), ← vM_toV_eq_toV_map, ← single_one_eq_toV]
        simp [appendedLinearForms]
      rw [← e2, e1]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, appendedLinearForms, Fin.append_right]
    rw [heq]
    exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  have hf : ∑ l, la l • c' l = ∑ j, μ (Fin.castAdd M.e j) • pullbackFormCoords π (z.c j) +
      ∑ l, μ (Fin.natAdd (M.d + 1) l) • pullbackFormCoords π (fun i => up l (Pi.single i 1)) := by
    rw [← hf0, hexp, pullbackFormCoords_add, pullbackFormCoords_sum_smul, pullbackFormCoords_sum_smul]
  have hg1 : ∑ l, μ (Fin.natAdd (M.d + 1) l) • pullbackFormCoords π (fun i => up l (Pi.single i 1)) ∈
      Submodule.span ℂ_[p] (Set.range fun m i => UP m (Pi.single i 1)) :=
    Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hup l)
  have hg2 : ∑ l, μ (Fin.natAdd (M.d + 1) l) • pullbackFormCoords π (fun i => up l (Pi.single i 1)) ∈
      Submodule.span ℂ_[p] (Set.range z'.c) := by
    rw [eq_sub_of_add_eq' hf.symm]
    exact Submodule.sub_mem _ (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hsp _ (hwt l)))
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hsp _ (pullbackFormCoords_wt_atEveryPrime π hle hπ _ (z.c_wt j))))
  rw [hf, h2_disj_atEveryPrime z' act' C UP hHT' hC _ hg2 hg1, add_zero]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end

end AbsoluteGrothendieck.TransportRankOne.FormDescentKernel
