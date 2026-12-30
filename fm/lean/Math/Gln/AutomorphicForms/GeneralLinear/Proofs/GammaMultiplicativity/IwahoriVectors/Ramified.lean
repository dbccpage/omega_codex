import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.RamifiedExponentRemoval
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Levels.MeanOverCosets
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.MultiplicityOne.RankOneKernel
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Fourier.AdditiveCharacter
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Adeles.CompactBoxes
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Approximation.Strong

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriVectorsRamified
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.Proofs₂.LocalZetaSatakeTranslateSums GeneralLinearForms.Proofs₂.LocalZetaClassSpan GeneralLinearForms.Proofs₂.LocalGammaSpanEigenrelation GeneralLinearForms.Proofs₂.LocalModelTranslateLevel GeneralLinearForms.Proofs₂.LocalZetaSesquilinearForm GeneralLinearForms.Proofs₂.LocalZetaLinearCombination

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → LocalZetaFunction.St_irr → FinalStagePrincipalSeriesRelations := by
  intro hbas hcmp _ _ _ hirr k _ _ _ _ v μ _ ϖ t f φ M c₀ h L F c hLab hCl hM1 hSmp hPe
  have hbox := GeneralLinearForms.Proofs₂.AdeleCompactBoxes.main hbas
  have hsa := GeneralLinearForms.Proofs₂.AdelicStrongApproximation.main hbas hbox
  have hpsi := GeneralLinearForms.Proofs₂.AdelicAdditiveCharacter₃.main hbas hsa
  have hps0 : psi (0 : Ad k) = 1 := by
    have h1 := (hpsi k).1 0 0
    rw [add_zero] at h1
    have hne : psi (0 : Ad k) ≠ 0 := by
      intro h0; have := (hpsi k).2.1 (0 : Ad k); rw [h0] at this; simp at this
    exact (mul_right_cancel₀ hne (by rw [one_mul]; exact h1)).symm
  have hev0 : ev v (0 : v.adicCompletion k) = 0 := by
    refine (hbas k).ext _ _ (by rw [((hbas k).ev v 0).1, map_zero]) fun w => ?_
    rw [map_zero]
    by_cases hw : w = v
    · subst hw; exact ((hbas k).ev w 0).2.1
    · exact ((hbas k).ev v 0).2.2 w hw
  have hOn : ∀ y : GL (Fin f.n) (v.adicCompletion k), IsTrivialOffPlaces {v} (finitePlaceEmbedding v y) := fun y => ⟨((hcmp k f.n).jF v y).1, fun w hw => ((hcmp k f.n).jF v y).2.2 w (by simpa using hw)⟩
  have hφs : φ ∈ spn {v} φ := Submodule.subset_span ⟨1, ⟨by simp, fun u _ => by simp⟩, by simp⟩
  refine ⟨hPe.ty.len, hPe.ty.nz, φ, F, hCl, hPe.ne, ⟨fun y τ g hy => ?_, hPe.ty.lev, fun m hm => ?_⟩, hPe.rel⟩
  · rw [mul_assoc, hPe.ty.ty y _ hy, hPe.ty.tor τ g fun j hj => absurd j.isLt (by omega)]
    have : sup f.n y = 0 := by
      unfold SymmetricFunctions.sup
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      rw [if_neg fun hh => absurd a.isLt (by omega)]
    rw [this, hev0, hps0, one_mul]
  · by_contra hne
    have hψ : aJ v m φ ∈ spn {v} φ := by
      have : aJ v m φ = ∑ x ∈ m.support, m x • fun g => φ (g * finitePlaceEmbedding v x) := by
        funext g; rw [aJE, Finset.sum_apply]; rfl
      rw [this]
      exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (translate_mem_translateSpan {v} φ φ _ (hOn x) hφs)
    obtain ⟨μ', hμ', hφ⟩ := exists_act_eq_of_mem_translateSpan {v} (aJ v m φ) φ (hirr k v f φ M hCl hM1 hSmp _ hψ hne)
    have e2 : WhittakerRays.act μ' (aJ v m φ) = aJ v (μ'.mapDomain (gv v)) (aJ v m φ) := by
      unfold aJ
      rw [← Finsupp.mapDomain_comp]
      have : μ'.mapDomain (⇑(finitePlaceEmbedding v) ∘ ⇑(gv v)) = μ'.mapDomain id := Finsupp.mapDomain_congr fun x hx => (onJ hcmp v x (hμ' x hx)).symm
      rw [this, Finsupp.mapDomain_id]
    set m' := μ'.mapDomain (gv v) with hm'
    have e3 : aJ v (conv m' m) φ = φ := by
      unfold aJ
      rw [actConv]
      have := e2
      unfold aJ at this
      rw [← this]; exact hφ.symm
    have e4 : aJ v (conv m' m - Finsupp.single 1 1) φ = 0 := by
      funext g
      have h1 := congrFun e3 g
      unfold aJ at h1 ⊢
      rw [act_mapDomain_eq_linearCombination] at h1 ⊢
      rw [map_sub, h1, Finsupp.linearCombination_single]; simp
    have e5 := hPe.rel _ e4
    apply hPe.ne
    funext g
    have h2 := congrFun e5 g
    rw [act_eq_linearCombination, map_sub, ← act_eq_linearCombination, Finsupp.linearCombination_single] at h2
    have h3 : WhittakerRays.act (conv m' m) F = WhittakerRays.act m' (WhittakerRays.act m F) := by
      have := actConv (MonoidHom.id _) m' m F
      rwa [mapId, mapId, mapId] at this
    rw [h3, hm] at h2
    have h4 : WhittakerRays.act m' (0 : GL (Fin f.n) (v.adicCompletion k) → ℂ) g = 0 := by simp [WhittakerRays.act]
    rw [h4] at h2
    simpa using h2

end GeneralLinearForms.Proofs₂.IwahoriVectorsRamified
