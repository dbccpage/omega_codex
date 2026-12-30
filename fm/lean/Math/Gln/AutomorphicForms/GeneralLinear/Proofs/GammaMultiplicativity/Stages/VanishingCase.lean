import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Stages.UnitAverageConstant
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LimitFunction.Relations
import Gln.AutomorphicForms.GeneralLinear.Proofs.WhittakerRays.ResidueCardinality

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaVanishingCase
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.GammaInductiveStep

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}
open GeneralLinearForms.Proofs₂.L_k37

theorem det_diagonal_first_entry (hm : St_mat) {R : Type} [CommRing R] (l : ℕ) (τ : Rˣ) : GeneralLinearGroup.det (blockScalarDiagonal 1 τ : GL (Fin (l + 1)) R) = τ := by
  rw [(hm R (l + 1)).dg.2.2.1, (hm R (l + 1)).dg.2.1, Fin.prod_univ_succ]
  simp

theorem van (hb : St_bas) (hlc : AdicCompletionProperMeasure) (hc : St_cmp) (hm : St_mat) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] {F : GL (Fin n) (v.adicCompletion k) → ℂ} (hF : Mid F)
    (ϖ : (v.adicCompletion k)ˣ) {i l : ℕ} (h : i + (l + 1) = n) (g₀ : GL (Fin n) (v.adicCompletion k)) {t : v.adicCompletion k} {ν : GL (Fin (l + 1)) (v.adicCompletion k) →₀ ℂ}
    (hfix : AveragesToDiagonalUnitFixed v t ν) (hlv : HasLevelAlong v (MonoidHom.id _) t (NormalizedBlockRestriction v h F g₀)) (hak : ∀ g, ∃ k₀, ∀ j ≥ k₀, ak v μ ϖ i F g j = 0) :
    ∃ J : ℕ, ∀ j ≥ J, act ν (NormalizedBlockRestriction v h F g₀) (blockScalarDiagonal 1 (ϖ ^ j)) = 0 := by
  choose k₀ hk using hak
  refine ⟨∑ x ∈ ν.support, k₀ (lo h x * g₀), fun j hj => ?_⟩
  have key := sum_mul_unitMean_eq_const hb hlc hc hm μ hF ϖ i ν.support (fun x => ν x * ((nd x ^ ((i : ℝ) / 2) : ℝ) : ℂ) * ((‖(ϖ ^ j).val‖ ^ ((i : ℝ) / 2) : ℝ) : ℂ)) (fun x => lo h x * g₀) j
    (act ν (NormalizedBlockRestriction v h F g₀) (blockScalarDiagonal 1 (ϖ ^ j))) (fun u hu => by
      have hv : Valued.v u.val = 1 := by
        have := (((hb k).nrm v u.val).2.1 0).2 (by simpa using hu)
        simpa using this
      rw [← hfix _ hlv u hv (blockScalarDiagonal 1 (ϖ ^ j))]
      unfold act Finsupp.sum
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← GeneralLinearForms.Proofs₂.TorusLaurentExpansion.partialScalar_mul₅ hm]
      beta_reduce
      rw [La_mul_eq_nd_rpow_mul_La]
      unfold NormalizedBlockRestriction
      rw [lowerBlock_diagonal_eq, det_diagonal_first_entry hm, Units.val_mul, norm_mul, hu, mul_one]
      unfold ai
      ring)
  rw [← key]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [hk _ j (le_trans (Finset.single_le_sum (f := fun x => k₀ (lo h x * g₀)) (fun _ _ => Nat.zero_le _) hx) hj), mul_zero]

theorem main : GodementJacquet.AdicCompletionProperMeasure → AdelicAnalysis.St_cmp → LocalZetaFunction.St_ball → LocalZetaFunction.St_chr → TranslatesPreserveLocalWhittaker → AdelicAnalysis.St_bas → ReductionTheory.St_mat → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.TruncatedOperatorFiniteSum → LocalZetaFunction.St_ser → RecurrencesAndSeparation.LocalZetaIntegralRaySeries → St_p4 := by
  intro hlc hc hball hchr hactl hb hm hlevj hfs hser hza
  intro k _ _ _ _ v μ _ ϖ f φ c₀ i l h α F c hϖ hCl hPe hak
  obtain ⟨ρ₀, hch⟩ := hchr k v
  obtain ⟨-, -, M, -, hLev⟩ := hCl
  have hLj : HasLevelAlong v (finitePlaceEmbedding v) (pv v M.val) φ := (hlevj k v f.n M φ).1 fun y g hy =>
    hLev y g ⟨hy.1, fun u hu => absurd (Set.mem_univ u) hu, hy.2.2⟩
  have ht : pv v M.val ≠ 0 := (M.isUnit.map (pv v)).ne_zero
  have hMid : Mid F := GeneralLinearForms.Proofs₂.GammaLimitFunction.mid_of_rel hactl hPe.rel ht hLj
  have hFl : HasLevelAlong v (MonoidHom.id _) (pv v M.val) F := lev_F hPe.rel hLj
  obtain ⟨g₀, hg₀⟩ := hPe.ne
  obtain ⟨t, t0, t1, hlv⟩ := exists_level_restriction hb hϖ h ht hFl g₀
  obtain ⟨R, hR, hRpos⟩ := ((hPe.ser g₀).and (eventually_gt_atTop 0)).exists
  have hΨ : TruncatedTraceCharacter₂ v (l + 1) R ∈ TsF (v.adicCompletion k) (l + 1) := (hball k v (l + 1) _ ρ₀ t R hch t1.le hRpos).1
  obtain ⟨N, ν, hfix, hT⟩ := tail hser hfs (GeneralLinearForms.Proofs₂.WhittakerRaysResidueCardinality.one_lt_q v) μ t0 hΨ (hza k v μ (l + 1) ϖ t (Nat.succ_pos l) hϖ t0 _ hΨ)
  have hv := fun r => van hb hlc hc hm μ hMid ϖ h g₀ (hfix r) hlv hak
  choose Jr hJr using hv
  obtain ⟨e₁, he₁⟩ := hT _ (La_unipotent_mul_eq_psi_mul hm h hPe.ty g₀) hlv (∑ r, Jr r) fun r j hj =>
    hJr r j (le_trans (Finset.single_le_sum (f := Jr) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)) hj)
  refine ⟨e₁, fun e he => ?_⟩
  have h1 := hR e 1
  rw [he₁ e he, La_apply_one] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_right hg₀

end GeneralLinearForms.Proofs₂.GammaVanishingCase
