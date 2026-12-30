import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AnalyticNewvectors.LocalLevelBoundStatements

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
section
namespace GeneralLinearForms.Proofs₂.LocalLevelBoundColumnInvariance.CongruenceInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂ GeneralLinearForms.Proofs₂.WhittakerLevelInvariance GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds

variable {k : Type} [Field k] [NumberField k] {m : ℕ} {v : Pl k}

theorem invariant_col [TrivialFieldCondition k] [AdeleTopologyProperties k] (B : ConverseTheoremPreliminaries.St_base) (hw : SymmetricFunctions.LocalIwasawaDecomposition₃) (hC : EisensteinSums.MirabolicCoefficientProperties) (hL : RecurrencesAndSeparation.CoefficientTranslationLinearity) (hJ : GeneralLinearForms.Growth.LocalLevelBoundSteps.St_inj) {c : k} {ϖ} {h φ₀ h₀}
    {Φ : G k (m + 1) → ℂ} (hU : WhittakerRays.IsUnramifiedCharacterOff c {v}ᶜ) (hϖ : Unif v ϖ) (hCl : WhittakerRays.InCuspidalClass ⟨m + 1, h, φ₀, h₀⟩ Φ) (hN : LocalLevelBound.IsWhittakerNormalForm v ϖ c Φ)
    {x : Fin m → v.adicCompletion k} (hx : ∀ i, ‖x i‖ ≤ 1) (g : G k (m + 1)) : Φ (g * finitePlaceEmbedding v (col m x)) = Φ g := by
  obtain ⟨hcf, -, -⟩ := id hCl
  have hF : Continuous Φ := hcf.cont
  have hI : IsInvariantRationalUnipotentFromRow (m + 1) Φ := fun γ g _ => hcf.inv γ g
  have hm : act (Finsupp.single (finitePlaceEmbedding v (col m x) : G k (m + 1)) 1 + Finsupp.single 1 (-1)) Φ ∈ spn {v} Φ := by
    rw [act_single_sub_one]
    refine Submodule.sub_mem _ (Submodule.subset_span ⟨_, ⟨((B.cmp k _).jF v _).1, fun w hw => ((B.cmp k _).jF v _).2.2 w (by simpa using hw)⟩, rfl⟩)
      (Submodule.subset_span ⟨1, ⟨map_one _, fun _ _ => map_one _⟩, by simp⟩)
  have := hJ k v m c h φ₀ h₀ Φ hU.1 hCl _ hm fun y x' hy => by
    rw [hL k (m + 1) c 0 _ Φ hF, act_single_sub_one]
    show co c 0 Φ (_ * _) - co c 0 Φ _ = 0
    rw [fourierCoeff_mul_column B hw hC hU hϖ hF hI hN hx hy x', sub_self]
  have h2 := congrFun this g
  rw [act_single_sub_one] at h2
  exact sub_eq_zero.1 h2

theorem fixed_of_newform_level [TrivialFieldCondition k] [AdeleTopologyProperties k] (B : ConverseTheoremPreliminaries.St_base) (hw : SymmetricFunctions.LocalIwasawaDecomposition₃) (hC : EisensteinSums.MirabolicCoefficientProperties) (hL : RecurrencesAndSeparation.CoefficientTranslationLinearity) (hJ : GeneralLinearForms.Growth.LocalLevelBoundSteps.St_inj) {c : k} {ϖ} {h φ₀ h₀}
    {Φ : G k (m + 1) → ℂ} {t : v.adicCompletion k} (hU : WhittakerRays.IsUnramifiedCharacterOff c {v}ᶜ) (hϖ : Unif v ϖ) (ht0 : t ≠ 0) (ht : ‖t‖ < 1)
    (hCl : WhittakerRays.InCuspidalClass ⟨m + 1, h, φ₀, h₀⟩ Φ) (hN : LocalLevelBound.IsWhittakerNormalForm v ϖ c Φ) (hj : HasLevelAlong v (finitePlaceEmbedding v) t Φ) : LocalLevelBound.IsFixedByLastRowCongruence v t (finitePlaceEmbedding v) Φ := by
  intro κ hκ hR g
  obtain ⟨M', hM'⟩ := GeneralLinearForms.Proofs₂.GammaRecurrenceRelation.exists_idele_component_eq B.cmp B.mat v (Units.mk0 t ht0)
  rw [Units.val_mk0] at hM'
  have hK1 : K1 v M' κ := ⟨hκ, fun b => by
    rw [hM', Matrix.sub_apply, Matrix.one_apply]
    have := hR b
    simpa only [eq_comm] using this⟩
  obtain ⟨c', A, d, ρ, hc', hA, hd, hρ, e, -, -⟩ := dec B.bas B.cmp B.mat (by rw [hM']; exact ht) hK1
  rw [hM'] at hd hρ
  rw [e]
  simp only [map_mul, ← mul_assoc]
  rw [hj (row ρ) ⟨row_mem_maximalCompact B.bas B.cmp B.mat fun i => (hρ i).trans ht.le, row_sub ρ (norm_nonneg _) hρ⟩,
    hj (blockScalarDiagonal (m + 1) d) ⟨dia_mem_KO_of_norm_eq_one B.cmp (norm_d B.bas ht hd), norm_dia_sub_one_apply_le (norm_nonneg _) hd⟩, ← adelicBlockEmbed_localEmbed B.cmp, hN.1 A hA,
    invariant_col B hw hC hL hJ hU hϖ hCl hN hc']

theorem main : ConverseTheoremPreliminaries.St_base → SymmetricFunctions.LocalIwasawaDecomposition₃ → EisensteinSums.MirabolicCoefficientProperties → RecurrencesAndSeparation.CoefficientTranslationLinearity → GeneralLinearForms.Growth.LocalLevelBoundSteps.St_inj → GeneralLinearForms.Growth.LocalLevelBoundSteps.St_k1 := by
  intro B hw hC hL hJ k _ _ _ _ v m c ϖ t h φ₀ h₀ Φ hU hϖ ht hCl hN hj
  by_cases ht0 : t = 0
  · obtain ⟨-, -, M, hM, hLev⟩ := id hCl
    have hp : ‖ϖ.val‖ < 1 := by
      have := (((B.bas k).nrm v 1).2.2 ϖ.val).1
      rw [map_one, hϖ, ← WithZero.exp_zero, WithZero.exp_le_exp, norm_one] at this
      exact not_le.1 fun q => absurd (this.1 q) (by norm_num)
    have hM0 : pv v M.val ≠ 0 := (M.isUnit.map (pv v)).ne_zero
    have hle : ‖pv v M.val * ϖ.val‖ ≤ ‖pv v M.val‖ := by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hp.le
    have hlt : ‖pv v M.val * ϖ.val‖ < 1 := by
      rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right (hM.2.1 v) (norm_nonneg _) hp
    have hL' : Lev {v} M Φ := fun y g hn => hLev y g ⟨hn.1, fun w hw => absurd (Set.mem_univ w) hw, hn.2.2⟩
    have hj' : HasLevelAlong v (finitePlaceEmbedding v) (pv v M.val * ϖ.val) Φ := fun κ hκ g =>
      fix_lev B.cmp hL' hκ.1 (fun a b => (hκ.2 a b).trans hle) g
    have F := fixed_of_newform_level B hw hC hL hJ hU hϖ (mul_ne_zero hM0 ϖ.ne_zero) hlt hCl hN hj'
    intro κ hκ hR g
    exact F κ hκ (fun b => (hR b).trans (by rw [ht0, norm_zero]; exact norm_nonneg _)) g
  · exact fixed_of_newform_level B hw hC hL hJ hU hϖ ht0 ht hCl hN hj

end GeneralLinearForms.Proofs₂.LocalLevelBoundColumnInvariance.CongruenceInvariance
end
section
namespace GeneralLinearForms.Proofs₂.LocalLevelBoundWhittakerSum.LevelBoundHeckeStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalLevelBound
open GeneralLinearForms.Proofs₂.WhittakerSupportBound (el elementary_apply unipotent_elementary superdiagonal_diagonal_conj_elementary)
open GeneralLinearForms.Proofs₂.TorusLaurentExpansion (norm_sum_le_adicCompletion₂ norm_mul_entry_le₃ nrm_unif upperLeftEmbedding_diagonal_zpow ex diagonal_conj_apply₄ unipotent_diagonal_conj₂ q_gt)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {m : ℕ}
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂ (uni_jFin sup_jFin comm1 adelicBlockEmbed_localEmbed)

theorem main : ConverseTheoremPreliminaries.St_base → NumberFieldPlaces.St_q1 → SymmetricFunctions.LocalIwasawaDecomposition₃ → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → LocalZetaFunction.St_chr → EisensteinSums.MirabolicCoefficientProperties → RecurrencesAndSeparation.CoefficientTranslationLinearity → LocalZetaFunction.LevelIffLocalLevel → GeneralLinearForms.Growth.LocalLevelBoundSteps.St_inj → LocalLevelBound.LevelTestFunctionTransforms → GeneralLinearForms.Growth.LocalLevelBoundSteps.LocalLevelBoundHeckeStep := by
  intro hB hq hiwa hlcF hlcF2 hlin _ hcoC hcoL _ hinj hft k _ _ _ _ v μ _ m c ϖ t h φ₀ h₀ Φ hU hϖ t0 ht hCl hNF hFx
  have hb := hB.bas
  have hc := hB.cmp
  have hm := hB.mat
  obtain ⟨V, hV, hvol⟩ := integralOperator_degree_zero_eq_mul (m := m) hb hc hlcF μ t0 ht
  refine ⟨V, hV, fun e g => ?_⟩
  rcases lt_trichotomy e 0 with he | he | he
  · rw [if_neg he.ne]
    unfold LocalMatrixIntegral
    rw [cut_neg hb t he]
    simp
  · subst he
    rw [if_pos rfl]
    exact hvol _ _ Φ hFx g
  rw [if_neg he.ne']
  obtain ⟨D, hD⟩ := hB.dif k
  have hIR := (hft k v μ m t (pv v D.val) (GeneralLinearForms.Proofs₂.FunctionalEquationGrowth.chrD (hb k) (hB.psi k).1 D hD v).1 t0 ht).1
  obtain ⟨ν, hν, hs⟩ := fsum' hb hq hlcF (m + 1) μ t e t0 (IR v t) hIR
  have hLj : HasLevelAlong v (finitePlaceEmbedding v) t Φ := fun κ hκ g => hFx κ hκ.1 (fun b => by
    have := hκ.2 (Fin.last m) b
    rw [Matrix.sub_apply, Matrix.one_apply] at this
    simpa only [eq_comm] using this) g
  have hs' := hs _ (finitePlaceEmbedding v) Φ hLj
  have hcf : IsCuspForm Φ := hCl.choose
  have hcont : Continuous Φ := hcf.cont
  have hinvq : IsInvariantRationalUnipotentFromRow (m + 1) Φ := ((hB.cusp k (m + 1) Φ).1 hcf).1
  have hact : LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (IR v t)) Φ = act (ν.mapDomain (finitePlaceEmbedding v)) Φ := funext fun g => by
    rw [hs']
    unfold WhittakerRays.act
    rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  have hmem : LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (IR v t)) Φ ∈ spn {v} Φ := by
    have : LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (IR v t)) Φ = ∑ y ∈ ν.support, ν y • fun g => Φ (g * finitePlaceEmbedding v y) := funext fun g => by
      rw [hs', Finset.sum_apply]; rfl
    rw [this]
    exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨((hc k (m + 1)).jF v y).1, fun u hu => ((hc k (m + 1)).jF v y).2.2 u (by simpa using hu)⟩, rfl⟩)
  refine congrFun (hinj k v m c h φ₀ h₀ Φ hU.1 hCl _ hmem fun y x hy => ?_) g
  have rt := (hB.co1 k (m + 1) c).rt 0
  have hW : IsLocalWhittakerType v c fun z => co c 0 Φ (y * finitePlaceEmbedding v z) := fun u g hu => by
    show co c 0 Φ (y * finitePlaceEmbedding v (u * g)) = _ * co c 0 Φ (y * finitePlaceEmbedding v g)
    rw [map_mul, ← mul_assoc, comm1 hc hy, mul_assoc,
      (hcoC k (m + 1) c Φ (m + 1) hcont hinvq 0 (Nat.zero_le _)).2.2.1 _ _ (((hm _ _).z0 _).2.2.1.1 (uni_jFin hb hc v hu)), sup_jFin hb hc hm]
  have hsw : ∀ g, co c 0 (LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (IR v t)) Φ) (y * finitePlaceEmbedding v g) = ν.sum fun z a => a * co c 0 Φ (y * finitePlaceEmbedding v (g * z)) := fun g => by
    rw [hact, hcoL k (m + 1) c 0 _ Φ hcont]
    unfold WhittakerRays.act
    rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
    simp only [map_mul, mul_assoc]
  have := core hb hc hm hB.dif hiwa hϖ hU ht hW (whittaker_of_eq_sum_translates hW ν hsw)
    (fun κ hκ hr g => by
      show co c 0 Φ (y * finitePlaceEmbedding v (g * κ)) = co c 0 Φ (y * finitePlaceEmbedding v g)
      rw [map_mul, ← mul_assoc, ← rt]
      congr 1
      exact funext fun x => hFx κ hκ hr x)
    (fun l hl => by
      show co c 0 Φ (y * finitePlaceEmbedding v (up m.le_succ _)) = 0
      rw [← adelicBlockEmbed_localEmbed hc]
      exact hNF.2 y l hy hl)
    (fun κ hκ hr g => by
      show co c 0 _ (y * finitePlaceEmbedding v (g * κ)) = co c 0 _ (y * finitePlaceEmbedding v g)
      rw [map_mul, ← mul_assoc, ← rt]
      congr 1
      exact funext fun x => integralOperator_mul_integralGL hb hlcF2 hlin hlcF (m + 1) μ (finitePlaceEmbedding v) Φ _ κ hκ (cutD_IR_mul_left_eq hb hc t e hκ hr) x)
    he ν (fun z hz => ⟨(hν z hz).1, by
      have := (hν z hz).2
      unfold IR at this
      by_contra hn
      exact this (if_neg fun h' => hn h'.2)⟩) hsw x
  rw [adelicBlockEmbed_localEmbed hc]
  exact this

end GeneralLinearForms.Proofs₂.LocalLevelBoundWhittakerSum.LevelBoundHeckeStep
end
