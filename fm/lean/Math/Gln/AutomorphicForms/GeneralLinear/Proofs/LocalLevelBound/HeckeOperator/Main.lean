import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalLevelBound.HeckeOperator.DegreeZero
import Gln.AutomorphicForms.GeneralLinear.Proofs.FunctionalEquationLevel.Growth.Part01
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.TorusReduction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalLevelBoundWhittakerSum
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalLevelBound
open GeneralLinearForms.Proofs₂.WhittakerSupportBound (el elementary_apply unipotent_elementary superdiagonal_diagonal_conj_elementary)
open GeneralLinearForms.Proofs₂.TorusLaurentExpansion (norm_sum_le_adicCompletion₂ norm_mul_entry_le₃ nrm_unif upperLeftEmbedding_diagonal_zpow ex diagonal_conj_apply₄ unipotent_diagonal_conj₂ q_gt)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {m : ℕ}
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂ (uni_jFin sup_jFin comm1 adelicBlockEmbed_localEmbed)

theorem whittaker_of_eq_sum_translates {c : k} {n : ℕ} {w w' : GL (Fin n) (v.adicCompletion k) → ℂ} (hW : IsLocalWhittakerType v c w) (ν : GL (Fin n) (v.adicCompletion k) →₀ ℂ)
    (hs : ∀ g, w' g = ν.sum fun y a => a * w (g * y)) : IsLocalWhittakerType v c w' := fun y g hy => by
  rw [hs, hs, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by rw [mul_assoc, hW _ _ hy]; ring

theorem main : ConverseTheoremPreliminaries.St_base → NumberFieldPlaces.St_q1 → SymmetricFunctions.LocalIwasawaDecomposition₃ → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → LocalZetaFunction.St_chr → EisensteinSums.MirabolicCoefficientProperties → RecurrencesAndSeparation.CoefficientTranslationLinearity → LocalZetaFunction.LevelIffLocalLevel → LocalLevelBound.St_inj → LocalLevelBound.LevelTestFunctionTransforms → LocalLevelBound.HeckeActionOnLevelVector := by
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
