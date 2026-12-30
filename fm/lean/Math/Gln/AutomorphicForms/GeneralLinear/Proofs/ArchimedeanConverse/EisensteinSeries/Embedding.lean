import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.EisensteinSeries.LeviBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliEigenvalues.PlaceEmbedding
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.RankinSelbergUnfolding.LogDeterminantNearIdentity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinSections
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse

open GeneralLinearForms.Proofs₂.RealCapelliEigenvalues (eA pA archEmbedding_eq_matrixEmbedding archProjection_eq_map archProjection_archEmbedding gA_jA_eq_one_of_ne)
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk (map_blockDiag₂ map_uni unipotent_val_eq_reindex_fromBlocks um)
open GeneralLinearForms.Proofs₂.SectionParabolicEquivariance (mu um_mu_cancel blockDiag_one₃)
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] {n i l : ℕ}

lemma ext_A (hc : AdelicGLComponentProperties k n) (A : UniformInfinitePlaces k ℝ ι) (g h : G k n) (h1 : ∀ σ, gA A σ g = gA A σ h) (h2 : ∀ v, gv v g = gv v h) : g = h := by
  refine hc.ext g h (Units.ext (Matrix.ext fun a b => A.E.injective (funext fun σ => ?_))) h2
  exact congrArg (fun x : GL (Fin n) ℝ => x.val a b) (h1 σ)

lemma localComponent_archEmbedding (hc : AdelicGLComponentProperties k n) (A : UniformInfinitePlaces k ℝ ι) (τ : ι) (x : GL (Fin n) ℝ) (v : Pl k) : gv v (jA A τ x : G k n) = 1 :=
  (hc.jE (A.infinitePlaceEmbedding₃ τ x)).2 v

lemma jA_bl_eq_bl (hc : St_cmp) (A : UniformInfinitePlaces k ℝ ι) (τ : ι) (a : GL (Fin i) ℝ) (d : GL (Fin l) ℝ) :
    (jA A τ (bl a d) : G k (i + l)) = bl (jA A τ a) (jA A τ d) := by
  refine ext_A (hc k (i + l)) A _ _ (fun σ => ?_) fun v => ?_
  · rw [archProjection_eq_map A σ (bl _ _), map_blockDiag₂, ← archProjection_eq_map, ← archProjection_eq_map]
    by_cases h : τ = σ
    · subst h; rw [archProjection_archEmbedding, archProjection_archEmbedding, archProjection_archEmbedding]
    · rw [gA_jA_eq_one_of_ne A h, gA_jA_eq_one_of_ne A h, gA_jA_eq_one_of_ne A h, blockDiag_one₃]
  · rw [localComponent_archEmbedding (hc k (i + l))]
    show 1 = GeneralLinearGroup.map (pv v) (bl _ _)
    rw [map_blockDiag₂]
    show 1 = bl (gv v (jA A τ a)) (gv v (jA A τ d))
    rw [localComponent_archEmbedding (hc k i), localComponent_archEmbedding (hc k l), blockDiag_one₃]

lemma emb_uni {R R' : Type} [CommRing R] [CommRing R'] (e : R →ₙ+* R') {j : ℕ} (y : Blk n j → R) :
    emb e (uni y : GL (Fin n) R) = uni (e ∘ y) := by
  apply Units.ext
  ext a b
  show (1 + (((1 : Matrix (Fin n) (Fin n) R) + blk y) - 1).map e) a b = (1 + blk (e ∘ y)) a b
  rw [add_sub_cancel_left]
  simp only [Matrix.add_apply, Matrix.map_apply, blk, Matrix.of_apply]
  congr 1
  split_ifs <;> simp

lemma hi_uni (u : Fin i → Fin l → ℝ) : hi u = uni (mu (of u)) := by
  apply Units.ext
  rw [unipotent_val_eq_reindex_fromBlocks, um_mu_cancel]; rfl

lemma exists_jA_hi_eq_uni (A : UniformInfinitePlaces k ℝ ι) (τ : ι) (u : Fin i → Fin l → ℝ) : ∃ u' : Blk (i + l) i → Ad k, (jA A τ (hi u) : G k (i + l)) = uni u' :=
  ⟨_, by rw [hi_uni, archEmbedding_eq_matrixEmbedding, emb_uni]⟩

lemma logNormDet_jA (hc : AdelicGLComponentProperties k n) (A : UniformInfinitePlaces k ℝ ι) (τ : ι) (m : GL (Fin n) ℝ) : lnd (jA A τ m : G k n) = Real.log (md m.val.det) := by
  show lnd (jE (A.infinitePlaceEmbedding₃ τ m)) = _
  rw [GeneralLinearForms.Proofs₂.LogDeterminantNearIdentity.log_norm_det_arch_embedding hc, A.nrm]
  have key : ∀ σ, A.E ((A.infinitePlaceEmbedding₃ τ m).val.det) σ = (gA A σ (jA A τ m : G k n)).val.det := fun σ => by
    have e : gA A σ (jA A τ m : G k n) = A.gI σ (A.infinitePlaceEmbedding₃ τ m) := by
      show A.gI σ (glInfiniteComponent (jE (A.infinitePlaceEmbedding₃ τ m))) = _
      rw [(hc.jE _).1]
    rw [e]
    exact RingHom.map_det ((Pi.evalRingHom (fun _ : ι => ℝ) σ).comp A.E.toRingHom) _
  congr 1
  rw [Finset.prod_eq_single τ]
  · rw [key, archProjection_archEmbedding]
  · intro σ _ hσ
    rw [key, gA_jA_eq_one_of_ne A (Ne.symm hσ)]; simp [md]
  · simp

end GeneralLinearForms.Proofs₂.EisensteinSections
