import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.HaarMeasureAtInfinity
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.GeneralLinearDensity
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.GodementJacquet.EmbeddingContinuity
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.Admissibility.Embeddings
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.AdelicComparison.IteratedIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.AdelicGroup.MatrixEntries

open NumberField Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicIteratedConvolution
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.Proofs₂.AdmissibilityTransfer (placeProjection_placeInclusion placeProjection_placeInclusion_of_ne)
open GeneralLinearForms.Proofs₂.AdelicGroupComponents (cont_map cont_emb)
variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n m : ℕ}

theorem cpt_F {F : GL (Fin n) 𝕜 → ℂ} (h : Cpt (ex0 F)) : Continuous F ∧ HasCompactSupport F := by
  have e1 : ex0 F ∘ MatrixIwasawaIntegration.e = F := GeneralLinearForms.Proofs₂.GeneralLinearHaarMeasure₂.ex_val F
  refine ⟨by rw [← e1]; exact h.1.comp MatrixIwasawaIntegration.emb.continuous, ?_⟩
  refine HasCompactSupport.intro (MatrixIwasawaIntegration.emb.isInducing.isCompact_preimage' h.2.1 fun x hx => ?_) fun x hx => ?_
  · obtain ⟨u, hu⟩ := h.2.2 hx
    exact ⟨u, by rw [← of.injective.eq_iff]; exact hu⟩
  · rw [← e1]; exact image_eq_zero_of_notMem_tsupport (f := ex0 F) hx

def EnumeratedPlaceProduct (A : UniformInfinitePlaces k 𝕜 ι) (σ : Fin m ≃ ι) (o : Fin m → GL (Fin n) 𝕜) : GL (Fin n) (EE k) :=
  (List.ofFn fun a => A.infinitePlaceEmbedding₃ (σ a) (o a)).prod

theorem placeProjection_enumeratedPlaceProduct (A : UniformInfinitePlaces k 𝕜 ι) (σ : Fin m ≃ ι) (o : Fin m → GL (Fin n) 𝕜) (a : Fin m) : A.gI (σ a) (EnumeratedPlaceProduct A σ o) = o a := by
  unfold EnumeratedPlaceProduct
  rw [map_list_prod, List.map_ofFn, prod_single m _ a fun b hb => ?_]
  · exact placeProjection_placeInclusion A _ _
  · exact placeProjection_placeInclusion_of_ne A (fun e => hb (σ.injective e).symm) _

theorem eq_of_placeProjection_eq (A : UniformInfinitePlaces k 𝕜 ι) {x y : GL (Fin n) (EE k)} (h : ∀ i, A.gI i x = A.gI i y) : x = y := by
  apply Units.ext
  refine Matrix.ext fun a b => ?_
  apply A.E.injective
  funext i
  exact congrArg (fun z : GL (Fin n) 𝕜 => z.val a b) (h i)

def EnumeratedPlaceEquiv (A : UniformInfinitePlaces k 𝕜 ι) (σ : Fin m ≃ ι) : GL (Fin n) (EE k) ≃* (Fin m → GL (Fin n) 𝕜) where
  toFun x a := A.gI (σ a) x
  invFun := EnumeratedPlaceProduct A σ
  left_inv x := eq_of_placeProjection_eq A fun i => by
    have := placeProjection_enumeratedPlaceProduct A σ (fun a => A.gI (σ a) x) (σ.symm i)
    simpa using this
  right_inv o := funext fun a => placeProjection_enumeratedPlaceProduct A σ o a
  map_mul' x y := funext fun a => map_mul _ _ _

theorem cont_Ps (A : UniformInfinitePlaces k 𝕜 ι) (σ : Fin m ≃ ι) : Continuous (EnumeratedPlaceEquiv (n := n) A σ) :=
  continuous_pi fun a => cont_map _ ((continuous_apply (σ a)).comp A.cont)

theorem placeInclusion_continuous (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) : Continuous (A.infinitePlaceEmbedding₃ i : GL (Fin n) 𝕜 → GL (Fin n) (EE k)) := by
  have h : Continuous (fun x : 𝕜 => (Pi.single i x : ι → 𝕜)) := by
    refine continuous_pi fun l => ?_
    by_cases h : l = i
    · subst h; simp only [Pi.single_eq_same]; exact continuous_id
    · simpa [Pi.single_apply, h] using continuous_const
  exact cont_emb (A.s i) (A.conti.comp h)

theorem cont_Th (A : UniformInfinitePlaces k 𝕜 ι) (σ : Fin m ≃ ι) : Continuous (EnumeratedPlaceEquiv (n := n) A σ).symm := by
  show Continuous (EnumeratedPlaceProduct A σ)
  unfold EnumeratedPlaceProduct
  simp only [List.ofFn_eq_map]
  exact continuous_list_prod _ fun a _ => (placeInclusion_continuous A _).comp (continuous_apply a)

theorem prod_jA_eq_jE_Th (A : UniformInfinitePlaces k 𝕜 ι) (σ : Fin m ≃ ι) (o : Fin m → GL (Fin n) 𝕜) :
    (List.ofFn fun a => jA A (σ a) (o a)).prod = jE (EnumeratedPlaceProduct A σ o) := by
  unfold EnumeratedPlaceProduct
  rw [map_list_prod, List.map_ofFn]; rfl

theorem ex_sig (ι : Type) [Fintype ι] : ∃ (m : ℕ) (σ : Fin m ≃ ι), (Finset.univ : Finset ι).toList = List.ofFn σ :=
  ⟨_, List.Nodup.getEquivOfForallMemList _ (Finset.nodup_toList _) (fun x => Finset.mem_toList.2 (Finset.mem_univ x)),
    (List.ofFn_get _).symm⟩

end GeneralLinearForms.Proofs₂.AdelicIteratedConvolution
