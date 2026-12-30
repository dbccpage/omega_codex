import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CompactSupportClasses.AdaptedPartition
import Gln.ArtinConjecture.GaloisFields.Topology.CompactRepresentatives.CompactSupport
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.ListCochains.AcyclicHomotopy
namespace ArtinSoluble.X.Z4
open NumberField ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.StraightSimplexDeRham ArtinGaloisProofs.WhitneyFormSplit

theorem exists_closed (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N)
    (E : Type) [Fintype E] [DecidableEq E] (e : E ≃ (K →+* ℂ)) (Φ : Finset E) (𝒱 : L.Loc.Weight N) (k : E → ℤ)
    (eq : X.δ ≃ (E → 𝒱.d)) (hM : Match X e Φ 𝒱 k X.U eq) (hS : X.Std) (η : L.Op.AdelicCochain K N ℂ (E → 𝒱.d))
    (hη : L.Op.IsComplexCochain (L.Op.complexTwistedRep e 𝒱 k) X.U η) (hc : Z.K.cob η = 0) (hdeg : ∀ s, s.length ≠ X.q + 1 → η s = 0) (rel : ∀ s, ¬ L.Op.Spans s → η s = 0) :
    ∃ w0 : X.ValuedDifferentialForm X.q, X.Closed false w0 ∧ L.Op.Exact (L.Op.IsComplexCochain (L.Op.complexTwistedRep e 𝒱 k) X.U) (fun s a j => η s a j - dRγ X w0 s a (eq.symm j)) := by
  obtain ⟨φ, P, ad⟩ := exists_adapted hS (ArtinGalois.WhitneyFormsOnLists.equivariantPartitionOfUnityExists_holds K N X hS).choose_spec
  obtain ⟨Wh, O⟩ := exists_isWhitneyFormSystem whitneyFormProperties_holds P
  refine ⟨WhitneyFormOfCochain Wh φ η eq, ArtinGaloisProofs.CompactRepresentative.cptOfFar_holds K N X _ _ (1 / 4) hS (by norm_num) ⟨⟨fun a => (W_smooth_d O P locallyFiniteFormSums_holds η eq a).1,
    fun g x hx a v => W_eqv O P hM hη g hx a v, fun u hu x _ a => W_lev P η eq hη.right hu x a,
    fun r hr x hx a v => W_scale O P η eq r hr hx a v, fun x hx a v i hv => W_basic O P η eq hx a v i hv⟩,
    fun a x hx => W_closed O P locallyFiniteFormSums_holds η eq hc a hx⟩ fun a x hx s => ad.wf_eq_zero O eq rel hx s, ?_⟩
  simp only [integral_whitneyForm_eq_kernel_op O P η eq hdeg]
  exact ArtinGalois.WhitneyFormsOnLists.htpyAlg_holds K N _ _ X.U _ X.q (isIdentityLiftKernel_kern O P) η hη hc hdeg

end ArtinSoluble.X.Z4
