import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RepresentationTheory.SchurLemma.FiniteDimensionality

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.SchurLemmaEigenvalue
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.CuspFormJointEigenvectors

theorem main : ConverseTheoremPreliminaries.SliceMeasureIntegration → ClassAdmissibility.ClassInnerProductProperties → KernelOperatorPreservesInvariantSpace → BumpProductMapsToSmoothVectors → BumpOperatorLinear → ElementAtInfinityEqProductOfParts → BumpOperatorsJointEigenvector → BumpProductRieszRepresentation → SchurLemmaAtInfinitePlace := by
  intro hslz hipT hU hS hN hpjE heig hrz k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M 𝒰 hμ hcs hne i
  have : IsFiniteMeasure (mu0 k f.n) := (hslz k f.n f.pos).1
  obtain ⟨β, c, hβc, ⟨φ₀, hφ₀U, hφ₀0, hφ₀e⟩, hfd⟩ := heig k 𝕜 μ ι A f M 𝒰 hμ hcs hne
  have hβ : ∀ j, IsSymmetricBumpKernel (β j) := fun j => (hβc j).1
  choose Tj hTj using fun j => exB (A := A) hU hN hμ hcs j (β j) (hβ j)
  obtain ⟨T, hTd⟩ : ∃ T : Module.End ℂ 𝒰, T = ((Finset.univ : Finset ι).toList.map Tj).prod := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c' : ℂ, c' = (((Finset.univ : Finset ι).toList.filter (· ≠ i)).map c).prod := ⟨_, rfl⟩
  have hTc : ∀ v : 𝒰, ⇑(T v).1 = archKernelOperatorProd μ A β v.1 := fun v => by rw [hTd]; exact coe_list β Tj hTj _ v
  have htr : ∀ (j : ι) (x : GL (Fin f.n) (RankinSelbergDefinitions.EE k)), (∀ z, (jE x : G k f.n) * jA A j z = jA A j z * jE x) → ∀ a : 𝒰, Tj j (RestrictedRightTranslation₂ hcs x a) = RestrictedRightTranslation₂ hcs x (Tj j a) := by
    intro j x hx a
    refine Subtype.ext (BoundedContinuousFunction.ext fun g => ?_)
    rw [Rr_apply_eq_mul_jE, hTj, hTj]
    exact cJ_translate_of_comm j _ a.1 (jE x) hx g
  have hy : Hy (bf 𝒰) (fun x => RestrictedRightTranslation₂ hcs (A.infinitePlaceEmbedding₃ i x)) Tj c i T c' :=
    { cs := s_cs
      df := s_df hipT hcs
      p1 := fun a => by show RestrictedRightTranslation₂ hcs (A.infinitePlaceEmbedding₃ i 1) a = a; rw [map_one, Rr_one_apply]
      pm := fun x z a => by show RestrictedRightTranslation₂ hcs (A.infinitePlaceEmbedding₃ i x) (RestrictedRightTranslation₂ hcs (A.infinitePlaceEmbedding₃ i z) a) = RestrictedRightTranslation₂ hcs (A.infinitePlaceEmbedding₃ i (x * z)) a; rw [Rr_Rr_eq_Rr_mul, map_mul]
      pu := fun x a b => by show bf 𝒰 (RestrictedRightTranslation₂ hcs (A.infinitePlaceEmbedding₃ i x) a) b = bf 𝒰 a (RestrictedRightTranslation₂ hcs (A.infinitePlaceEmbedding₃ i x⁻¹) b); rw [restrictedRightTranslation_adjoint hipT, map_inv]
      ts := fun j a b => integral_convolution_mul_conj_symm hU hμ hcs j (β j) (hβ j) (Tj j) (hTj j) a b
      tp := fun j hj x a => htr j _ (fun z => (GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.commute_place_embedding A (Ne.symm hj) x z).eq) a
      bn := fun a w h => form_convolution_eq_zero_of_orthogonal hU hμ hcs i (β i) (hβ i) (Tj i) (hTj i) a w h
      hT := fun v h1 h2 => by
        have := list_eig Tj c i v h1 h2 _ (Finset.nodup_toList Finset.univ)
        rw [hTd, hc', this]; simp
      c0 := by
        rw [hc']
        refine List.prod_ne_zero fun h => ?_
        obtain ⟨j, _, hj⟩ := List.mem_map.1 h
        exact (hβc j).2 hj
      ci := (hβc i).2
      rz := fun ψ hst u => exists_riesz_representative_mem hrz hμ hcs β hβ T hTc _ (OrbitOrthogonal (bf 𝒰) (fun x => RestrictedRightTranslation₂ hcs (A.infinitePlaceEmbedding₃ i x)) ψ) (fun _ => Iff.rfl) hst u }
  have := fd β c Tj hTj hfd
  have hψ : (⟨φ₀, hφ₀U⟩ : 𝒰) ∈ JointEigenspace₄ Tj c := fun j => by
    refine Subtype.ext (DFunLike.coe_injective ?_)
    rw [hTj]; exact hφ₀e j
  obtain ⟨φ, hφW, hφ0, hφ⟩ := pure hy hψ (fun h => hφ₀0 (congrArg Subtype.val h))
  have hTφ : T φ = (c' * c i) • φ := by
    rw [hy.hT φ (fun j _ => hφW j) (fun j _ => by rw [hφW i, map_smul, hφW j, smul_comm]), hφW i, smul_smul]
  have hTV : T φ ∈ OrbitDoubleOrthogonal (bf 𝒰) (fun x => RestrictedRightTranslation₂ hcs (A.infinitePlaceEmbedding₃ i x)) φ := by
    rw [hTφ]; exact Submodule.smul_mem _ _ (self_mem hy φ)
  obtain ⟨v', hv'U, hv'e, hv'S, _⟩ := hS k 𝕜 μ ι A f M 𝒰 hμ hcs β hβ φ.1 φ.2
  have hv' : v' = (T φ).1 := DFunLike.coe_injective (by rw [hv'e, hTc])
  subst hv'
  have hex : ∀ y : GL (Fin f.n) (RankinSelbergDefinitions.EE k), ∃ l : ℂ, A.gI i y = 1 → ∀ a ∈ OrbitDoubleOrthogonal (bf 𝒰) (fun x => RestrictedRightTranslation₂ hcs (A.infinitePlaceEmbedding₃ i x)) φ, ∀ b ∈ OrbitDoubleOrthogonal (bf 𝒰) (fun x => RestrictedRightTranslation₂ hcs (A.infinitePlaceEmbedding₃ i x)) φ,
      bf 𝒰 (RestrictedRightTranslation₂ hcs y a) b = l * bf 𝒰 a b := by
    intro y
    by_cases hyy : A.gI i y = 1
    · obtain ⟨l, hl⟩ := hφ (RestrictedRightTranslation₂ hcs y) (RestrictedRightTranslation₂ hcs y⁻¹) (restrictedRightTranslation_adjoint hipT hcs y)
        (fun x a => by
          refine Subtype.ext (BoundedContinuousFunction.ext fun g => ?_)
          show a.1 (g * jE y * jA A i x) = a.1 (g * jA A i x * jE y)
          rw [mul_assoc, mul_assoc, comm_y hpjE hyy])
        (fun a => (htr i y (comm_y hpjE hyy) a).symm)
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h => absurd h hyy⟩
  choose ϰ hϰ using hex
  refine ⟨(T φ).1, (T φ).2, fun h => ?_, hv'S, ϰ, fun y hyy x x' => ?_⟩
  · have h1 : T φ = 0 := Subtype.ext h
    rw [hTφ] at h1
    rcases smul_eq_zero.1 h1 with h2 | h2
    · exact (mul_ne_zero hy.c0 hy.ci) h2
    · exact hφ0 h2
  · have := hϰ y hyy _ (V_P hy hTV x) _ (V_P hy hTV x')
    have e : (fun g => (T φ).1 (g * jA A i x * jE y)) = ⇑(RestrictedRightTranslation₂ hcs y (RestrictedRightTranslation₂ hcs (A.infinitePlaceEmbedding₃ i x) (T φ))).1 := by
      funext g
      show (T φ).1 (g * jA A i x * jE y) = (T φ).1 (g * jE y * jA A i x)
      rw [mul_assoc, mul_assoc, comm_y hpjE hyy]
    rw [e]
    exact this

end GeneralLinearForms.Proofs₂.SchurLemmaEigenvalue
