import Gln.ArtinConjecture.AllFieldsProofs.Operators.GammaKernel.ExtensionStatement
import Gln.ArtinConjecture.AllFieldsProofs.Operators.GammaKernelExtension.LatticeIndicatorProduct
import Gln.ArtinConjecture.AllFieldsProofs.Operators.GammaKernelExtension.ConstantTermCount
import Gln.ArtinConjecture.AllFieldsProofs.Operators.GammaKernelExtension.BlockDecomposition
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section

namespace ArtinAllFieldsProofs.BlockIntegralLattice
open Filter
open ArtinAllFields.EF.Op ArtinAllFields.Cx ArtinAllFields.Ch
open ArtinSoluble.L.Loc (Curve Model)
open ArtinSoluble.L.Op (Quad Good Witt Idx away)

theorem nodeExt : ArtinAllFieldsProofs.GammaKernelAssembly.NodeExt := by
  intro p _ 𝔈 K _ F k _ _ Q L _ _ 𝔰 a b _ _ ψ₁ ψ₂ h₁ h₂
  classical
  let e := (ArtinAllFieldsProofs.GammaKernelAssembly.eb 𝔰 a).prod (ArtinAllFieldsProofs.GammaKernelAssembly.eb 𝔰 b)
  let ψ : Fin (dimX L a) ⊕ Fin (dimX L b) → k → ℤ := Sum.elim ψ₁ ψ₂
  let Λ₀ := (intMat L (Fin a) (Fin b)).prod (intMat L (Fin b) (Fin a))
  have hΛ : ArtinSoluble.L.Op.IsLattice Λ₀ := isLattice_prod (isLattice_intMat L _ _) (isLattice_intMat L _ _)
  have hψ : ∀ i, Good 𝔰.cut (∅ : Set (Submodule k k)) (ψ i) := by
    rintro (i | i)
    · exact h₁ i
    · exact h₂ i
  refine ⟨phi p (dec k L a b) e Λ₀ ψ, ?_, ?_⟩
  · rintro U ⟨T, hT0, hTu, rfl⟩
    obtain ⟨i₀, hi₀⟩ := (Set.ne_univ_iff_exists_notMem T).1 hTu
    obtain ⟨i₁, hi₁⟩ := Set.nonempty_iff_ne_empty.2 hT0
    refine good_phi _ _ _ _ _ hΛ hψ _ i₀ ?_ i₁ ?_
    · intro u hu
      have hle : above k (e '' T) ≤
          LinearMap.ker ((e.coord i₀).comp ((LinearMap.fst k _ _).comp (dec k L a b).toLinearMap)) := by
        rw [ArtinAllFields.EF.Op.above, Submodule.span_le]
        rintro _ ⟨l, hl, w, -, rfl⟩
        simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
          dec_tri, LinearMap.fst_apply, Module.Basis.coord_apply]
        rcases hl with rfl | ⟨j, hj, rfl⟩
        · simp
        · have : j ≠ i₀ := fun h => hi₀ (h ▸ hj)
          simp [this]
      simpa using hle hu
    · rw [dec_symm_zero]
      apply Submodule.subset_span
      exact ⟨e i₁, Set.mem_insert_of_mem _ ⟨i₁, hi₁, rfl⟩, 0, Set.mem_univ _, rfl⟩
  · have norms_le_uniformBound : {n | ¬ p ∣ n} ∈ big p :=
      Filter.mem_iInf_of_mem 1 (Filter.mem_iInf_of_mem (Nat.Prime.not_dvd_one Fact.out)
        (Filter.mem_principal.2 fun n hn => hn.2))
    filter_upwards [norms_le_uniformBound] with n hn
    obtain ⟨N, hN, hr⟩ := ratTerm_eq hn (phi p (dec k L a b) e Λ₀ ψ) (fun l => ArtinAllFieldsProofs.GammaKernelAssembly.prodFun p e ψ l)
      (fun l w => by
        rw [phi, dec_tri]
        congr 1
        simp only [Set.indicator_apply, SetLike.mem_coe, Λ₀, mem_away_prod, zero_mem, and_true])
    refine ⟨N, hN, fun l => ?_⟩
    rw [hr]
    congr 1
    unfold ArtinAllFieldsProofs.GammaKernelAssembly.prodFun
    rw [Fintype.prod_sum_type]
    simp [e, ψ, Module.Basis.prod_repr_inl, Module.Basis.prod_repr_inr]

end ArtinAllFieldsProofs.BlockIntegralLattice
