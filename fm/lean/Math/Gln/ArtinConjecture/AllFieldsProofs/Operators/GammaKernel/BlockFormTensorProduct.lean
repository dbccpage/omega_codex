import Gln.ArtinConjecture.AllFieldsProofs.Operators.GammaKernel.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section

namespace ArtinAllFieldsProofs.GammaKernelAssembly
open ArtinAllFields.EF.Op ArtinAllFields.Cx ArtinAllFields.Ch
open ArtinSoluble.L.Loc (Curve Model)
open ArtinSoluble.L.Op (Quad Good Witt Idx)
open ArtinSoluble.C.Rec (Pole)

def NodeProd : Prop := ∀ {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : ArtinSoluble.L.PField p} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K}
  {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {L : IntermediateField ℚ ArtinSoluble.Qb} [NumberField L] [Algebra k L]
  (𝔰 : OneStage Q L F) (N : ℕ) [NeZero N], ∃ u : ℤˣ, ∀ ψ : Fin (dimX L N) → k → ℤ,
  (∀ i, Good 𝔰.cut (∅ : Set (Submodule k k)) (ψ i)) →
    form 𝔰 N ψ = u • ArtinSoluble.L.Op.ZetaOperatorConstruction.wt 𝔈 (Tm.mx (Tm.cv (fun _ : Unit => F) 𝔰.X) (𝔰.basis N))
      (fun α => ∏ j, 𝔰.μ (ψ (numIdx 𝔰 N j)) (ArtinSoluble.L.Loc.subPole (fun _ : Unit => j) α))


theorem nodeProd : NodeProd := by
  intro p _ 𝔈 K _ F k _ _ Q L _ _ 𝔰 N _
  have := Tm.nonempty_idx (fun _ : Unit => F) N 𝔰.X
  obtain ⟨u, hu⟩ := Tm.exists_sign_apt_comp_equiv k N L (Dual (fun _ : Unit => F) N) (numIdx 𝔰 N).symm
  refine ⟨u, fun ψ gψ => ?_⟩
  have hB : ⇑(eb 𝔰 N) ∘ (numIdx 𝔰 N).symm.symm = ⇑(𝔰.basis N) := by
    funext j; simp [eb]
  have good : ∀ T ≠ Set.univ, Good 𝔰.cut {Submodule.span k (𝔰.basis N '' T)} (prodFun p (eb 𝔰 N) ψ) := by
    intro T hT
    have h1 : numIdx 𝔰 N '' T ≠ Set.univ := fun h => hT (by
      rw [← (numIdx 𝔰 N).symm_image_image T, h, Set.image_univ_of_surjective (numIdx 𝔰 N).symm.surjective])
    have := nodeGoodProd 𝔰.cut (eb 𝔰 N) ψ gψ _ h1
    rw [Equiv.symm_symm] at hB
    rwa [Set.image_image, show (fun x => (eb 𝔰 N) (numIdx 𝔰 N x)) = ⇑(𝔰.basis N) from hB] at this
  obtain ⟨-, g, hg⟩ := Tm.exists_apt_flag_eq_ex_axes 𝔰 (𝔰.basis N) good
  unfold form
  rw [hu, hB, hg]
  have e : prodFun p (eb 𝔰 N) ψ ∘ (𝔰.basis N).equivFun.symm =
      fun x => ∑ _i : Unit, ((∏ j, ψ (numIdx 𝔰 N j) (x j) : ℤ) : Witt p) * 1 := by
    funext x
    simp only [Function.comp_apply, prodFun, eb, Module.Basis.repr_reindex_apply, Module.Basis.equivFun_symm_apply,
      Finset.univ_unique, Finset.sum_singleton, mul_one, Int.cast_prod]
    rw [← (numIdx 𝔰 N).prod_comp]
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [e]
  funext α
  rw [Pi.smul_apply, Tm.ex_prods (Tm.isK N 𝔰) (Tm.isUnit_matrixInBasis_coordVector _ 𝔰.X _) g (I := Unit) (ψ := fun _ j => ψ (numIdx 𝔰 N j))
    (fun _ _ => gψ _) (fun _ => 1) α]
  simp

end ArtinAllFieldsProofs.GammaKernelAssembly
