import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.PadicLogarithm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Places.GaloisInertia

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open NumberField
open scoped Pointwise

theorem cg_mem (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Algebra ℚ Ω] [IsScalarTower ℚ K Ω] (H : Subgroup (Ω ≃ₐ[ℚ] Ω))
    (h1 : ∀ g : Ω ≃ₐ[K] Ω, g.restrictScalars ℚ ∈ H) (h2 : ∀ c : (Ω ≃ₐ[ℚ] Ω), IsComplexConjugationMap c → c ∈ H) (g : Ω ≃ₐ[ℚ] Ω)
    (hg : ∀ y ∈ maximalRealSubfield K, g (algebraMap K Ω y) = algebraMap K Ω y) : g ∈ H := by
  have : Algebra.IsAlgebraic K Ω := IsAlgClosure.isAlgebraic
  have : IsAlgClosure ℚ Ω := ⟨IsAlgClosure.isAlgClosed K, Algebra.IsAlgebraic.trans ℚ K Ω⟩
  have : IsGalois ℚ Ω := gal_isGalois ℚ Ω
  let L := (IsScalarTower.toAlgHom ℚ K Ω).fieldRange
  have : FiniteDimensional ℚ L := (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom ℚ K Ω)).toLinearEquiv.finiteDimensional
  have ho : IsOpen (H : Set (Ω ≃ₐ[ℚ] Ω)) := Subgroup.isOpen_mono (H₁ := L.fixingSubgroup)
    (fun t ht => h1 (AlgEquiv.ofRingEquiv (f := t.toRingEquiv) fun y => ht ⟨_, y, rfl⟩)) L.fixingSubgroup_isOpen
  have e := InfiniteGalois.fixingSubgroup_fixedField (⟨H, H.isClosed_of_isOpen ho⟩ : ClosedSubgroup _)
  refine e.le fun x => ?_
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) x).2 fun t => hx ⟨_, h1 t⟩
  refine hg y fun φ => ?_
  obtain ⟨σ, hσ⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) (ComplexEmbedding.lift Ω φ)
    (ComplexEmbedding.conjugate (ComplexEmbedding.lift Ω φ)) (Subsingleton.elim _ _)
  have h3 : ∀ z, ComplexEmbedding.lift Ω φ (σ.symm z) = starRingEnd ℂ (ComplexEmbedding.lift Ω φ z) := fun z => DFunLike.congr_fun hσ z
  have h4 : σ.symm (algebraMap K Ω y) = algebraMap K Ω y := hx ⟨_, h2 σ.symm ⟨_, h3⟩⟩
  have h5 := h3 (algebraMap K Ω y)
  rw [h4, ComplexEmbedding.lift_algebraMap_apply] at h5
  exact h5.symm

theorem rationalGaloisTowerLemma_holds : RationalGaloisTowerLemma := by
  intro K Ω _ _ _ _ _ _ _ H h1 h2 w w' hw hw' h
  have : Algebra.IsAlgebraic K Ω := IsAlgClosure.isAlgebraic
  have : IsAlgClosure (maximalRealSubfield K) Ω := ⟨IsAlgClosure.isAlgClosed K, Algebra.IsAlgebraic.trans _ K Ω⟩
  obtain ⟨g, hg⟩ := gal_trans (maximalRealSubfield K) Ω w w' (by ext a; exact SetLike.ext_iff.1 h a)
  refine ⟨AlgEquiv.ofRingEquiv (f := g.toRingEquiv) fun q => DFunLike.congr_fun (Subsingleton.elim ((g : Ω →+* Ω).comp (algebraMap ℚ Ω)) (algebraMap ℚ Ω)) q,
    cg_mem K Ω H h1 h2 _ fun y hy => g.commutes ⟨y, hy⟩, ?_⟩
  rw [hg]
  ext a
  simp only [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  rfl
end ProPGrothendieck.MeasureValuedCocycles
