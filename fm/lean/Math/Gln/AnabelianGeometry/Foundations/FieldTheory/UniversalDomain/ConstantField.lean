import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.ExtendAutomorphism

noncomputable section

namespace PadicSections.G.BaseAlgebraicClosureImage

open Polynomial IntermediateField

theorem mem_of_int {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    (L : IntermediateField K Ω) (hL : IsAlgClosed L) {x : Ω} (hx : IsIntegral L x) : x ∈ L := by
  have h1 : (minpoly L x).natDegree = 1 :=
    natDegree_eq_of_degree_eq_some (IsAlgClosed.degree_eq_one_of_irreducible L (minpoly.irreducible hx))
  obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.1 h1
  exact hc ▸ c.2

theorem fixed_mem {K Ω : Type} [Field K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    (L : IntermediateField K Ω) (hL : IsAlgClosed L) (a : Ω)
    (hfix : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) → σ a = a) : a ∈ L := by
  classical
  by_contra ha
  have htr : Transcendental L a := fun h => ha (mem_of_int L hL h.isIntegral)
  have hs : AlgebraicIndepOn L id ({a} : Set Ω) :=
    (algebraicIndependent_singleton_iff (⟨a, rfl⟩ : ({a} : Set Ω))).2 htr
  obtain ⟨t, hst, hv⟩ := exists_isTranscendenceBasis_superset hs
  let i0 : t := ⟨a, hst rfl⟩
  let f : t → MvPolynomial t L := fun i => if i = i0 then MvPolynomial.X i + 1 else MvPolynomial.X i
  let g : t → MvPolynomial t L := fun i => if i = i0 then MvPolynomial.X i - 1 else MvPolynomial.X i
  let φ : MvPolynomial t L ≃ₐ[L] MvPolynomial t L :=
    AlgEquiv.ofAlgHom (MvPolynomial.aeval f) (MvPolynomial.aeval g)
      (by
        apply MvPolynomial.algHom_ext; intro i
        by_cases h : i = i0 <;> simp [f, g, h])
      (by
        apply MvPolynomial.algHom_ext; intro i
        by_cases h : i = i0 <;> simp [f, g, h])
  obtain ⟨σ, hσ⟩ := PadicSections.G.AutomorphismExtension.ext_aut (Subtype.val : t → Ω) hv hv φ.toRingEquiv
  have hL' : ∀ c ∈ L, σ c = c := by
    intro c hc
    have := hσ (MvPolynomial.C ⟨c, hc⟩)
    simpa [φ] using this
  let σK : Ω ≃ₐ[K] Ω := AlgEquiv.ofRingEquiv (f := σ) (fun x => by
    have := hL' (algebraMap K Ω x) (IntermediateField.algebraMap_mem L x)
    simpa using this)
  have h1 := hfix σK hL'
  have h2 : σ a = a + 1 := by
    have := hσ (MvPolynomial.X i0)
    simpa [φ, f, i0] using this
  have h3 : σK a = σ a := rfl
  rw [h3, h2] at h1
  exact one_ne_zero (add_eq_left.1 h1)

theorem k0_le {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (hk : Algebra.IsAlgebraic K k)
    (L : IntermediateField K Ω) (hL : IsAlgClosed L) :
    (IsScalarTower.toAlgHom K k Ω).fieldRange ≤ L := by
  rintro x ⟨y, rfl⟩
  apply mem_of_int L hL
  exact ((hk.isAlgebraic y).isIntegral.map (IsScalarTower.toAlgHom K k Ω)).tower_top

theorem k0_cl {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (hk : Algebra.IsAlgebraic K k) (hkc : IsAlgClosed k) :
    IsAlgClosed (IsScalarTower.toAlgHom K k Ω).fieldRange ∧
      Algebra.trdeg K (IsScalarTower.toAlgHom K k Ω).fieldRange = 0 := by
  let f := IsScalarTower.toAlgHom K k Ω
  have e : k ≃ₐ[K] f.fieldRange :=
    (AlgEquiv.ofInjectiveField f).trans (Subalgebra.equivOfEq _ _ (AlgHom.fieldRange_toSubalgebra f).symm)
  refine ⟨IsAlgClosed.of_ringEquiv k _ e.toRingEquiv, ?_⟩
  rw [← e.trdeg_eq]
  exact trdeg_eq_zero_iff.2 hk

end PadicSections.G.BaseAlgebraicClosureImage
