import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Members.Parts
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.Reduction.LocallyIrreducibleParts

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Summands

open Filter Matrix Polynomial Family ProP.Motives ProP.Count.Members Two Two.Tropical
open ProP.Reduction (mem_fieldRange_of_isAlgebraic eq_zero_of_orthogonal)

theorem goodReduction_of_coinvariants {ι : ℂ ≃+* ℂ_[2]} {S : Set (PadicAlgCl 2)}
    {V : Type} [AddCommGroup V] [Module (PadicAlgCl 2) V] [Nontrivial V]
    {R : (PadicAlgCl 2 ≃+* PadicAlgCl 2) → Module.End (PadicAlgCl 2) V} (A : Part (embedding ι) S R)
    (none : ∀ f : Module.Dual (PadicAlgCl 2) V, (∀ᶠ σ in localGalois 2, ∀ v, f (R σ v) = f v) → f = 0) :
    GoodReduction (ι : ℂ →+* ℂ_[2]) A.Ω := by
  have root := aeval_eigenvalue A
  have hΩ := A.isPeriodMatrix
  have h₃ := norm_three_eq_one
  suffices distSq ι.toRingHom A.Ω = 0 from (goodReduction_iff_distSq _ h₃ hΩ).2 (congrFun this)
  by_contra bad
  obtain ⟨a, w, ne, hw, fixed⟩ := exists_fixed_eigenvector (isFlat_distSq _ h₃ hΩ) bad
    (isDivisible_distSq _ h₃ hΩ 2 two_ne_zero) (isLipschitz_distSq _ h₃ hΩ hΩ A.isHom) A.irreducible
    (minpoly.aeval _ _) (θ := A.eigenvalue) root
  obtain ⟨T, algebraic, trivial⟩ := exists_finset_tate_two hΩ a
  have le : (T : Set ℂ) ⊆ Set.range (embedding ι) := fun z hz => by
    refine mem_fieldRange_of_isAlgebraic (embedding ι) ?_ (algebraic z hz)
    rintro x (hx | ⟨β, β', rfl⟩) <;>
      refine mem_fieldRange_of_isAlgebraic (embedding ι) (Set.image_subset_range _ S) ?_
    · exact .of_pow (n := 32) (by norm_num) (by rw [Set.mem_ofPred.1 hx]; exact isAlgebraic_one)
    · exact A.isDefinedOver β β'
  have near := eventually_of_fixing le (q := fun σ => ∀ z ∈ T, σ z = z) <|
    T.eventually_all.2 fun z hz => mem_iInf_of_mem z (mem_iInf_of_mem hz (mem_principal_self _))
  have fixes : ∀ᶠ σ in localGalois 2, ∀ v, w ⬝ᵥ A.incl (R σ v) = w ⬝ᵥ A.incl v := by
    refine eventually_map.2 <| (eventually_map.1 <|
      (near.and A.equivariant).filter_mono localGalois_le_globalGalois).mono fun σ ⟨hT, hσ⟩ v => ?_
    obtain ⟨σ', isLocal, above⟩ := exists_isLocal ι σ
    obtain ⟨γ, hγ, acts⟩ := hσ σ' above
    rw [acts, dotProduct_mulVec]
    obtain ⟨conjugate, one⟩ := trivial σ' (hT σ' above)
    exact congrArg (· ⬝ᵥ _) (fixed γ (isIsometry_of_isTateMatrix _ hΩ isLocal conjugate hγ) (one γ hγ))
  refine ne <| eq_zero_of_orthogonal A.irreducible.separable.map
    (aeval_eq_zero_of_root A.irreducible root (algebraMap ℚ (PadicAlgCl 2)) root)
    ((eval_map_algebraMap _ _).trans root) hw fun x hx => ?_
  obtain ⟨v, rfl⟩ := (A.mem_range x).2 hx
  exact LinearMap.congr_fun (none (dotProductBilin (PadicAlgCl 2) (PadicAlgCl 2) w ∘ₗ A.incl) fixes) v

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Summands
