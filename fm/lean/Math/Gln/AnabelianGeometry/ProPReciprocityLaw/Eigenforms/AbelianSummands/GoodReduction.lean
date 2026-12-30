import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Members.Parts
import Gln.AnabelianGeometry.ProPReciprocityLaw.Reduction.Conclusion

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Summands
open Filter Matrix Polynomial Family ProP.Motives ProP.Reduction ProP.Count.Members

theorem hasGoodReduction_of_coinvariants {p : ℕ} [Fact p.Prime] {ι : ℂ ≃+* ℂ_[p]} {S : Set (PadicAlgCl p)}
    {V : Type} [AddCommGroup V] [Module (PadicAlgCl p) V] [Nontrivial V]
    {R : (PadicAlgCl p ≃+* PadicAlgCl p) → Module.End (PadicAlgCl p) V} (odd : p ≠ 2) (A : Part (embedding ι) S R)
    (none : ∀ f : Module.Dual (PadicAlgCl p) V, (∀ᶠ σ in localGalois p, ∀ v, f (R σ v) = f v) → f = 0) :
    HasGoodReduction (ι : ℂ →+* ℂ_[p]) A.Ω := by
  have root := aeval_eigenvalue A
  refine goodReductionCriterion p A.g _ A.Ω A.φ _ (PadicAlgCl p) A.eigenvalue odd A.isPeriodMatrix A.isHom
    A.irreducible (minpoly.aeval _ _) root fun a w hw fixed => ?_
  obtain ⟨T, algebraic, trivial⟩ := Varieties.torsionIsAlgebraic p A.g a A.Ω odd A.isPeriodMatrix
  have le : (T : Set ℂ) ⊆ Set.range (embedding ι) := fun z hz => by
    refine mem_fieldRange_of_isAlgebraic (embedding ι) ?_ (algebraic z hz)
    rintro x (hx | ⟨β, β', rfl⟩) <;>
      refine mem_fieldRange_of_isAlgebraic (embedding ι) (Set.image_subset_range _ S) ?_
    · exact .of_pow (n := 32) (by norm_num) (by rw [Set.mem_ofPred.1 hx]; exact isAlgebraic_one)
    · exact A.isDefinedOver β β'
  have near := eventually_of_fixing le (q := fun σ => ∀ z ∈ T, σ z = z) <|
    T.eventually_all.2 fun z hz => mem_iInf_of_mem z (mem_iInf_of_mem hz (mem_principal_self _))
  have fixes : ∀ᶠ σ in localGalois p, ∀ v, w ⬝ᵥ A.incl (R σ v) = w ⬝ᵥ A.incl v := by
    refine eventually_map.2 <| (eventually_map.1 <|
      (near.and A.equivariant).filter_mono localGalois_le_globalGalois).mono fun σ ⟨hT, hσ⟩ v => ?_
    obtain ⟨σ', isLocal, above⟩ := exists_isLocal ι σ
    obtain ⟨γ, hγ, acts⟩ := hσ σ' above
    rw [acts, dotProduct_mulVec]
    exact congrArg (· ⬝ᵥ _) (fixed γ ⟨trivial σ' γ (hT σ' above) hγ, σ', isLocal, hγ⟩)
  refine eq_zero_of_orthogonal A.irreducible.separable.map
    (aeval_eq_zero_of_root A.irreducible root (algebraMap ℚ (PadicAlgCl p)) root)
    ((eval_map_algebraMap _ _).trans root) hw fun x hx => ?_
  obtain ⟨v, rfl⟩ := (A.mem_range x).2 hx
  exact LinearMap.congr_fun (none (dotProductBilin (PadicAlgCl p) (PadicAlgCl p) w ∘ₗ A.incl) fixes) v

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Summands
