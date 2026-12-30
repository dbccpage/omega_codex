import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.ResidueMapStatement
import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.ResidueMap
import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.Basis
import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.Nakayama
import Gln.AnabelianGeometry.Foundations.LocalFields.Teichmuller.Lift

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open KummerReductionSourceData

theorem residueMapTeichmullerCompat_holds : ResidueMapTeichmullerCompat := fun _ _ k _ _ _ om hadd => exists_residueMap_teichmuller_eq k om hadd

theorem R1_holds : R1 := by
  intro p _ k _ _ _ om
  obtain ⟨θ, hθ⟩ := exists_isPrimitiveRoot_card_sub_one k
  have hq := two_le_natCard_finiteField k
  have hN : 0 < Nat.card k - 1 := by omega
  have hR : ∀ x : ℤ_[p], ((x : ℚ_[p]) : PadicAlgCl p) ∈ TeichmullerWittSubring k om (Nat.card k) := fun x =>
    Subring.subset_closure (Or.inl ⟨x, Set.mem_univ _, rfl⟩)
  obtain ⟨-, hnp, hloc⟩ := wittRing_norm_le_one_and_isUnit_or_dvd k om
  refine ⟨⟨hnp, hloc⟩, exists_padicInt_basis_of_pow_eq_one _ _ hN (isPrimitiveRoot_teichmullerMap om hθ).pow_eq_one _ hR
    (le_of_eq (wittRing_eq_closure_teichmuller_primitiveRoot k om hθ)), ?_⟩
  obtain ⟨om', hadd'⟩ := PadicSections.G.teichmuller_lift_exists_holds p k
  obtain ⟨φ, hs, hk, -⟩ := exists_residueMap_teichmuller_eq k om' hadd'
  have gen : ∀ Wt Wt' : Subring (PadicAlgCl p), Wt = Wt' → Wt' = PadicIntAdjoin (om'.om θ) →
      ∀ φ : Wt' →+* k, Function.Surjective φ → RingHom.ker φ = Ideal.span {(p : Wt')} →
      ∃ φ : Wt →+* k, Function.Surjective φ ∧ RingHom.ker φ = Ideal.span {(p : Wt)} ∧
        ∀ ρ : Wt, Subring.closure {φ ρ} = ⊤ →
        Subring.closure ((fun x : ℤ_[p] => ((x : ℚ_[p]) : PadicAlgCl p)) '' Set.univ ∪
          {(ρ : PadicAlgCl p)}) = Wt := by
    rintro Wt Wt' rfl rfl φ hs hk
    exact ⟨φ, hs, hk, fun ρ hρ =>
      padicIntAdjoin_eq_of_generates_residue_nakayama _ _ hN (isPrimitiveRoot_teichmullerMap om' hθ).pow_eq_one φ hk ρ hρ⟩
  exact gen _ _ (wittRing_eq_of_teichmullerMapData k om om') (wittRing_eq_closure_teichmuller_primitiveRoot k om' hθ) φ hs hk

end Hzk
end G
end PadicSections
