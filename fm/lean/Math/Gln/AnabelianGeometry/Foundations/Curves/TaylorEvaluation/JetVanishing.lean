import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TaylorEvaluation.Preliminaries

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B

variable {k F K₁ : Type} [Field k] [Field F] [Field K₁] [Algebra k F] [Algebra k K₁]

theorem vEvA2_T {x f : F} {L : ℕ} (ℓ : VEvLift (k := k) x f L) (V : HPlace k F) (hx : x ∈ V.1)
    (hf : f ∈ V.1) (hu : V.1.valuation (vEvTayL_E (algebraMap k F) x f (derivative ℓ.M)) = 1)
    (i : ℕ) : ((ℓ.a.coeff i : ℓ.R) : F) ∈ V.1 :=
  lift_subalgebra_map_mem_valuationSubring ℓ (AlgHom.id k F) V.1 V.2.1 hx hf (inv_mem_of_valuation_eq_one₂ _ _ hu) _ (ℓ.a.coeff i).2

theorem jet_eq_zero_of_good_places (hunifF : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
    (hunif : ∀ P : HPlace k K₁, ∃ t : K₁, IsUnif P t)
    (hdiv : ∀ f : K₁, f ≠ 0 → ∃ D : HDiv k K₁, IsDivOf k K₁ f D) [Infinite (HPlace k K₁)]
    (hresF : ∀ V : HPlace k F, VEvValEx V) (hresK : ∀ P : HPlace k K₁, VEvValEx P)
    {x : F} {m L : ℕ} (ph : Fin m → F) (ℓ : ∀ r, VEvLift (k := k) x (ph r) L)
    (c : Fin m → K₁) (bad : Finset (HPlace k K₁)) (S₀ : Set (HPlace k F)) (hS₀ : S₀.Finite)
    (hreg : ∀ V : HPlace k F, V ∉ S₀ → x ∈ V.1 ∧ (∀ r, ph r ∈ V.1) ∧
      (∀ r, V.1.valuation (vEvTayL_E (algebraMap k F) x (ph r) (derivative (ℓ r).M)) = 1) ∧
      ∃ c0 : k, IsUnif V (x - algebraMap k F c0))
    (ζz : F →ₐ[k] K₁) (e0 : ℕ) (he0 : e0 ≤ L) (htop : ∀ P : HPlace k K₁, P ∉ bad → VBs ζz P ≠ ⊤)
    (hval : ∀ P : HPlace k K₁, P ∉ bad → ∃ a : Fin m → k, ∀ r, VValAt P (c r) (a r))
    (hord : ∀ P : HPlace k K₁, ∀ hP : P ∉ bad, placeBelowAlong ζz P (htop P hP) ∉ S₀ →
      ∀ a : Fin m → k, (∀ r, VValAt P (c r) (a r)) → ∀ c0 : k,
        IsUnif (placeBelowAlong ζz P (htop P hP)) (x - algebraMap k F c0) →
        (placeBelowAlong ζz P (htop P hP)).1.valuation (∑ r, algebraMap k F (a r) * ph r) =
          (placeBelowAlong ζz P (htop P hP)).1.valuation (x - algebraMap k F c0) ^ e0) :
    ∀ i < e0, ∑ r, c r * ζz (((ℓ r).a.coeff i : (ℓ r).R) : F) = 0 := by
  intro i hi
  have hE : ((↑bad : Set (HPlace k K₁)) ∪ ⋃ V ∈ S₀, {P : HPlace k K₁ | VBs ζz P = V.1}).Finite :=
    bad.finite_toSet.union (hS₀.biUnion fun V _ => finite_places_over_along_embedding hunifF hunif hdiv ζz V)
  refine eq_zero_of_valuation_lt_one_off_finite₂ hunif hdiv _ _ hE fun P hP => ?_
  simp only [Set.mem_union, Finset.mem_coe, Set.mem_iUnion, Set.mem_ofPred_eq, not_or,
    not_exists] at hP
  obtain ⟨hPb, hPf⟩ := hP
  set w := placeBelowAlong ζz P (htop P hPb) with hwd
  have hwS : w ∉ S₀ := fun h => hPf w h rfl
  obtain ⟨hx, hph, hu, c0, hs⟩ := hreg w hwS
  obtain ⟨a, ha⟩ := hval P hPb
  have hT : ∀ r i, (((ℓ r).a.coeff i : (ℓ r).R) : F) ∈ w.1 :=
    fun r i => vEvA2_T (ℓ r) w hx (hph r) (hu r) i
  exact (jets_valuation_at_good_place ph ℓ ζz P w rfl (hresF w) (hresK P) hx hph hu hT c0 hs c a ha e0 he0
    (hord P hPb hwS a ha c0 hs)).1 i hi

end G
end PadicSections

end
