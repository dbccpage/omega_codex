import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.Kummer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FixedRootCount.OpenSubgroupFiniteIndex

noncomputable section

namespace PadicSections
namespace G
namespace KummerCharacterAtLevel

variable {F A : Type} [Field F] [Field A] [Algebra F A] [IsAlgClosed A] [Algebra.IsAlgebraic F A]

theorem open_fin (U : Subgroup (A ≃ₐ[F] A)) (hU : IsOpen (U : Set (A ≃ₐ[F] A))) :
    ∃ s : Finset A, ∀ σ : A ≃ₐ[F] A, (∀ a ∈ s, σ a = a) → σ ∈ U := by
  classical
  obtain ⟨E, hEf, -, hEU⟩ := exists_normal_fixingSubgroup_le U hU
  let bs := Module.finBasis F E
  refine ⟨Finset.univ.image (fun i => (bs i : A)), fun σ hσ => hEU ?_⟩
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have hb : ∀ i, σ (bs i : A) = bs i := fun i => hσ _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
  have hrep := congrArg E.val (bs.sum_repr ⟨x, hx⟩)
  simp only [map_sum, map_smul] at hrep
  change _ = x at hrep
  rw [← hrep, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  congr 1
  exact hb i

theorem kummerAt (L : IntermediateField F A) (r : ℕ) (hr : 1 ≤ r) (ζ : A) (hζL : ζ ∈ L)
    (hζ : IsPrimitiveRoot ζ r) (χ : (A ≃ₐ[F] A) → ZMod r)
    (hχ : ∀ x ∈ L.fixingSubgroup, ∀ y ∈ L.fixingSubgroup, χ (x * y) = χ x + χ y)
    (U : Subgroup (A ≃ₐ[F] A)) (hUo : IsOpen (U : Set (A ≃ₐ[F] A)))
    (hU : ∀ x ∈ U, x ∈ L.fixingSubgroup → χ x = 0) :
    ∃ w : A, w ≠ 0 ∧ w ^ r ∈ L ∧ ∀ σ ∈ L.fixingSubgroup, σ w = ζ ^ (χ σ).val * w := by
  haveI : Algebra.IsAlgebraic L A := Algebra.IsAlgebraic.tower_top (K := F) L
  haveI : IsAlgClosure L A := ⟨inferInstance, inferInstance⟩
  let e := IntermediateField.fixingSubgroupEquiv L
  have h1 : χ 1 = 0 := by
    have := hχ 1 (one_mem _) 1 (one_mem _)
    rw [one_mul] at this
    have h2 : χ 1 + χ 1 - χ 1 = χ 1 - χ 1 := by rw [← this]
    simpa using h2
  let χ' : (A ≃ₐ[L] A) →* Multiplicative (ZMod r) :=
    { toFun := fun τ => Multiplicative.ofAdd (χ (e.symm τ))
      map_one' := by
        show Multiplicative.ofAdd (χ ((e.symm 1 : L.fixingSubgroup) : A ≃ₐ[F] A)) = 1
        rw [map_one]; show Multiplicative.ofAdd (χ 1) = 1; rw [h1]; rfl
      map_mul' := fun a b => by
        show Multiplicative.ofAdd (χ ((e.symm (a * b) : L.fixingSubgroup) : A ≃ₐ[F] A)) = _
        rw [map_mul, Subgroup.coe_mul, hχ _ (e.symm a).2 _ (e.symm b).2]
        rfl }
  obtain ⟨s, hs⟩ := open_fin U hUo
  have hζ' : IsPrimitiveRoot (⟨ζ, hζL⟩ : L) r :=
    IsPrimitiveRoot.of_map_of_injective (f := L.val) hζ L.val.injective
  obtain ⟨w, hw0, ⟨c, hc⟩, hσ⟩ := kummerTheoryOrderDividing_holds L A inferInstance r hr ⟨ζ, hζL⟩ hζ' χ' ⟨s, fun τ hτ => by
    have hmem : ((e.symm τ : L.fixingSubgroup) : A ≃ₐ[F] A) ∈ U := hs _ (fun a ha => hτ a ha)
    show Multiplicative.ofAdd (χ (e.symm τ)) = 1
    rw [hU _ hmem (e.symm τ).2]; rfl⟩
  refine ⟨w, hw0, ?_, fun σ hσL => ?_⟩
  · rw [← hc]; exact c.2
  · have := hσ (e ⟨σ, hσL⟩)
    have hχ' : χ' (e ⟨σ, hσL⟩) = Multiplicative.ofAdd (χ σ) := by
      show Multiplicative.ofAdd (χ ((e.symm (e ⟨σ, hσL⟩) : L.fixingSubgroup) : A ≃ₐ[F] A)) = _
      rw [MulEquiv.symm_apply_apply]
    rw [hχ'] at this
    exact this

end KummerCharacterAtLevel
end G
end PadicSections

end
