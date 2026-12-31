import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.JetDeterminant.DimensionPart02

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O PadicSections.Z

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem VDetDim_range_le [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime) (hF : IsFunField k F)
    (C : KaehlerDifferential k F →+ KaehlerDifferential k F) (hC : IsCartier p C) (t : F)
    (hS : ∀ ω : KaehlerDifferential k F, ∃ h : F, ω = h • dd (k := k) t)
    (hdt : dd (k := k) t ≠ 0) (E : HDiv k F) [FiniteDimensional k (BoundedPoleForms k F E)]
    [FiniteDimensional k (BoundedPoleForms k F ((p : ℤ) • E))] :
    Module.finrank k (LinearMap.range ((VDetDim_Psi hp C hC t hS hdt).domRestrict
      (BoundedPoleForms k F ((p : ℤ) • E)))) ≤ Module.finrank k (BoundedPoleForms k F E) := by
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  have : Fact p.Prime := ⟨hp⟩
  set b := Module.finBasis k (BoundedPoleForms k F E)
  let φ : KaehlerDifferential k F →+ KaehlerDifferential k F :=
    { toFun := fun η => (VDetDim_Q t hS η) ^ p • (t ^ (p - 1) • dd (k := k) t)
      map_zero' := by simp [VDetDim_Q_zero t hS hdt, zero_pow hp.ne_zero]
      map_add' := fun ω η => by rw [VDetDim_Q_add t hS hdt, add_pow_char, add_smul] }
  have hφs : ∀ (c : k) (η : KaehlerDifferential k F), φ (c • η) = c ^ p • φ η := by
    intro c η
    change (VDetDim_Q t hS (c • η)) ^ p • (t ^ (p - 1) • dd (k := k) t) =
      c ^ p • ((VDetDim_Q t hS η) ^ p • (t ^ (p - 1) • dd (k := k) t))
    rw [← algebraMap_smul F c η, VDetDim_Q_smul t hS hdt, mul_pow, mul_smul, ← map_pow,
      algebraMap_smul]
  have hR : LinearMap.range ((VDetDim_Psi hp C hC t hS hdt).domRestrict (BoundedPoleForms k F ((p : ℤ) • E))) ≤
      Submodule.span k (Set.range (fun i => φ (b i))) := by
    rintro _ ⟨x, rfl⟩
    have hx : C x ∈ BoundedPoleForms k F E := cartierMapsBoundedPoles_univ_zero p k F hp hF C hC E x x.2
    have hsum := b.sum_repr ⟨C x, hx⟩
    have hsum' : C x = ∑ i, (b.repr ⟨C x, hx⟩ i) • ((b i : BoundedPoleForms k F E) : KaehlerDifferential k F) := by
      have h2 : ((⟨C x, hx⟩ : BoundedPoleForms k F E) : KaehlerDifferential k F) =
          ((∑ i, b.repr ⟨C x, hx⟩ i • b i : BoundedPoleForms k F E) : KaehlerDifferential k F) := by rw [hsum]
      rw [Submodule.coe_sum] at h2
      simpa only [Submodule.coe_smul] using h2
    show φ (C x) ∈ _
    rw [hsum', map_sum]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    rw [hφs]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have : FiniteDimensional k (Submodule.span k (Set.range (fun i => φ (b i)))) :=
    FiniteDimensional.span_of_finite k (Set.finite_range _)
  calc _ ≤ Module.finrank k (Submodule.span k (Set.range (fun i => φ (b i)))) :=
        Submodule.finrank_mono hR
    _ ≤ Fintype.card (Fin (Module.finrank k (BoundedPoleForms k F E))) := finrank_range_le_card _
    _ = _ := Fintype.card_fin _

end G
end PadicSections
