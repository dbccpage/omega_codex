import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.OnePlaceStep
import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.DimensionIncrease
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.Dimension
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.RepartitionsMonotone

noncomputable section

namespace PadicSections
namespace G

open B PadicSections.K

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem finrank_riemannRochSpace_add_single_le₂ (D : HDiv k F) (V : HPlace k F) (t : F) (ht : IsUnif V t) (hV : 1 ≤ V.deg)
    (hfd : FiniteDimensional k (LSp D)) :
    FiniteDimensional k (LSp (D + Finsupp.single V 1)) ∧
      Module.finrank k (LSp (D + Finsupp.single V 1)) ≤ Module.finrank k (LSp D) + V.deg ∧
      (Module.finrank k (LSp (D + Finsupp.single V 1)) = Module.finrank k (LSp D) + V.deg →
        WeilDifferentialsOfDivisor (D + Finsupp.single V 1) = WeilDifferentialsOfDivisor D) := by
  obtain ⟨e, -, hA, -⟩ := adeleSpaceAddPlace_holds D V t ht hV
  rw [riemannRochSpace_eq_comap_diagonal] at hfd
  rw [weilDifferentialsOfDivisor_eq_annihilator, weilDifferentialsOfDivisor_eq_annihilator, riemannRochSpace_eq_comap_diagonal, riemannRochSpace_eq_comap_diagonal, hA]
  exact finrank_comap_sup_span_le (RepartitionInclusion k F) (DiagonalRepartitionMap k F) V.deg (RrA D) e hfd

theorem weilDifferentialDimStep_holds : WeilDifferentialDimStep k F := by
  rintro D V ⟨t, ht⟩ hV hfd
  exact finrank_weilDifferential_add_place D V t ht hV (finrank_riemannRochSpace_add_single_le₂ D V t ht hV hfd).1

theorem smul_mem_repartitionSpace_sub {D E : HDiv k F} {f : F} (hE : IsDivOf k F f E)
    {a : HPlace k F → F} (ha : a ∈ RrA D) : f • a ∈ RrA (D - E) := by
  intro V t ht
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, hE V t ht]
  have h := ha V t ht
  have e : V.1.valuation t ^ (-((D - E) V)) =
      V.1.valuation t ^ (E V) * V.1.valuation t ^ (-(D V)) := by
    rw [← zpow_add₀ (Voc_unif_ne_zero V ht)]
    congr 1
    simp only [Finsupp.sub_apply]
    ring
  rw [e]
  gcongr

theorem exists_mem_repartitionSpace (hdiv : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D) :
    ∀ a ∈ RepartitionSpace k F, ∃ D : HDiv k F, a ∈ RrA D := by
  intro a ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD⟩ := Set.mem_iUnion.1 hx
    exact ⟨D, hD⟩
  | zero => exact ⟨0, (RrA 0).zero_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨D, hD⟩ := hx
    obtain ⟨D', hD'⟩ := hy
    exact ⟨D ⊔ D', (RrA (D ⊔ D')).add_mem (repartitions_le_of_le le_sup_left hD)
      (repartitions_le_of_le le_sup_right hD')⟩
  | smul f x _ hx =>
    obtain ⟨D, hD⟩ := hx
    by_cases hf : f = 0
    · subst hf
      exact ⟨0, by rw [zero_smul]; exact (RrA 0).zero_mem⟩
    · obtain ⟨E, hE⟩ := hdiv f hf
      exact ⟨D - E, smul_mem_repartitionSpace_sub hE hD⟩

theorem divisor_deg_add_single_one (D : HDiv k F) (V : HPlace k F) :
    HDiv.deg (D + Finsupp.single V 1) = HDiv.deg D + V.deg := by
  unfold HDiv.deg
  rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_single_index (zero_mul _)]
  simp

end G
end PadicSections
