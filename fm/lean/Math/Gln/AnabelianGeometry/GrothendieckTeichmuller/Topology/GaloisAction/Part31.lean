import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Topology
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part05

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open PadicSections.GrothendieckTeichmullerTheory

theorem profinitePow_properties (H L : Type) [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H] [Group L]
  [TopologicalSpace L] [IsTopologicalGroup L] [CompactSpace L] [TotallyDisconnectedSpace L]
  (φ : H →ₜ* L) (g c : H) (m : ProfiniteInt₃) : φ (zp g m) = zp (φ g) m ∧ zp (c * g * c⁻¹) m = c * zp g m * c⁻¹ ∧
    lp g m = zp g (lp one m) ∧ zp g one = g ∧
    Set.range (zp g) = closure (Set.range fun k : ℕ => g ^ k) := by
  have h1 : one = K.o := rfl
  have hg1 : zp g one = g := by rw [h1]; exact K.zp_o_eq_self g
  refine ⟨K.map_profinitePow φ g m, K.zp_conj_eq_conj_zp c g m, ?_, hg1, ?_⟩
  · simp only [lp, K.profinitePow_mul]
    rw [← K.zp_zp_assoc, hg1]
  · have : T2Space H := inferInstance
    apply le_antisymm
    · rw [← closure_range_zpow_eq_pow]
      rintro _ ⟨w, rfl⟩
      have hc : IsClosed (closure (Set.range fun k : ℤ => g ^ k)) := isClosed_closure
      refine K.hat_ind (S := zp g ⁻¹' closure (Set.range fun k : ℤ => g ^ k))
        (hc.preimage (K.continuous_profinitePow g)) (fun k => ?_) w
      show zp g (Hat.of k) ∈ closure (Set.range fun k : ℤ => g ^ k)
      rw [K.profinitePow_of]
      exact subset_closure ⟨k.toAdd, rfl⟩
    · refine closure_minimal ?_ ((isCompact_range (K.continuous_profinitePow g)).isClosed)
      rintro _ ⟨k, rfl⟩
      refine ⟨Hat.of (Multiplicative.ofAdd (k : ℤ)), ?_⟩
      rw [K.profinitePow_of]
      simp

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
