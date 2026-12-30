import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.CompactInduction.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChainsExact
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.DimensionShifting.ShapiroMap
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits
namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch

open Topology

variable {p N : ℕ} {K R : Type} [Field K] [NumberField K] [CommRing R] {S : Set (Pl K)} {J J' : Subgroup (GA K N)}

section Cut
variable (W : Rep.{0} R J) [Fintype (J ⧸ J'.subgroupOf J)]

def truncateToKernel (φ : J ⧸ J'.subgroupOf J → W) : LinearMap.ker (sig (J'.subgroupOf J) W) :=
  if h : sig (J'.subgroupOf J) W φ = 0 then ⟨φ, h⟩ else 0

theorem truncateToKernel_zero : truncateToKernel (J' := J') W 0 = 0 := by
  rw [truncateToKernel, dif_pos (map_zero _)]; rfl

theorem truncateToKernel_mem_typed : ∀ g ∈ typedJ S J (inducedModule₃ (J'.subgroupOf J) W),
    (fun a => truncateToKernel W (g a)) ∈ typedJ S J (inducedKernelModule (J'.subgroupOf J) W) := by
  rintro g ⟨hg, C, hC, z⟩
  refine ⟨fun a j => ?_, C, hC, fun a h => by show truncateToKernel W (g a) = 0; rw [z a h]; exact truncateToKernel_zero W⟩
  show truncateToKernel W (g (a * j)) = kerRho (J'.subgroupOf J) W j⁻¹ (truncateToKernel W (g a))
  rw [hg a j]
  change truncateToKernel W (indRho (J'.subgroupOf J) W j⁻¹ (g a)) = _
  by_cases h : sig (J'.subgroupOf J) W (g a) = 0
  · have h' : sig (J'.subgroupOf J) W (indRho (J'.subgroupOf J) W j⁻¹ (g a)) = 0 := by rw [sig_eqv, h, map_zero]
    rw [truncateToKernel, truncateToKernel, dif_pos h, dif_pos h']
    rfl
  · have h' : sig (J'.subgroupOf J) W (indRho (J'.subgroupOf J) W j⁻¹ (g a)) ≠ 0 := by
      rw [sig_eqv]; intro e; apply h; rw [← rho_rho_inv W j (sig _ W (g a)), e, map_zero]
    rw [truncateToKernel, truncateToKernel, dif_neg h, dif_neg h', map_zero]

theorem split_sig (X : Side p K) {A : Set (Pos K)} (s : List (SubspaceFlagVertex K N)) {f : GA K N → J ⧸ J'.subgroupOf J → W}
    (m : f ∈ coef S (cong p K N) (typedJ S J (inducedModule₃ (J'.subgroupOf J) W)))
    (n : (fun a => sig (J'.subgroupOf J) W (f a)) ∈ vanish R W (X.alive A s)) :
    ∃ g ∈ coef S (cong p K N) (typedJ S J (inducedKernelModule (J'.subgroupOf J) W)),
      (fun a => f a - (LinearMap.ker (sig (J'.subgroupOf J) W)).subtype (g a)) ∈ vanish R (J ⧸ J'.subgroupOf J → W) (X.alive A s) := by
  refine ⟨fun a => truncateToKernel W (f a), Lc.coef_pointwise m (fun _ => truncateToKernel W) (fun _ => truncateToKernel_zero W) (fun _ _ _ => rfl)
    (.of_forall fun _ _ => rfl) fun _ g hg => truncateToKernel_mem_typed W g hg, fun a ha => ?_⟩
  have h : sig (J'.subgroupOf J) W (f a) = 0 := n a ha
  show f a - ((truncateToKernel W (f a) : LinearMap.ker _) : J ⧸ J'.subgroupOf J → W) = 0
  rw [truncateToKernel, dif_pos h, sub_self]

end Cut

end ArtinAllFieldsProofs.NeatLevelResolution
