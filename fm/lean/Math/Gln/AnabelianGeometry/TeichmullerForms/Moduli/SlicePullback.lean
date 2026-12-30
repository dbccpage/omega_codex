import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Generic
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Slices.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Series Slices

namespace Slice
variable {k : Type} [Field k] {g : ℕ} {G : Type} [Group G] [Fintype G] (S : Slice k g G)

variable [CharZero k] {R : Type} [CommRing R] [Algebra k R] (φ : S.A →ₐ[k] R) (hφ : φ.toRingHom.Etale) (t : R →ₐ[k] k)

theorem span_range_map_frame :
    .span R (Set.range fun i => Series.map (φ : S.A →+* R) (S.frame i)) = (S.fibre φ).quadratic := by
  let := ratAlgebra k S.A
  refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 (S.map_frame_mem_quadratic φ))) fun _ =>
    Covers.apply_mem ((S.chart.isStable_fibre_map S.restrict).quadratic_map _).2.2 .id _ fun q hq => ?_
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (S.span_frame.ge hq)
  exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => φ (c i), by simp⟩

include hφ in
theorem exists_isDomain_away : ∃ r : R, t r ≠ 0 ∧ IsDomain (Localization.Away r) :=
  ((S.isCoordinates_coordinate.comp hφ).exists_isDomain_away t (a := 1) (by simp)).imp fun _ h => ⟨h.1, h.2.2⟩

@[reducible] def pullback [IsDomain R] (ht : t.comp φ = S.centre) : Slice k g G where
  n := S.n
  chart := S.chart
  A := R
  smooth := (S.isCoordinates_coordinate.comp hφ).smooth
  centre := t
  restrict := φ.comp S.restrict
  centre_restrict := by rw [← AlgHom.comp_assoc, ht, S.centre_restrict]
  coordinate i := φ (S.coordinate i)
  etale := S.isCoordinates_coordinate.comp hφ
  node := S.node
  coordinate_node e := congrArg φ (S.coordinate_node e)
  frame i := Series.map (φ : S.A →+* R) (S.frame i)
  span_frame := by rw [span_range_map_frame, fibre_eq_chart_fibre]
  kodairaSpencer := fun i => by
    obtain ⟨D, hD⟩ := Hurwitz.exists_derivation_lift hφ (S.flow i)
    rw [← fibre_eq_chart_fibre]
    refine ⟨D, _, (S.isFlow i).map (φ : S.A →+* R) hD, fun j => ⟨?_, ?_⟩⟩
    · simp only [hD, flow_coordinate, logFactor, apply_ite φ, map_one, map_zero]
    · simp [← pairing_apply, pairing_frame, apply_ite φ]

variable [IsDomain R] (ht : t.comp φ = S.centre)

theorem fibre_pullback {K : Type} [CommRing K] [Algebra k K] (η : R →ₐ[k] K) :
    (S.pullback φ hφ t ht).fibre η = S.fibre (η.comp φ) :=
  (Cover.map_map ..).trans (S.fibre_eq_chart_fibre (η.comp φ)).symm

theorem boundary_pullback : (S.pullback φ hφ t ht).boundary = φ S.boundary := (map_prod φ _ _).symm

end Slice

@[reducible] def GenericCurve.LocalModel.pullback {g : ℕ} {P : ProfiniteGrp.{0}} {𝒳 : GenericCurve g P}
    {N : OpenNormalSubgroup P} (M : 𝒳.LocalModel N) {R : Type} [CommRing R] [IsDomain R] [Algebra Qbar R]
    (φ : M.A →ₐ[Qbar] R) (hφ : φ.toRingHom.Etale) (t : R →ₐ[Qbar] Qbar) (ht : t.comp φ = M.centre)
    (η : R →ₐ[Qbar] 𝒳.K) (hη : η.comp φ = M.embed) : 𝒳.LocalModel N where
  toSlice := M.toSlice.pullback φ hφ t ht
  embed := η
  injective := (M.isCoordinates_coordinate.comp hφ).injective_iff.2
    ((M.isCoordinates_coordinate.injective_iff (η := η.comp φ)).1 (hη ▸ M.injective))
  presentation := ⟨M.presentation.expand, M.presentation.expand_smul, by
    rw [Slice.fibre_pullback, hη]; exact M.presentation.range_eq⟩

end MainClauses.AnabelianReciprocity.Forms.Moduli
