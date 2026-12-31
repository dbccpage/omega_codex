import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Statement
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Admissible
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Stability
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Section
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Curves
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Ihara
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Belyi

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
open Function SurfaceGroup

variable {g n : ℕ}

theorem groupTheory (hyp : 2 < 2 * g + n) : GroupTheory g n where
  profinite := ⟨inferInstance, inferInstance, inferInstance⟩
  faithful _ h := ⟨fibre_injective hyp h, centralizer_fibre hyp h⟩
  fibration _ := exists_fibration hyp
  injective _ h β hβ := exists_conj_fibre <| mem_braids_of_normalises hyp h hβ.keepsCusps
    ((extension_iff hyp h β).1 hβ.extension) 1 (by simpa using hβ.fill_apply)
  stable _ _ := IsLift.mem_admissible hyp
  tripodMap := by
    obtain ⟨T, hT⟩ := exists_tripodMap hyp
    obtain ⟨S, hS⟩ := exists_section hyp
    exact ⟨_, _, T, ⟨S.1.codRestrict _ fun t => (hS t).1, (map_continuous S).subtype_mk _⟩, rfl, rfl,
      fun t => Subtype.ext ((hT _ _).1 (hS t).2), hT⟩
  isClosed := Admissible.isClosed hyp
  birman := Admissible.birman hyp
  mappingClasses_subset := Admissible.closure_mappingClasses_subset hyp
  genusZero := by rintro rfl; exact Admissible.genusZero hyp

variable [Markings.RiemannLine]

theorem galoisTheory {K : Type} [Field K] [CharZero K] (θ : algebraicClosure ℚ ℂ →+* AlgebraicClosure K)
    (hyp : 2 < 2 * g + n) : GaloisTheory g n θ := by
  obtain ⟨ι, hι⟩ := exists_ihara θ
  obtain ⟨S, hS⟩ := exists_section hyp
  have value (σ) : ι σ ∈ grothendieckTeichmullerGroup := by
    obtain ⟨s, α, φ, hs, h, hφ⟩ := exists_iharaValue θ σ
    exact (hι _ _).1 hφ ▸ Admissible.value_mem (by omega) h
  have mem (p) : p ∈ lGroup g n θ ↔ (p.1, ι p.2) ∈ Admissible.graph hyp :=
    and_congr_right' (by simp [hι])
  refine {
    ihara := ⟨ι, fun σ => ⟨value σ, hι σ⟩⟩
    belyi := iharaValue_one_iff θ
    subgroup := ⟨⟨(Admissible.graph hyp).toSubgroup.comap (.prodMap (.id _) ι.1),
      (Admissible.graph hyp).isClosed'.preimage (continuous_id.prodMap (map_continuous ι))⟩,
      Set.ext fun p => (mem p).symm⟩
    kernel := fun s => by rw [mem, map_one]; rfl
    split := ⟨S.comp ⟨ι.1.codRestrict _ value, (map_continuous ι).subtype_mk _⟩,
      fun σ => (mem _).2 (hS ⟨_, value σ⟩)⟩
    parameter := fun X curve type rational => ?_ }
  obtain ⟨ρ, hρ, h⟩ := exists_outerAction θ hyp X curve type rational
  refine ⟨ρ, hρ, fun σ => (mem _).2 ?_⟩
  obtain ⟨α, φ, e, hc, h, hφ⟩ := h σ
  rw [← e, (hι _ _).1 hφ]
  exact (admissible_tripodValue_iff hyp α φ).2 ⟨hc, h⟩

theorem lGroupTheorem_of_riemannLine : LGroupTheorem where
  drinfeld _ _ _ _ _ _ := IsDrinfeldPair.unique
  tripod := ⟨Admissible.tripod_eq, Admissible.tripodValue_self⟩
  group _ _ := groupTheory
  galois K _ _ := ⟨nonempty_orientation K, fun _ _ => galoisTheory⟩

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
