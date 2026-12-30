import Gln.AnabelianGeometry.ReciprocityLaw.FunctionField

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Extension

variable {K : Type} [Field K] (X : Extension K)

theorem isClosed_Δ : IsClosed (X.Δ : Set X.E) := isClosed_singleton.preimage X.continuous

instance compactSpace_Δ : CompactSpace X.Δ := isCompact_iff_compactSpace.1 X.isClosed_Δ.isCompact

def inertiaSets : Set (Set X.Δ) :=
  insert {1} {S | ∃ I ∈ X.cuspGroups, S = {x : X.Δ | (x : X.E) ∈ I}}

def topLevel [NumberField K] : X.Level where
  R := ⊤
  L := K
  τ := .refl
  proj := X.proj.comp (⊤ : OpenSubgroup X.E).toSubgroup.subtype
  surjective σ := let ⟨e, h⟩ := X.surjective σ; ⟨⟨e, trivial⟩, h⟩
  proj_apply _ _ := rfl

namespace Level
variable {X} (Y : X.Level)

def geom : Subgroup X.E := Y.R.toSubgroup ⊓ X.Δ

def restrict : GaloisGroup Y.L →* GaloisGroup K where
  toFun σ := AlgEquiv.autCongr Y.τ (σ.restrictScalars K)
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

theorem restrict_apply (σ : GaloisGroup Y.L) (x) : Y.restrict σ (Y.τ x) = Y.τ (σ x) := by
  simp [restrict]

theorem restrict_proj (r : Y.R) : Y.restrict (Y.proj r) = X.proj r := by
  ext x
  obtain ⟨x, rfl⟩ := Y.τ.surjective x
  rw [restrict_apply, Y.proj_apply]

theorem restrict_injective : Function.Injective Y.restrict := fun σ σ' h => by
  ext x
  exact Y.τ.injective (by rw [← restrict_apply, h, restrict_apply])

theorem mem_ker_proj (r : Y.R) : r ∈ Y.proj.ker ↔ (r : X.E) ∈ X.Δ := by
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← restrict_proj, map_eq_one_iff _ Y.restrict_injective]

theorem continuous_proj : Continuous Y.proj := by
  have : IsTopologicalGroup Y.R := inferInstanceAs (IsTopologicalGroup Y.R.toSubgroup)
  refine continuous_of_continuousAt_one _ fun s hs => ?_
  rw [map_one, krullTopology_mem_nhds_one_iff] at hs
  obtain ⟨F, _, hF⟩ := hs
  obtain ⟨α, hα⟩ := Field.exists_primitive_element Y.L F
  have h : IsOpen {r : Y.R | X.proj r (Y.τ α) = Y.τ α} :=
    (stabilizer_isOpen_of_isIntegral (K := K) (Y.τ α)).preimage
      (X.continuous.comp continuous_subtype_val)
  refine Filter.mem_of_superset (f := nhds (1 : Y.R)) (h.mem_nhds (by simp)) fun r hr => hF fun x => ?_
  have : (Y.proj r).toAlgHom.comp F.val = F.val :=
    AlgHom.ext_of_adjoin_eq_top
      (Algebra.adjoin_eq_top_of_primitive_element (Algebra.IsAlgebraic.isAlgebraic α) hα)
      (by rintro _ rfl; exact Y.τ.injective ((Y.proj_apply _ _).trans hr))
  exact AlgHom.congr_fun this x

def toExtension : Extension Y.L where
  E := Y.R
  isTopologicalGroup := inferInstanceAs (IsTopologicalGroup Y.R.toSubgroup)
  compact := isCompact_iff_compactSpace.1 Y.R.isClosed.isCompact
  proj := Y.proj
  continuous := Y.continuous_proj
  surjective := Y.surjective
  cuspGroups := (fun I : Subgroup X.E => I.subgroupOf Y.R.toSubgroup) '' X.cuspGroups

def inclusion : Y.toExtension.E →* X.E := Y.R.toSubgroup.subtype

open Classical in
variable {Y} in
def Layer.cls {ℓ : ℕ} [Fact ℓ.Prime] (V : Y.Layer ℓ) (x : X.E) : Fin V.N → ℚ_[ℓ] :=
  if h : x ∈ Y.geom then fun i => (V.basis i).1 ⟨⟨x, h.1⟩, (Y.mem_ker_proj _).2 h.2⟩ else 0

end Level
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Extension
