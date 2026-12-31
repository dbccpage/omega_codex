import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.EquivariantQuotient.Basic

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [T2Space F]
  {F' : Type} [Group F'] [TopologicalSpace F'] [CompactSpace F']

theorem wt_quo_conj {U : Subgroup F} {ψ : U → ℂ_[p]} (hψ : isContinuousHomToCp p U ψ) (a b : U) :
    ψ (a⁻¹ * b * a) = ψ b := by
  have h1 := hψ.2 (a⁻¹ * b) a
  have h2 := hψ.2 a⁻¹ b
  have h3 := hψ.2 a⁻¹ a
  have h4 := hψ.2 1 1
  rw [inv_mul_cancel] at h3
  rw [mul_one] at h4
  linear_combination h1 + h2 - h3 - h4

theorem wt_quo_desc (q : F' →* F) (hq : Continuous q) (U : Subgroup F) (hr : q.range = U)
    (ψ : (⊤ : Subgroup F') → ℂ_[p]) (hψ : isContinuousHomToCp p ⊤ ψ)
    (h0 : ∀ u : (⊤ : Subgroup F'), q u = 1 → ψ u = 0) :
    ∃ ψ' : U → ℂ_[p], isContinuousHomToCp p U ψ' ∧
      ∀ (y : F') (h : q y ∈ U), ψ' ⟨q y, h⟩ = ψ ⟨y, Subgroup.mem_top y⟩ := by
  classical
  have hm : ∀ y : F', q y ∈ U := fun y => hr ▸ MonoidHom.mem_range.2 ⟨y, rfl⟩
  have hsec : ∀ u : U, ∃ y : F', q y = u := by
    intro u
    have : (u : F) ∈ q.range := hr ▸ u.2
    exact this
  choose s hs using hsec
  have exists_place_above₆ : ∀ a b : F', q a = q b → ψ ⟨a, Subgroup.mem_top a⟩ = ψ ⟨b, Subgroup.mem_top b⟩ := by
    intro a b hab
    have h1 : ψ ⟨a * b⁻¹, Subgroup.mem_top _⟩ = 0 :=
      h0 _ (by show q (a * b⁻¹) = 1; rw [map_mul, map_inv, hab, mul_inv_cancel])
    have h2 := hψ.2 ⟨a * b⁻¹, Subgroup.mem_top _⟩ ⟨b, Subgroup.mem_top b⟩
    have e : (⟨a * b⁻¹, Subgroup.mem_top _⟩ : (⊤ : Subgroup F')) * ⟨b, Subgroup.mem_top b⟩ =
        ⟨a, Subgroup.mem_top a⟩ := Subtype.ext (inv_mul_cancel_right a b)
    rw [e, h1, zero_add] at h2
    exact h2
  let Q : (⊤ : Subgroup F') → U := fun y => ⟨q y, hm y⟩
  have hQc : Continuous Q := (hq.comp continuous_subtype_val).subtype_mk _
  have hQs : Function.Surjective Q := fun u => ⟨⟨s u, Subgroup.mem_top _⟩, Subtype.ext (hs u)⟩
  have : CompactSpace (⊤ : Subgroup F') := isCompact_iff_compactSpace.1 (by simpa using isCompact_univ)
  have hQ : Topology.IsQuotientMap Q := hQc.isClosedMap.isQuotientMap hQc hQs
  have hval : ∀ y : (⊤ : Subgroup F'), ψ ⟨s (Q y), Subgroup.mem_top _⟩ = ψ y := fun y => exists_place_above₆ _ _ (hs _)
  refine ⟨fun u => ψ ⟨s u, Subgroup.mem_top _⟩, ⟨?_, ?_⟩, fun y h => exists_place_above₆ _ _ (hs _)⟩
  · rw [hQ.continuous_iff]
    have : (fun u : U => ψ ⟨s u, Subgroup.mem_top _⟩) ∘ Q = ψ := funext hval
    rw [this]
    exact hψ.1
  · intro a b
    have e : (⟨s a, Subgroup.mem_top _⟩ * ⟨s b, Subgroup.mem_top _⟩ : (⊤ : Subgroup F')) =
      ⟨s a * s b, Subgroup.mem_top _⟩ := rfl
    rw [← hψ.2, e]
    apply exists_place_above₆
    rw [hs, map_mul, hs, hs]
    rfl

end

end
end AbsoluteGrothendieck.CurveSurfaceGroup
