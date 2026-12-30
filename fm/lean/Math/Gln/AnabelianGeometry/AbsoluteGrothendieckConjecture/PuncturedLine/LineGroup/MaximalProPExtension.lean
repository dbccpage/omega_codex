import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.LineGroup.GaloisClosureAutomorphisms

namespace AbsoluteGrothendieck.PuncturedLineInertia.LineGaloisGroup
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def maxProPUnramifiedOutsideFixingSubgroup (D : Set (Option (Qb p))) : Subgroup (RatFuncAbsGaloisGroup p) where
  carrier := {γ | FixesMaxProPUnramifiedOutside₂ p D γ}
  one_mem' := fun N _ _ _ _ => N.one_mem
  mul_mem' := fun ha hb N a b c d => N.mul_mem (ha N a b c d) (hb N a b c d)
  inv_mem' := fun ha N a b c d => N.inv_mem (ha N a b c d)

theorem isClosed_maxProPUnramifiedOutsideFixingSubgroup (D : Set (Option (Qb p))) : IsClosed (maxProPUnramifiedOutsideFixingSubgroup D : Set (RatFuncAbsGaloisGroup p)) := by
  have : (maxProPUnramifiedOutsideFixingSubgroup D : Set (RatFuncAbsGaloisGroup p)) = ⋂ N : {N : Subgroup (RatFuncAbsGaloisGroup p) // N.Normal ∧ IsOpen (N : Set (RatFuncAbsGaloisGroup p)) ∧
      (∃ k, N.index = p ^ k) ∧ ∀ d ∉ D, ∀ O, IsPlaceOverPoint₃ p O d → ∀ δ, Ine p O δ → δ ∈ N}, (N.1 : Set (RatFuncAbsGaloisGroup p)) := by
    ext γ
    rw [Set.mem_iInter]
    exact ⟨fun h N => h N.1 N.2.1 N.2.2.1 N.2.2.2.1 N.2.2.2.2, fun h N a b c d => h ⟨N, a, b, c, d⟩⟩
  rw [this]
  exact isClosed_iInter fun N => Subgroup.isClosed_of_isOpen _ N.2.2.1

theorem inM_of_subset {D D' : Set (Option (Qb p))} (h : D ⊆ D') {γ : RatFuncAbsGaloisGroup p} (hγ : FixesMaxProPUnramifiedOutside₂ p D' γ) : FixesMaxProPUnramifiedOutside₂ p D γ :=
  fun N a b c d => hγ N a b c fun e he => d e fun h1 => he (h h1)

theorem lift_apply_un {T : RatFuncAlgClosure p ≃+* RatFuncAlgClosure p} {σ : padicAbsGaloisGroup p} (h : isConstantsLift T σ) (d : Option (Qb p)) :
    T (un p d) = un p (d.map σ) := by
  cases d with
  | none => change T (tt p)⁻¹ = (tt p)⁻¹; rw [map_inv₀, h.1]
  | some a => change T (tt p - cst p a) = tt p - cst p (σ a); rw [map_sub, h.1, h.2]

theorem ov_comap_of_lift {T : RatFuncAlgClosure p ≃+* RatFuncAlgClosure p} {σ : padicAbsGaloisGroup p} (h : isConstantsLift T σ) {O : ValuationSubring (RatFuncAlgClosure p)}
    {d : Option (Qb p)} (hO : IsPlaceOverPoint₃ p O d) : IsPlaceOverPoint₃ p (O.comap T.symm.toRingHom) (d.map σ) := by
  refine ⟨fun c => ?_, ?_⟩
  · change T.symm (cst p c) ∈ O
    rw [(isConstantsLift_symm h).2]
    exact hO.1 _
  · have h1 := hO.2
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at h1 ⊢
    rw [← lift_apply_un h]
    rcases h1 with h1 | h1
    · left; rw [h1, map_zero]
    · right
      change T.symm (T (un p d))⁻¹ ∉ O
      rwa [map_inv₀, T.symm_apply_apply]

theorem InM_conj {T : RatFuncAlgClosure p ≃+* RatFuncAlgClosure p} {σ : padicAbsGaloisGroup p} (h : isConstantsLift T σ) {D : Set (Option (Qb p))}
    (hD : ∀ a : Qb p, some a ∈ D → σ a = a) {γ : RatFuncAbsGaloisGroup p} (hγ : FixesMaxProPUnramifiedOutside₂ p D γ) : FixesMaxProPUnramifiedOutside₂ p D (constantsLiftConj h γ) := by
  intro N a b c d
  refine hγ (N.comap (constantsLiftConj h)) (a.comap _) (b.preimage (continuous_constantsLiftConj h)) ?_ fun e he O hO δ hδ => ?_
  · rwa [Subgroup.index_comap_of_surjective _ (conj_surj h)]
  · refine d (e.map σ) (fun h1 => he ?_) _ (ov_comap_of_lift h hO) _ fun z => ?_
    · cases e with
      | none => exact h1
      | some x =>
        have h2 : σ x = x := σ.injective (hD _ h1)
        rwa [Option.map_some, h2] at h1
    · change T.symm z ∈ O ↔ T.symm (T (δ (T.symm z))) ∈ O
      rw [T.symm_apply_apply]
      exact hδ _

end
end AbsoluteGrothendieck.PuncturedLineInertia.LineGaloisGroup
