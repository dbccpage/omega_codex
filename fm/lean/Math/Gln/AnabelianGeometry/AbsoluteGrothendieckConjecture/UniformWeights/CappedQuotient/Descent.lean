import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.CappingStatements

namespace AbsoluteGrothendieck.UniformWeights.CapQ
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  {H0 : Subgroup (padicInertiaSubgroup p)}

theorem exists_eigenHom_cappedGroup {n : ℕ} (ρ : H0 →* MulAut F) (ρ' : H0 →* MulAut E) (π : F →* E)
    (hπ : Continuous π) (hs : Function.Surjective π) (he : ∀ σ z, π (ρ σ z) = ρ' σ (π z))
    (x : Fin n → F)
    (hker : ∀ z : F, π z = 1 ↔ z ∈ (Subgroup.normalClosure (Set.range x)).topologicalClosure)
    (H : Subgroup (padicInertiaSubgroup p)) (k : ℤ) (φ : (⊤ : Subgroup F) → ℂ_[p])
    (hφ : isCyclotomicEigenHom p ρ ⊤ H k φ) (hcusp : ∀ c (t : F), φ ⟨t * x c * t⁻¹, Subgroup.mem_top _⟩ = 0)
    (hφ0 : φ ≠ 0) : ∃ ψ : (⊤ : Subgroup E) → ℂ_[p], ψ ≠ 0 ∧ isCyclotomicEigenHom p ρ' ⊤ H k ψ := by
  let φF : F → ℂ_[p] := fun z => φ ⟨z, Subgroup.mem_top _⟩
  have hφc : Continuous φF := hφ.1.1.comp (continuous_id.subtype_mk _)
  have hφm : ∀ a b, φF (a * b) = φF a + φF b := fun a b =>
    hφ.1.2 ⟨a, Subgroup.mem_top _⟩ ⟨b, Subgroup.mem_top _⟩
  have hφ1 : φF 1 = 0 := by
    have h := hφm 1 1
    rw [mul_one] at h
    simpa using h
  have hφi : ∀ a, φF a⁻¹ = -φF a := fun a => by
    have h := hφm a⁻¹ a
    rw [inv_mul_cancel, hφ1] at h
    linear_combination -h
  let Z : Subgroup F :=
    { carrier := {z | φF z = 0}
      mul_mem' := fun {a b} ha hb => by
        show φF (a * b) = 0
        rw [hφm, show φF a = 0 from ha, show φF b = 0 from hb, add_zero]
      one_mem' := hφ1
      inv_mem' := fun {a} ha => by
        show φF a⁻¹ = 0
        rw [hφi, show φF a = 0 from ha, neg_zero] }
  have hZc : IsClosed (Z : Set F) := isClosed_eq hφc continuous_const
  have hNZ : Subgroup.normalClosure (Set.range x) ≤ Z := by
    rw [Subgroup.normalClosure, Subgroup.closure_le]
    intro w hw
    obtain ⟨b, ⟨c, rfl⟩, hb⟩ := Group.mem_conjugatesOfSet_iff.1 hw
    obtain ⟨t, rfl⟩ := isConj_iff.1 hb
    exact hcusp c t
  have hKZ := Subgroup.topologicalClosure_minimal _ hNZ hZc
  have hsame : ∀ a b, π a = π b → φF a = φF b := by
    intro a b hab
    have h1 : π (a⁻¹ * b) = 1 := by rw [map_mul, map_inv, hab, inv_mul_cancel]
    have h2 : φF (a⁻¹ * b) = 0 := hKZ ((hker _).1 h1)
    rw [hφm, hφi] at h2
    linear_combination -h2
  let ψE : E → ℂ_[p] := fun e => φF (Function.surjInv hs e)
  have hψπ : ∀ z, ψE (π z) = φF z := fun z =>
    hsame _ _ (Function.surjInv_eq hs (π z))
  have hq : Topology.IsQuotientMap π := hπ.isClosedMap.isQuotientMap hπ hs
  have hψc : Continuous ψE := by
    rw [hq.continuous_iff]
    have : ψE ∘ π = φF := funext hψπ
    rw [this]
    exact hφc
  refine ⟨fun y => ψE y.1, ?_, ⟨hψc.comp continuous_subtype_val, fun u v => ?_⟩, ?_⟩
  · intro h0
    apply hφ0
    funext v
    have h := congrFun h0 ⟨π v.1, Subgroup.mem_top _⟩
    simp only [Pi.zero_apply] at h ⊢
    rw [hψπ] at h
    exact h
  · obtain ⟨a, ha⟩ := hs u.1
    obtain ⟨b, hb⟩ := hs v.1
    show ψE (u.1 * v.1) = ψE u.1 + ψE v.1
    rw [← ha, ← hb, ← map_mul, hψπ, hψπ, hψπ, hφm]
  · intro σ hσ u h
    obtain ⟨a, ha⟩ := hs u.1
    show ψE (ρ' σ u.1) = _ * ((σ : padicInertiaSubgroup p) • ψE u.1)
    rw [← ha, ← he, hψπ, hψπ]
    exact hφ.2 σ hσ ⟨a, Subgroup.mem_top _⟩ (Subgroup.mem_top _)

end
end
end AbsoluteGrothendieck.UniformWeights.CapQ
