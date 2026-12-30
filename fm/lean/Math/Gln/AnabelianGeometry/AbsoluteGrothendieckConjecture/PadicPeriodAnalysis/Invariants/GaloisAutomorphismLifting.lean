import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.BaseData
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.AxStep

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

noncomputable def fixingAlgEquiv (S : W4Base p Cp G) (σ : G) (hσ : σ ∈ S.De) : Cp ≃ₐ[S.F'] Cp :=
  AlgEquiv.ofRingEquiv (f := MulSemiringAction.toRingEquiv G Cp σ) (fun r => hσ r r.2)

noncomputable def fixingAlgEquivHom (S : W4Base p Cp G) (H : Subgroup G) :
    (H ⊓ S.De : Subgroup G) →* (Cp ≃ₐ[S.F'] Cp) where
  toFun σ := fixingAlgEquiv S σ (Subgroup.mem_inf.mp σ.2).2
  map_one' := by ext x; simp [fixingAlgEquiv]
  map_mul' σ τ := by
    ext x
    show ((σ : G) * τ) • x = (σ : G) • ((τ : G) • x)
    exact mul_smul _ _ _

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem galois_exists_smul_eq_algHom_of_fix (S : W4Base p Cp G) (H : Subgroup G) (L : IntermediateField S.F' Cp)
    [FiniteDimensional S.F' L] [IsGalois S.F' L] (e : L →ₐ[S.F'] L)
    (he : ∀ l : L, (l : Cp) ∈ S.fix H → e l = l) :
    ∃ σ ∈ H ⊓ S.De, ∀ l : L, σ • (l : Cp) = (e l : Cp) := by
  let ρ : (H ⊓ S.De : Subgroup G) →* (L ≃ₐ[S.F'] L) :=
    (AlgEquiv.restrictNormalHom L).comp (fixingAlgEquivHom S H)
  have hρ : ∀ (σ : (H ⊓ S.De : Subgroup G)) (l : L), ((ρ σ l : L) : Cp) = (σ : G) • (l : Cp) := by
    intro σ l
    have := AlgEquiv.restrictNormal_commutes (fixingAlgEquivHom S H σ) L l
    exact this
  let e' : L ≃ₐ[S.F'] L := AlgEquiv.ofBijective e (Algebra.IsAlgebraic.algHom_bijective e)
  have hmem : e' ∈ IntermediateField.fixingSubgroup (IntermediateField.fixedField ρ.range) := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    rw [IntermediateField.mem_fixedField_iff] at hx
    apply he
    intro σ hσ
    have h1 := hx (ρ ⟨σ, hσ⟩) ⟨⟨σ, hσ⟩, rfl⟩
    rw [← hρ ⟨σ, hσ⟩ x, h1]
  rw [IntermediateField.fixingSubgroup_fixedField] at hmem
  obtain ⟨σ, hσ⟩ := hmem
  refine ⟨σ, σ.2, fun l => ?_⟩
  rw [← hρ σ l, hσ]
  rfl

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.AxStep
