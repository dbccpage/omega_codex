import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.IntermediateStatements

namespace AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
noncomputable section

theorem monoidHom_ext_of_isOpen_ker_of_eqOn {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (S : Set F)
    (hT : (Subgroup.closure S).topologicalClosure = ⊤) {Q : Type} [Group Q] (ψ₁ ψ₂ : F →* Q)
    (h₁ : IsOpen (ψ₁.ker : Set F)) (h₂ : IsOpen (ψ₂.ker : Set F)) (h : ∀ t ∈ S, ψ₁ t = ψ₂ t) :
    ψ₁ = ψ₂ := by
  have hE : IsOpen ((ψ₁.eqLocus ψ₂ : Subgroup F) : Set F) := by
    refine Subgroup.isOpen_mono (H₁ := ψ₁.ker ⊓ ψ₂.ker) ?_
      (by rw [Subgroup.coe_inf]; exact h₁.inter h₂)
    intro a ha
    rw [Subgroup.mem_inf, MonoidHom.mem_ker, MonoidHom.mem_ker] at ha
    show ψ₁ a = ψ₂ a
    rw [ha.1, ha.2]
  have hc : IsClosed ((ψ₁.eqLocus ψ₂ : Subgroup F) : Set F) := Subgroup.isClosed_of_isOpen _ hE
  have hle : Subgroup.closure S ≤ ψ₁.eqLocus ψ₂ := (Subgroup.closure_le _).2 h
  have htop : (Subgroup.closure S).topologicalClosure ≤ ψ₁.eqLocus ψ₂ :=
    Subgroup.topologicalClosure_minimal _ hle hc
  refine MonoidHom.ext fun a => ?_
  have ha : a ∈ (Subgroup.closure S).topologicalClosure := by rw [hT]; trivial
  exact htop ha

theorem characteristicSubgroupsCofinal_holds : CharacteristicSubgroupsCofinal := by
  intro G _ _ _ _ hT U hU
  obtain ⟨S, hS, hT⟩ := hT
  have hfin : Finite (G ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  have hfi : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hSf : Finite S := hS
  let Ψ : Type := {ψ : G →* Equiv.Perm (G ⧸ U) // IsOpen (ψ.ker : Set G)}
  have hΨ : Finite Ψ := by
    refine Finite.of_injective (fun ψ : Ψ => fun t : S => ψ.1 t) ?_
    intro ψ₁ ψ₂ h
    exact Subtype.ext (monoidHom_ext_of_isOpen_ker_of_eqOn S hT _ _ ψ₁.2 ψ₂.2 fun t ht => congrFun h ⟨t, ht⟩)
  refine ⟨⨅ ψ : Ψ, ψ.1.ker, ?_, ?_, ?_, ?_⟩
  · rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun ψ => ψ.2
  · exact Subgroup.normal_iInf_normal fun ψ => MonoidHom.normal_ker _
  · have ho : IsOpen (((MulAction.toPermHom G (G ⧸ U)).ker : Subgroup G) : Set G) := by
      rw [← Subgroup.normalCore_eq_ker]
      exact Subgroup.isOpen_of_isClosed_of_finiteIndex _
        (U.normalCore_isClosed (Subgroup.isClosed_of_isOpen _ hU))
    refine (iInf_le _ (⟨_, ho⟩ : Ψ)).trans ?_
    show (MulAction.toPermHom G (G ⧸ U)).ker ≤ U
    rw [← Subgroup.normalCore_eq_ker]
    exact U.normalCore_le
  · intro φ hφ x hx
    rw [Subgroup.mem_iInf] at hx ⊢
    intro ψ
    exact hx ⟨ψ.1.comp φ, ψ.2.preimage hφ⟩

end
end AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
