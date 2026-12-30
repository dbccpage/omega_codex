import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ClosedDeRhamCriterion
variable {p : ℕ} [Fact p.Prime]

theorem pull_alg {X Y : Type} (π : Y → X) (hπ : Function.Surjective π) (𝒜 : Subalgebra (PadicHodge.Qp p) (X → ℂ_[p]))
    (hD : IsDomain 𝒜) (hC : ∀ f : X → ℂ_[p], (∀ ε > 0, ∃ a ∈ 𝒜, ∀ x, ‖f x - a x‖ ≤ ε) → f ∈ 𝒜) :
    ∃ 𝒜' : Subalgebra (AutomorphyLiftingStatement.Ql p) (Y → ℂ_[p]), IsDomain 𝒜' ∧ LocalLiftingRing.Closed 𝒜' ∧
      ∀ b ∈ 𝒜, (fun y => b (π y)) ∈ 𝒜' := by
  let φ : (X → ℂ_[p]) →ₐ[PadicHodge.Qp p] (Y → ℂ_[p]) :=
    { toFun := fun f y => f (π y), map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  have hφ : ∀ f : X → ℂ_[p], φ f = fun y => f (π y) := fun _ => rfl
  have hinj : Function.Injective φ := fun f g h => funext fun x => by
    obtain ⟨y, rfl⟩ := hπ x
    exact congrFun h y
  refine ⟨𝒜.map φ, ?_, ?_, fun b hb => Subalgebra.mem_map.2 ⟨b, hb, rfl⟩⟩
  · have := hD
    exact Function.Injective.isDomain (Subalgebra.equivMapOfInjective 𝒜 φ hinj).symm.toRingHom
      (Subalgebra.equivMapOfInjective 𝒜 φ hinj).symm.injective
  · intro F hF
    let sec : X → Y := Function.surjInv hπ
    have hsec : ∀ x, π (sec x) = x := Function.surjInv_eq hπ
    have hf : (fun x => F (sec x)) ∈ 𝒜 := hC _ fun ε hε => by
      obtain ⟨a, ha, hFa⟩ := hF ε hε
      obtain ⟨b, hb, rfl⟩ := Subalgebra.mem_map.1 ha
      refine ⟨b, hb, fun x => ?_⟩
      have := hFa (sec x)
      rw [hφ] at this
      simp only at this
      rw [hsec] at this
      exact this
    refine Subalgebra.mem_map.2 ⟨_, hf, funext fun y => ?_⟩
    rw [hφ]
    show F (sec (π y)) = F y
    have h0 : ‖F (sec (π y)) - F y‖ ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨a, ha, hFa⟩ := hF (ε / 2) (by positivity)
      obtain ⟨b, hb, rfl⟩ := Subalgebra.mem_map.1 ha
      have h1 := hFa (sec (π y))
      have h2 := hFa y
      rw [hφ] at h1 h2
      simp only at h1 h2
      rw [hsec] at h1
      have e : F (sec (π y)) - F y = (F (sec (π y)) - b (π y)) - (F y - b (π y)) := by ring
      rw [e]
      calc ‖(F (sec (π y)) - b (π y)) - (F y - b (π y))‖ ≤ ‖F (sec (π y)) - b (π y)‖ + ‖F y - b (π y)‖ :=
            norm_sub_le _ _
        _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
        _ = 0 + ε := by ring
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

end ArtinAllFieldsProofs.ClosedDeRhamCriterion
