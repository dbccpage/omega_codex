import Gln.ArtinConjecture.AllFieldsProofs.Statements.LocalEulerCharacteristic.LimitAndRestriction
set_option autoImplicit false

open ArtinSoluble.P PadicHodge ArtinGalois.TateEulerLimit

namespace ArtinGaloisProofs.CohomologyRestrictScalars₂
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section Gen
variable {F : Type} [Field F] [TopologicalSpace F] {V : Type} [AddCommGroup V] [Module F V]

omit [TopologicalSpace F] in
theorem mem_galoisInvariantsSpan (H : Subgroup (Γ p)) (ρ : Γ p → Module.End F V) (u : V) :
    u ∈ galoisInvariantsSpan H ρ ↔ ∀ g ∈ H, ρ g u = u := by
  constructor
  · intro hu
    let S : Submodule F V :=
      { carrier := {u | ∀ g ∈ H, ρ g u = u}
        zero_mem' := fun g _ => map_zero _
        add_mem' := fun {a b} ha hb g hg => by rw [map_add, ha g hg, hb g hg]
        smul_mem' := fun c a ha g hg => by rw [map_smul, ha g hg] }
    have h : galoisInvariantsSpan H ρ ≤ S := Submodule.span_le.2 fun x hx => hx
    exact h hu
  · intro hu
    exact Submodule.subset_span hu
end Gen

section Tr
variable {E : IntermediateField ℚ_[p] (Qp p)} [FiniteDimensional ℚ_[p] E]

theorem finrank_padic_eq_mul_finrank (X : Type) [AddCommGroup X] [Module E X] [Module ℚ_[p] X] [IsScalarTower ℚ_[p] E X] :
    Module.finrank ℚ_[p] X = Module.finrank ℚ_[p] E * Module.finrank E X :=
  (Module.finrank_mul_finrank ℚ_[p] E X).symm

variable {X : Type} [AddCommGroup X] [Module E X] [Module ℚ_[p] X] [IsScalarTower ℚ_[p] E X]

theorem cont_iff [FiniteDimensional E X] (H : Set (Γ p)) (c : Γ p → X) :
    (∀ φ : Module.Dual E X, ContinuousOn (fun g => φ (c g)) H) ↔
      ∀ φ : Module.Dual ℚ_[p] X, ContinuousOn (fun g => φ (c g)) H := by
  classical
  constructor
  · intro h φ
    let b := Module.finBasis E X
    have key : ∀ g, φ (c g) = ∑ k, (φ.comp ((LinearMap.toSpanSingleton E X (b k)).restrictScalars ℚ_[p]))
        (b.coord k (c g)) := by
      intro g
      conv_lhs => rw [← b.sum_repr (c g)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [LinearMap.toSpanSingleton_apply, Module.Basis.coord_apply]
    refine (continuousOn_finsetSum _ fun k _ => ?_).congr fun g _ => key g
    exact (LinearMap.continuous_of_finiteDimensional _).comp_continuousOn (h (b.coord k))
  · intro h φ
    let bE := Module.finBasis ℚ_[p] E
    have key : ∀ g, φ (c g) = ∑ l, ((bE.coord l).comp (φ.restrictScalars ℚ_[p])) (c g) • bE l := by
      intro g
      conv_lhs => rw [← bE.sum_repr (φ (c g))]
      rfl
    refine (continuousOn_finsetSum _ fun l _ => ?_).congr fun g _ => key g
    exact (h _).smul continuousOn_const

variable {Y : Type} [AddCommGroup Y] [Module ℚ_[p] Y]

theorem h0_tr (H : Subgroup (Γ p)) (σ : Γ p → Module.End E X) (τ : Γ p → Module.End ℚ_[p] Y)
    (f : X ≃ₗ[ℚ_[p]] Y) (hf : ∀ g ∈ H, ∀ x, f (σ g x) = τ g (f x)) :
    Module.finrank ℚ_[p] (galoisInvariantsSpan H τ) = Module.finrank ℚ_[p] E * Module.finrank E (galoisInvariantsSpan H σ) := by
  rw [← finrank_padic_eq_mul_finrank]
  refine (LinearEquiv.finrank_eq ?_).symm
  exact
    { toFun := fun x => ⟨f x, (mem_galoisInvariantsSpan H τ _).2 fun g hg => by rw [← hf g hg, (mem_galoisInvariantsSpan H σ _).1 x.2 g hg]⟩
      invFun := fun y => ⟨f.symm y, (mem_galoisInvariantsSpan H σ _).2 fun g hg => f.injective (by
        rw [hf g hg, f.apply_symm_apply, (mem_galoisInvariantsSpan H τ _).1 y.2 g hg])⟩
      map_add' := fun x y => Subtype.ext (map_add f _ _)
      map_smul' := fun c x => Subtype.ext (map_smul f c _)
      left_inv := fun x => Subtype.ext (f.symm_apply_apply _)
      right_inv := fun y => Subtype.ext (f.apply_symm_apply _) }

theorem h1_tr [FiniteDimensional E X] (H : Subgroup (Γ p)) (σ : Γ p → Module.End E X) (τ : Γ p → Module.End ℚ_[p] Y)
    (f : X ≃ₗ[ℚ_[p]] Y) (hf : ∀ g ∈ H, ∀ x, f (σ g x) = τ g (f x)) (hfin : FiniteDimensional ℚ_[p] (H1F H τ)) :
    FiniteDimensional E (H1F H σ) ∧
      Module.finrank ℚ_[p] (H1F H τ) = Module.finrank ℚ_[p] E * Module.finrank E (H1F H σ) := by
  have hf' : ∀ g ∈ H, ∀ y, f.symm (τ g y) = σ g (f.symm y) := fun g hg y =>
    f.injective (by rw [hf g hg, f.apply_symm_apply, f.apply_symm_apply])
  have memS : ∀ c : Z1F H τ, (fun g => f.symm ((c : Γ p → Y) g)) ∈ Z1F H σ := by
    intro c
    refine ⟨fun a ha b hb => ?_, fun φ => ?_⟩
    · show f.symm ((c : Γ p → Y) (a * b)) = f.symm ((c : Γ p → Y) a) + σ a (f.symm ((c : Γ p → Y) b))
      rw [c.2.1 a ha b hb, map_add, hf' a ha]
    · exact (cont_iff (H : Set (Γ p)) (fun g => f.symm ((c : Γ p → Y) g))).2
        (fun ψ => c.2.2 (ψ.comp f.symm.toLinearMap)) φ
  have memT : ∀ c : Z1F H σ, (fun g => f ((c : Γ p → X) g)) ∈ Z1F H τ := by
    intro c
    refine ⟨fun a ha b hb => ?_, fun φ => ?_⟩
    · show f ((c : Γ p → X) (a * b)) = f ((c : Γ p → X) a) + τ a (f ((c : Γ p → X) b))
      rw [c.2.1 a ha b hb, map_add, hf a ha]
    · exact (cont_iff (H : Set (Γ p)) (c : Γ p → X)).1 c.2.2 (φ.comp f.toLinearMap)
  let Zm : Z1F H τ →ₗ[ℚ_[p]] Z1F H σ :=
    { toFun := fun c => ⟨fun g => f.symm ((c : Γ p → Y) g), memS c⟩
      map_add' := fun c d => Subtype.ext (funext fun g => map_add f.symm _ _)
      map_smul' := fun r c => Subtype.ext (funext fun g => map_smul f.symm r _) }
  have hZm : ∀ c g, ((Zm c : Z1F H σ) : Γ p → X) g = f.symm ((c : Γ p → Y) g) := fun _ _ => rfl
  let Λ : H1F H τ →ₗ[ℚ_[p]] H1F H σ :=
    Submodule.liftQ _ ((((B1F H σ).comap (Z1F H σ).subtype).mkQ.restrictScalars ℚ_[p]).comp Zm) (by
      intro c hc
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.restrictScalars_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      obtain ⟨u, hu⟩ := hc
      refine ⟨f.symm u, fun g hg => ?_⟩
      have hu' : (c : Γ p → Y) g = τ g u - u := hu g hg
      show ((Zm c : Z1F H σ) : Γ p → X) g = _
      rw [hZm, hu', map_sub, hf' g hg])
  have hΛ : ∀ c, Λ (Submodule.Quotient.mk c) = Submodule.Quotient.mk (Zm c) := fun _ => rfl
  have hbij : Function.Bijective Λ := by
    refine ⟨?_, fun x => ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [hΛ, Submodule.Quotient.mk_eq_zero] at hx
      rw [Submodule.Quotient.mk_eq_zero]
      obtain ⟨v, hv⟩ := hx
      refine ⟨f v, fun g hg => ?_⟩
      have hv' : ((Zm c : Z1F H σ) : Γ p → X) g = σ g v - v := hv g hg
      rw [hZm] at hv'
      show (c : Γ p → Y) g = _
      rw [← f.apply_symm_apply ((c : Γ p → Y) g), hv', map_sub, hf g hg]
    · obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      refine ⟨Submodule.Quotient.mk ⟨_, memT c⟩, ?_⟩
      rw [hΛ]
      congr 1
      exact Subtype.ext (funext fun g => by rw [hZm]; exact f.symm_apply_apply _)
  let e := LinearEquiv.ofBijective Λ hbij
  have : FiniteDimensional ℚ_[p] (H1F H σ) := LinearEquiv.finiteDimensional e
  exact ⟨Module.Finite.of_restrictScalars_finite ℚ_[p] E (H1F H σ), e.finrank_eq.trans (finrank_padic_eq_mul_finrank _)⟩

end Tr
end
end ArtinGaloisProofs.CohomologyRestrictScalars₂
