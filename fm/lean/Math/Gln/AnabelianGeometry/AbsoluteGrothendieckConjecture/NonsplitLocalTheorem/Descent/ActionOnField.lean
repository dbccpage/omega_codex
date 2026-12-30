import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Descent.ConjugationOnKernel

namespace AbsoluteGrothendieck.CrossedProductExtension.KernelDescent₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProPCurveIsomorphisms
open AbsoluteGrothendieck.ClassGroupPTorsion (GaM)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {π : E →* Γ}
  {M : Type} [Field M] [Algebra (Qb p) M] {π0 : GaM M →* π.ker} {ac : E →* RingAut (KernelFixedField₃ π0)}

theorem kernel_action_eq_galois_action (h2 : ∀ (e : E) (ψ : M ≃+* M) (Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M),
      Semi p ((π e : Γ) : padicAbsGaloisGroup p) ψ → Ind π0 π0 ψ Ψ (dsK π e) →
        ∀ z : KernelFixedField₃ π0, ((ac e z : KernelFixedField₃ π0) : AlgebraicClosure M) = Ψ z)
    (γ : GaM M) (z : KernelFixedField₃ π0) : ((ac (π0 γ : E) z : KernelFixedField₃ π0) : AlgebraicClosure M) = γ z := by
  refine h2 _ (RingEquiv.refl M) γ.toRingEquiv (fun s => ?_) ⟨fun z => γ.commutes z, fun γ1 γ' h => ?_⟩ z
  · have : ((π (π0 γ : E) : Γ) : padicAbsGaloisGroup p) = 1 := by rw [MonoidHom.mem_ker.1 (π0 γ).2]; rfl
    rw [this]
    rfl
  · have e : γ' = γ * γ1 * γ⁻¹ := AlgEquiv.ext fun w => by
      have k := h (γ.symm w)
      simp only [AlgEquiv.coe_ringEquiv, AlgEquiv.apply_symm_apply] at k
      rw [k, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
      rfl
    apply Subtype.ext
    rw [coe_kernelConj, e]
    simp

theorem exists_induced_action_on_base_field (h1 : ∀ e : E, ∃ (ψ : M ≃+* M) (Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M),
      Semi p ((π e : Γ) : padicAbsGaloisGroup p) ψ ∧ Ind π0 π0 ψ Ψ (dsK π e))
    (h2 : ∀ (e : E) (ψ : M ≃+* M) (Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M),
      Semi p ((π e : Γ) : padicAbsGaloisGroup p) ψ → Ind π0 π0 ψ Ψ (dsK π e) →
        ∀ z : KernelFixedField₃ π0, ((ac e z : KernelFixedField₃ π0) : AlgebraicClosure M) = Ψ z) :
    ∃ a' : E →* RingAut M, ∀ e : E, Semi p ((π e : Γ) : padicAbsGaloisGroup p) (a' e) ∧
      (∃ Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M, Ind π0 π0 (a' e) Ψ (dsK π e)) ∧
      ∀ m : M, ac e (algebraMap M (KernelFixedField₃ π0) m) = algebraMap M (KernelFixedField₃ π0) (a' e m) := by
  choose ψ Ψ k1 k2 using h1
  have key : ∀ e m, ac e (algebraMap M (KernelFixedField₃ π0) m) = algebraMap M (KernelFixedField₃ π0) (ψ e m) := fun e m =>
    Subtype.ext ((h2 e (ψ e) (Ψ e) (k1 e) (k2 e) _).trans ((k2 e).1 m))
  refine ⟨MonoidHom.mk' ψ fun e f => RingEquiv.ext fun m => (algebraMap M (KernelFixedField₃ π0)).injective ?_,
    fun e => ⟨k1 e, ⟨Ψ e, k2 e⟩, key e⟩⟩
  show algebraMap M (KernelFixedField₃ π0) (ψ (e * f) m) = algebraMap M (KernelFixedField₃ π0) (ψ e (ψ f m))
  rw [← key, ← key, ← key, map_mul]
  rfl

theorem induced_action_ker_eq_one (hsu0 : Function.Surjective π0)
    (h2 : ∀ (e : E) (ψ : M ≃+* M) (Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M),
      Semi p ((π e : Γ) : padicAbsGaloisGroup p) ψ → Ind π0 π0 ψ Ψ (dsK π e) →
        ∀ z : KernelFixedField₃ π0, ((ac e z : KernelFixedField₃ π0) : AlgebraicClosure M) = Ψ z)
    (a' : E →* RingAut M) (ha : ∀ (e : E) (m : M), ac e (algebraMap M (KernelFixedField₃ π0) m) = algebraMap M (KernelFixedField₃ π0) (a' e m))
    (f : π.ker) : a' f = 1 := by
  obtain ⟨γ, rfl⟩ := hsu0 f
  refine RingEquiv.ext fun m => (algebraMap M (AlgebraicClosure M)).injective ?_
  have k := kernel_action_eq_galois_action h2 γ (algebraMap M (KernelFixedField₃ π0) m)
  rw [ha] at k
  exact k.trans (γ.commutes m)

theorem exists_ringAut_factor_of_ker_trivial (hsu : Function.Surjective π) (a' : E →* RingAut M) (hk : ∀ f : π.ker, a' f = 1) :
    ∃ a : Γ →* RingAut M, ∀ e : E, a (π e) = a' e :=
  ⟨π.liftOfRightInverse (Function.surjInv hsu) (Function.rightInverse_surjInv hsu)
    ⟨a', fun f hf => MonoidHom.mem_ker.2 (hk ⟨f, hf⟩)⟩,
    fun e => π.liftOfRightInverse_comp_apply _ _ _ e⟩

end

end
end AbsoluteGrothendieck.CrossedProductExtension.KernelDescent₂
