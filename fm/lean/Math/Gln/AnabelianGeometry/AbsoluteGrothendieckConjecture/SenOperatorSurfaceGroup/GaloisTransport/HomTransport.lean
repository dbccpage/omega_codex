import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.GaloisTransport.Integrality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.GaloisTransport.SemilinearTrace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.TransportInvariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.RankThreeLemmas

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.GaloisMomentTransport
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP Polynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
  (ρ : H0 →* MulAut F) (τ : H0) (N : Subgroup F)

def preimageSubgroup : Subgroup F := N.comap (ρ τ).toMonoidHom

theorem mem_preimageSubgroup_iff₃ (x : F) : x ∈ preimageSubgroup ρ τ N ↔ ρ τ x ∈ N := Iff.rfl

theorem inv_apply_mem_preimageSubgroup₂ (y : N) : ρ τ⁻¹ (y : F) ∈ preimageSubgroup ρ τ N := by
  show ρ τ (ρ τ⁻¹ (y : F)) ∈ N
  rw [action_apply_inv_apply (ρ := ρ) τ]
  exact y.2

variable {ρ N}
variable (hc : ∀ σ : H0, Continuous (ρ σ))

def transportHom (φ : ContinuousPadicComplexHoms p N) : ContinuousPadicComplexHoms p (preimageSubgroup ρ τ N) :=
  ⟨fun x => ((τ : padicInertiaSubgroup p)⁻¹ : padicInertiaSubgroup p) • (φ : N → ℂ_[p]) ⟨ρ τ x, x.2⟩, by
    refine ⟨(continuous_const_smul (((τ : padicInertiaSubgroup p)⁻¹ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)).comp
      (φ.2.1.comp (((hc τ).comp continuous_subtype_val).subtype_mk _)), fun x y => ?_⟩
    have hm : (⟨ρ τ ((x * y : preimageSubgroup ρ τ N) : F), (x * y).2⟩ : N) =
        ⟨ρ τ x, x.2⟩ * ⟨ρ τ y, y.2⟩ := Subtype.ext (by simp [map_mul])
    simp only [hm, φ.2.2, inertia_smul_add]⟩

def transportHomInv (φ : ContinuousPadicComplexHoms p (preimageSubgroup ρ τ N)) : ContinuousPadicComplexHoms p N :=
  ⟨fun y => (τ : padicInertiaSubgroup p) • (φ : preimageSubgroup ρ τ N → ℂ_[p]) ⟨ρ τ⁻¹ y, inv_apply_mem_preimageSubgroup₂ ρ τ N y⟩, by
    refine ⟨(continuous_const_smul ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)).comp
      (φ.2.1.comp (((hc τ⁻¹).comp continuous_subtype_val).subtype_mk _)), fun x y => ?_⟩
    have hm : (⟨ρ τ⁻¹ ((x * y : N) : F), inv_apply_mem_preimageSubgroup₂ ρ τ N (x * y)⟩ : preimageSubgroup ρ τ N) =
        ⟨ρ τ⁻¹ x, inv_apply_mem_preimageSubgroup₂ ρ τ N x⟩ * ⟨ρ τ⁻¹ y, inv_apply_mem_preimageSubgroup₂ ρ τ N y⟩ :=
      Subtype.ext (by simp [map_mul])
    simp only [hm, φ.2.2, inertia_smul_add]⟩

theorem transportHom_transportHomInv₂ (w : ContinuousPadicComplexHoms p (preimageSubgroup ρ τ N)) : transportHom τ hc (transportHomInv τ hc w) = w := by
  apply Subtype.ext
  funext x
  show ((τ : padicInertiaSubgroup p)⁻¹ : padicInertiaSubgroup p) • ((τ : padicInertiaSubgroup p) •
    (w : preimageSubgroup ρ τ N → ℂ_[p]) ⟨ρ τ⁻¹ (ρ τ x), _⟩) = (w : preimageSubgroup ρ τ N → ℂ_[p]) x
  rw [inertia_inv_smul_smul]
  exact congrArg _ (Subtype.ext (action_inv_apply_apply (ρ := ρ) τ x))

theorem lkS'_S (φ : ContinuousPadicComplexHoms p N) : transportHomInv τ hc (transportHom τ hc φ) = φ := by
  apply Subtype.ext
  funext y
  show (τ : padicInertiaSubgroup p) • (((τ : padicInertiaSubgroup p)⁻¹ : padicInertiaSubgroup p) •
    (φ : N → ℂ_[p]) ⟨ρ τ (ρ τ⁻¹ y), _⟩) = (φ : N → ℂ_[p]) y
  rw [padicInertia_smul_inv_smul]
  exact congrArg _ (Subtype.ext (action_apply_inv_apply (ρ := ρ) τ y))

theorem transportHom_add₂ (φ ψ : ContinuousPadicComplexHoms p N) : transportHom τ hc (φ + ψ) = transportHom τ hc φ + transportHom τ hc ψ := by
  apply Subtype.ext
  funext x
  show ((τ : padicInertiaSubgroup p)⁻¹ : padicInertiaSubgroup p) • ((φ : N → ℂ_[p]) _ + (ψ : N → ℂ_[p]) _) = _
  rw [inertia_smul_add]
  rfl

theorem lkS'_add (φ ψ : ContinuousPadicComplexHoms p (preimageSubgroup ρ τ N)) : transportHomInv τ hc (φ + ψ) = transportHomInv τ hc φ + transportHomInv τ hc ψ := by
  apply Subtype.ext
  funext x
  show (τ : padicInertiaSubgroup p) • ((φ : preimageSubgroup ρ τ N → ℂ_[p]) _ + (ψ : preimageSubgroup ρ τ N → ℂ_[p]) _) = _
  rw [inertia_smul_add]
  rfl

theorem transportHom_smul₂ (a : ℂ_[p]) (φ : ContinuousPadicComplexHoms p N) :
    transportHom τ hc (a • φ) = (((τ : padicInertiaSubgroup p)⁻¹ : padicInertiaSubgroup p) • a) • transportHom τ hc φ := by
  apply Subtype.ext
  funext x
  show ((τ : padicInertiaSubgroup p)⁻¹ : padicInertiaSubgroup p) • (a * (φ : N → ℂ_[p]) _) = _
  rw [padicInertia_smul_mul]
  rfl

theorem lkS'_smul (a : ℂ_[p]) (φ : ContinuousPadicComplexHoms p (preimageSubgroup ρ τ N)) :
    transportHomInv τ hc (a • φ) = ((τ : padicInertiaSubgroup p) • a) • transportHomInv τ hc φ := by
  apply Subtype.ext
  funext x
  show (τ : padicInertiaSubgroup p) • (a * (φ : preimageSubgroup ρ τ N → ℂ_[p]) _) = _
  rw [padicInertia_smul_mul]
  rfl

def conjugateEnd (A : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N)) : Module.End ℂ_[p] (ContinuousPadicComplexHoms p (preimageSubgroup ρ τ N)) where
  toFun w := transportHom τ hc (A (transportHomInv τ hc w))
  map_add' w w' := by rw [lkS'_add, map_add, transportHom_add₂]
  map_smul' a w := by rw [lkS'_smul, map_smul, transportHom_smul₂, RingHom.id_apply, inertia_inv_smul_smul]

theorem conjugateEnd_mul₂ (A B : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N)) :
    conjugateEnd τ hc (A * B) = conjugateEnd τ hc A * conjugateEnd τ hc B := by
  apply LinearMap.ext
  intro w
  show transportHom τ hc (A (B (transportHomInv τ hc w))) = transportHom τ hc (A (transportHomInv τ hc (transportHom τ hc (B (transportHomInv τ hc w)))))
  rw [lkS'_S]

theorem conjugateEnd_one : conjugateEnd τ hc (1 : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N)) = 1 := by
  apply LinearMap.ext
  intro w
  exact transportHom_transportHomInv₂ τ hc w

theorem conjugateEnd_pow (A : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N)) (j : ℕ) :
    conjugateEnd τ hc (A ^ j) = conjugateEnd τ hc A ^ j := by
  induction j with
  | zero => simp only [pow_zero]; exact conjugateEnd_one τ hc
  | succ j ih => rw [pow_succ, pow_succ, conjugateEnd_mul₂, ih]

theorem conjPullback_conjugateEnd (hN : N.Normal) (d : F) (c : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N))
    (hcs : CSpecC p N d c) : CSpecC p (preimageSubgroup ρ τ N) (ρ τ⁻¹ d) (conjugateEnd τ hc c) := by
  intro φ x y hy
  have hm : d * ρ τ x * d⁻¹ ∈ N := hN.conj_mem _ x.2 d
  show ((τ : padicInertiaSubgroup p)⁻¹ : padicInertiaSubgroup p) • ((c (transportHomInv τ hc φ) : ContinuousPadicComplexHoms p N) : N → ℂ_[p]) ⟨ρ τ x, x.2⟩ =
    (φ : preimageSubgroup ρ τ N → ℂ_[p]) y
  rw [hcs (transportHomInv τ hc φ) ⟨ρ τ x, x.2⟩ ⟨d * ρ τ x * d⁻¹, hm⟩ rfl]
  show ((τ : padicInertiaSubgroup p)⁻¹ : padicInertiaSubgroup p) • ((τ : padicInertiaSubgroup p) •
    (φ : preimageSubgroup ρ τ N → ℂ_[p]) ⟨ρ τ⁻¹ (d * ρ τ x * d⁻¹), _⟩) = _
  rw [inertia_inv_smul_smul]
  refine congrArg _ (Subtype.ext ?_)
  show ρ τ⁻¹ (d * ρ τ x * d⁻¹) = (y : F)
  rw [hy, map_mul (ρ τ⁻¹), map_mul (ρ τ⁻¹), map_inv (ρ τ⁻¹) d, action_inv_apply_apply (ρ := ρ) τ]

end

def senOperatorTransport (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] (ρ : H0 →* MulAut F)
    (hc : ∀ σ : H0, Continuous (ρ σ)) (τ : H0) (N : Subgroup F) (Th : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N)),
    ThSpec p ρ N Th → ThSpec p ρ (preimageSubgroup ρ τ N) (conjugateEnd τ hc Th)

end
end AbsoluteGrothendieck.SenOperatorClosedSurface.GaloisMomentTransport
