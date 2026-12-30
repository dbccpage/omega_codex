import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.RankOneLatticeBound.ConjugateVectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.TateLatticeBound.Statement

noncomputable section

namespace AbsoluteGrothendieck.PadicGaloisTowers.TateBoundApproximation

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

variable {M : IntermediateField (completedMaxUnramified p) ℂ_[p]} {r : ℕ} (b : Module.Basis (Fin r) (completedMaxUnramified p) M)

theorem norm_inertiaCyclotomicChar_inv_sub_one_eq (σ : padicInertiaSubgroup p) :
    ‖(inertiaCyclotomicChar p σ⁻¹ : ℤ_[p]) - 1‖ = ‖(inertiaCyclotomicChar p σ : ℤ_[p]) - 1‖ := by
  have e : (inertiaCyclotomicChar p σ⁻¹ : ℤ_[p]) - 1 =
      ((inertiaCyclotomicChar p σ)⁻¹ : ℤ_[p]ˣ) * -((inertiaCyclotomicChar p σ : ℤ_[p]) - 1) := by
    rw [map_inv]
    linear_combination Units.inv_mul (inertiaCyclotomicChar p σ)
  rw [e, norm_mul, PadicInt.norm_units, one_mul, norm_neg]

theorem padicInertia_mul_smul (ρ τ : padicInertiaSubgroup p) (x : ℂ_[p]) : (ρ * τ) • x = ρ • τ • x := mul_smul _ _ _

theorem padicInertia_inv_smul_smul (ρ : padicInertiaSubgroup p) (x : ℂ_[p]) : ρ⁻¹ • ρ • x = x := inv_smul_smul _ _

theorem padicInertia_smul_inv_smul₂ (ρ : padicInertiaSubgroup p) (x : ℂ_[p]) : ρ • ρ⁻¹ • x = x := smul_inv_smul _ _

theorem basisImageVector_mul (ρ τ : padicInertiaSubgroup p) (i : Fin r) :
    basisImageVector b (ρ * τ) i = ρ • basisImageVector b τ i := mul_smul _ _ _

open Classical in
def chosenInertiaLift (m : ℕ) (v : Fin r → ℂ_[p]) : padicInertiaSubgroup p :=
  if h : v ∈ basisImageVectorSet b m then h.choose else 1

theorem chosenInertiaLift_spec {m : ℕ} {v : Fin r → ℂ_[p]} (h : v ∈ basisImageVectorSet b m) :
    ‖(inertiaCyclotomicChar p (chosenInertiaLift b m v) : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ)) ∧
      basisImageVector b (chosenInertiaLift b m v) = v := by
  rw [chosenInertiaLift, dif_pos h]
  exact h.choose_spec

abbrev compositumWithCyclotomicLayer (M : IntermediateField (completedMaxUnramified p) ℂ_[p]) (ζ : ℂ_[p]) :
    IntermediateField (completedMaxUnramified p) ℂ_[p] :=
  M ⊔ IntermediateField.adjoin (completedMaxUnramified p) {ζ}

def chosenLiftConjugateSum (m : ℕ) (N : Finset (Fin r → ℂ_[p])) (x : ℂ_[p]) (i : Fin r) : ℂ_[p] :=
  ∑ v ∈ N, chosenInertiaLift b m v • (x * ((b i : M) : ℂ_[p]))

section

variable {m : ℕ} {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ m))
  {N : Finset (Fin r → ℂ_[p])} (hN : (N : Set (Fin r → ℂ_[p])) = basisImageVectorSet b m)

include hζ in
theorem smul_eq_smul_of_basisImageVector_eq {σ τ : padicInertiaSubgroup p} (hσ : ‖(inertiaCyclotomicChar p σ : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ)))
    (hτ : ‖(inertiaCyclotomicChar p τ : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ))) (h : basisImageVector b σ = basisImageVector b τ) :
    ∀ y ∈ compositumWithCyclotomicLayer M ζ, σ • y = τ • y :=
  agree_F b ζ (fun i => congrFun h i)
    (((fixesRootOfUnityIff_holds m ζ hζ σ).2 hσ).trans ((fixesRootOfUnityIff_holds m ζ hζ τ).2 hτ).symm)

include hζ hN in
theorem chosenLiftConjugateSum_fix {x : ℂ_[p]} (hx : x ∈ compositumWithCyclotomicLayer M ζ) (ρ : padicInertiaSubgroup p)
    (hρ : ‖(inertiaCyclotomicChar p ρ : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ))) (i : Fin r) :
    ρ • chosenLiftConjugateSum b m N x i = chosenLiftConjugateSum b m N x i := by
  have hxb : x * ((b i : M) : ℂ_[p]) ∈ compositumWithCyclotomicLayer M ζ :=
    mul_mem hx ((le_sup_left : M ≤ compositumWithCyclotomicLayer M ζ) (b i).2)
  have memN : ∀ v, v ∈ N ↔ v ∈ basisImageVectorSet b m := fun v => by rw [← Finset.mem_coe, hN]
  have hmul : ∀ σ τ : padicInertiaSubgroup p, ‖(inertiaCyclotomicChar p σ : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ)) →
      ‖(inertiaCyclotomicChar p τ : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ)) →
      ‖(inertiaCyclotomicChar p (σ * τ) : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := fun σ τ h1 h2 =>
    (norm_inertiaCyclotomicChar_mul_sub_one_le σ τ).trans (max_le h1 h2)
  have hρi : ‖(inertiaCyclotomicChar p ρ⁻¹ : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
    rw [norm_inertiaCyclotomicChar_inv_sub_one_eq]; exact hρ
  unfold chosenLiftConjugateSum
  rw [← inertiaAlgHom_apply, map_sum]
  simp only [inertiaAlgHom_apply]
  refine Finset.sum_nbij' (fun v => basisImageVector b (ρ * chosenInertiaLift b m v))
    (fun w => basisImageVector b (ρ⁻¹ * chosenInertiaLift b m w)) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    exact (memN _).2 ⟨_, hmul _ _ hρ (chosenInertiaLift_spec b ((memN v).1 hv)).1, rfl⟩
  · intro w hw
    exact (memN _).2 ⟨_, hmul _ _ hρi (chosenInertiaLift_spec b ((memN w).1 hw)).1, rfl⟩
  · intro v hv
    have h1 : basisImageVector b (ρ * chosenInertiaLift b m v) ∈ basisImageVectorSet b m :=
      ⟨_, hmul _ _ hρ (chosenInertiaLift_spec b ((memN v).1 hv)).1, rfl⟩
    funext j
    rw [basisImageVector_mul, (chosenInertiaLift_spec b h1).2, basisImageVector_mul, padicInertia_inv_smul_smul,
      (chosenInertiaLift_spec b ((memN v).1 hv)).2]
  · intro w hw
    have h1 : basisImageVector b (ρ⁻¹ * chosenInertiaLift b m w) ∈ basisImageVectorSet b m :=
      ⟨_, hmul _ _ hρi (chosenInertiaLift_spec b ((memN w).1 hw)).1, rfl⟩
    funext j
    rw [basisImageVector_mul, (chosenInertiaLift_spec b h1).2, basisImageVector_mul, padicInertia_smul_inv_smul₂,
      (chosenInertiaLift_spec b ((memN w).1 hw)).2]
  · intro v hv
    have hv' := (memN v).1 hv
    have h1 : basisImageVector b (ρ * chosenInertiaLift b m v) ∈ basisImageVectorSet b m :=
      ⟨_, hmul _ _ hρ (chosenInertiaLift_spec b hv').1, rfl⟩
    rw [← padicInertia_mul_smul]
    exact smul_eq_smul_of_basisImageVector_eq b hζ (hmul _ _ hρ (chosenInertiaLift_spec b hv').1) (chosenInertiaLift_spec b h1).1
      (chosenInertiaLift_spec b h1).2.symm _ hxb

end

end AbsoluteGrothendieck.PadicGaloisTowers.TateBoundApproximation
