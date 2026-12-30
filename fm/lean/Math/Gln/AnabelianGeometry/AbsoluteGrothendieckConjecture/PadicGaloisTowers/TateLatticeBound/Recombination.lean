import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.TateLatticeBound.Lifts
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.TateLatticeBound.Approximation

noncomputable section

namespace AbsoluteGrothendieck.PadicGaloisTowers.TateBoundApproximation

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

variable {M : IntermediateField (completedMaxUnramified p) ℂ_[p]} {r : ℕ} (b : Module.Basis (Fin r) (completedMaxUnramified p) M)

theorem finiteDimensional_adjoin_rootOfUnity {m : ℕ} {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ m)) :
    FiniteDimensional (completedMaxUnramified p) (IntermediateField.adjoin (completedMaxUnramified p) {ζ}) := by
  have hi : IsIntegral (completedMaxUnramified p) ζ :=
    IsIntegral.of_pow (pow_pos hp.out.pos m) (by rw [hζ.pow_eq_one]; exact isIntegral_one)
  exact IntermediateField.adjoin.finiteDimensional hi

theorem compositumWithCyclotomicLayer_fd [FiniteDimensional (completedMaxUnramified p) M] {m : ℕ} {ζ : ℂ_[p]}
    (hζ : IsPrimitiveRoot ζ (p ^ m)) : FiniteDimensional (completedMaxUnramified p) (compositumWithCyclotomicLayer M ζ) := by
  have := finiteDimensional_adjoin_rootOfUnity hζ
  exact IntermediateField.finiteDimensional_sup _ _

theorem padicInertia_one_smul₃ (x : ℂ_[p]) : (1 : padicInertiaSubgroup p) • x = x := one_smul _ x

theorem smul_eq_self_of_fixes_basis {γ : padicInertiaSubgroup p} (hγ : ∀ i, γ • ((b i : M) : ℂ_[p]) = ((b i : M) : ℂ_[p])) :
    ∀ y ∈ M, γ • y = y := by
  intro y hy
  have := agree_M b (σ := γ) (τ := 1) (fun i => by rw [padicInertia_one_smul₃]; exact hγ i) hy
  rw [mem_inertiaEqualizerField_iff, padicInertia_one_smul₃] at this
  exact this

theorem padicInertia_smul_mul₂ (σ : padicInertiaSubgroup p) (a c : ℂ_[p]) : σ • (a * c) = σ • a * σ • c :=
  smul_mul' σ a c

theorem padicInertia_smul_sub₃ (σ : padicInertiaSubgroup p) (a c : ℂ_[p]) : σ • (a - c) = σ • a - σ • c :=
  smul_sub σ a c

section

variable {m : ℕ} {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ m))
  {N : Finset (Fin r → ℂ_[p])} (hN : (N : Set (Fin r → ℂ_[p])) = basisImageVectorSet b m)

include hζ hN in
theorem chosenLiftConjugateSum_mem [FiniteDimensional (completedMaxUnramified p) M] (hconj : AbsoluteGrothendieck.PadicGaloisTowers.Gal.conjugateInducedByInertia p)
    (hMst : ∀ σ : padicInertiaSubgroup p, ∀ y ∈ M, σ • y ∈ M) {x : ℂ_[p]} (hx : x ∈ compositumWithCyclotomicLayer M ζ) (i : Fin r) :
    chosenLiftConjugateSum b m N x i ∈ IntermediateField.adjoin (completedMaxUnramified p) {ζ} := by
  have := compositumWithCyclotomicLayer_fd hζ (M := M)
  have hE := finiteDimensional_adjoin_rootOfUnity hζ
  have hxb : x * ((b i : M) : ℂ_[p]) ∈ compositumWithCyclotomicLayer M ζ :=
    mul_mem hx ((le_sup_left : M ≤ compositumWithCyclotomicLayer M ζ) (b i).2)
  have htF : chosenLiftConjugateSum b m N x i ∈ compositumWithCyclotomicLayer M ζ := by
    unfold chosenLiftConjugateSum
    exact sum_mem fun v _ => smul_mem_sup_adjoin_rootOfUnity M m ζ hζ.pow_eq_one _ (hMst _) _ hxb
  have hint0 : IsIntegral (completedMaxUnramified p) (chosenLiftConjugateSum b m N x i) :=
    IntermediateField.isIntegral_iff.1
      (IsIntegral.of_finite (completedMaxUnramified p) (⟨_, htF⟩ : compositumWithCyclotomicLayer M ζ))
  have hint : IsIntegral (IntermediateField.adjoin (completedMaxUnramified p) {ζ}) (chosenLiftConjugateSum b m N x i) :=
    hint0.tower_top
  refine mem_of_minpoly_unique_root _ _ hint fun z hz => ?_
  obtain ⟨ρ, hρE, rfl⟩ := hconj _ hE _ z hint hz
  have hρζ : ρ • ζ = ζ := hρE ζ (IntermediateField.mem_adjoin_simple_self _ _)
  exact chosenLiftConjugateSum_fix b hζ hN hx ρ ((fixesRootOfUnityIff_holds m ζ hζ ρ).1 hρζ) i

include hζ hN in
theorem chosenLiftConjugateSum_sum {x : ℂ_[p]} (hx : x ∈ compositumWithCyclotomicLayer M ζ) (l : Fin r → ℂ_[p])
    (hl1 : ∑ i, l i * basisImageVector b 1 i = 1)
    (hl0 : ∀ v ∈ N, v ≠ basisImageVector b 1 → ∑ i, l i * v i = 0) :
    ∑ i, l i * chosenLiftConjugateSum b m N x i = x := by
  have memN : ∀ v, v ∈ N ↔ v ∈ basisImageVectorSet b m := fun v => by rw [← Finset.mem_coe, hN]
  have hv0 : basisImageVector b 1 ∈ basisImageVectorSet b m := ⟨1, by simp, rfl⟩
  have step : ∀ v ∈ N, ∑ i, l i * (chosenInertiaLift b m v • (x * ((b i : M) : ℂ_[p]))) =
      (chosenInertiaLift b m v • x) * ∑ i, l i * v i := by
    intro v hv
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hvi : chosenInertiaLift b m v • ((b i : M) : ℂ_[p]) = v i :=
      congrFun (chosenInertiaLift_spec b ((memN v).1 hv)).2 i
    rw [padicInertia_smul_mul₂, hvi]
    ring
  calc ∑ i, l i * chosenLiftConjugateSum b m N x i
      = ∑ v ∈ N, ∑ i, l i * (chosenInertiaLift b m v • (x * ((b i : M) : ℂ_[p]))) := by
        unfold chosenLiftConjugateSum
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
    _ = ∑ v ∈ N, (chosenInertiaLift b m v • x) * ∑ i, l i * v i :=
        Finset.sum_congr rfl fun v hv => step v hv
    _ = chosenInertiaLift b m (basisImageVector b 1) • x := by
        rw [Finset.sum_eq_single_of_mem _ ((memN _).2 hv0)
          (fun v hv hne => by rw [hl0 v hv hne, mul_zero]), hl1, mul_one]
    _ = x := by
        have h1 := chosenInertiaLift_spec b hv0
        have := smul_eq_smul_of_basisImageVector_eq b hζ h1.1 (σ := chosenInertiaLift b m (basisImageVector b 1)) (τ := 1)
          (by simp) h1.2 x hx
        rw [this, padicInertia_one_smul₃]

include hζ in
theorem chosenLiftConjugateSum_bound (hMst : ∀ σ : padicInertiaSubgroup p, ∀ y ∈ M, σ • y ∈ M) {x : ℂ_[p]}
    (hx : x ∈ compositumWithCyclotomicLayer M ζ) {γ : padicInertiaSubgroup p}
    (hγ : ∀ i, γ • ((b i : M) : ℂ_[p]) = ((b i : M) : ℂ_[p])) (i : Fin r) :
    ‖algebraMap ℚ_[p] ℂ_[p] ((inertiaCyclotomicChar p γ : ℤ_[p]) : ℚ_[p]) * (γ • chosenLiftConjugateSum b m N x i) -
        chosenLiftConjugateSum b m N x i‖ ≤
      ‖((b i : M) : ℂ_[p])‖ *
        ‖algebraMap ℚ_[p] ℂ_[p] ((inertiaCyclotomicChar p γ : ℤ_[p]) : ℚ_[p]) * (γ • x) - x‖ := by
  set c := algebraMap ℚ_[p] ℂ_[p] ((inertiaCyclotomicChar p γ : ℤ_[p]) : ℚ_[p]) with hc
  have hγM := smul_eq_self_of_fixes_basis b hγ
  have hxb : x * ((b i : M) : ℂ_[p]) ∈ compositumWithCyclotomicLayer M ζ :=
    mul_mem hx ((le_sup_left : M ≤ compositumWithCyclotomicLayer M ζ) (b i).2)
  have hcomm : ∀ ρ : padicInertiaSubgroup p, ∀ y ∈ compositumWithCyclotomicLayer M ζ, γ • ρ • y = ρ • γ • y := by
    intro ρ y hy
    rw [← padicInertia_mul_smul, ← padicInertia_mul_smul]
    refine agree_F b ζ (fun j => ?_) ?_ y hy
    · rw [padicInertia_mul_smul, padicInertia_mul_smul, hγ j]
      exact hγM _ (hMst ρ _ (b j).2)
    · rw [inertiaCyclotomicChar_cyc m ζ hζ.pow_eq_one, inertiaCyclotomicChar_cyc m ζ hζ.pow_eq_one, map_mul, map_mul,
        mul_comm (inertiaCyclotomicChar p γ)]
  have hterm : ∀ v ∈ N, c * (γ • (chosenInertiaLift b m v • (x * ((b i : M) : ℂ_[p])))) -
      chosenInertiaLift b m v • (x * ((b i : M) : ℂ_[p])) =
      chosenInertiaLift b m v • ((c * (γ • x) - x) * ((b i : M) : ℂ_[p])) := by
    intro v _
    rw [hcomm _ _ hxb, padicInertia_smul_mul₂ γ, hγ i]
    have hcf : chosenInertiaLift b m v • c = c := smul_algebraMap_inertiaCyclotomicChar γ _
    rw [sub_mul, mul_assoc, padicInertia_smul_sub₃, padicInertia_smul_mul₂ _ c, hcf, padicInertia_smul_mul₂, padicInertia_smul_mul₂]
  have e : c * (γ • chosenLiftConjugateSum b m N x i) - chosenLiftConjugateSum b m N x i =
      ∑ v ∈ N, chosenInertiaLift b m v • ((c * (γ • x) - x) * ((b i : M) : ℂ_[p])) := by
    unfold chosenLiftConjugateSum
    have hs : γ • ∑ v ∈ N, chosenInertiaLift b m v • (x * ((b i : M) : ℂ_[p])) =
        ∑ v ∈ N, γ • (chosenInertiaLift b m v • (x * ((b i : M) : ℂ_[p]))) := Finset.smul_sum
    rw [hs, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl hterm
  rw [e]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun v _ => ?_
  rw [norm_inertia_smul₂, norm_mul, mul_comm]

end

end AbsoluteGrothendieck.PadicGaloisTowers.TateBoundApproximation
