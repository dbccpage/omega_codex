import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.RankOneLatticeBound.Lifts

noncomputable section

namespace AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

variable {M : IntermediateField (completedMaxUnramified p) ℂ_[p]} {r : ℕ} (b : Module.Basis (Fin r) (completedMaxUnramified p) M)

theorem inertia_smul_mul₆ (ρ : padicInertiaSubgroup p) (x y : ℂ_[p]) : ρ • (x * y) = ρ • x * ρ • y := smul_mul' _ _ _

theorem inertia_smul_pow₂ (ρ : padicInertiaSubgroup p) (x : ℂ_[p]) (k : ℕ) : ρ • x ^ k = (ρ • x) ^ k := smul_pow' _ _ _

theorem inertia_one_smul₂ (x : ℂ_[p]) : (1 : padicInertiaSubgroup p) • x = x := one_smul _ _

theorem mul_smul_mul_sub_smul_mul_of_fixed (τ : padicInertiaSubgroup p) (ι g x c : ℂ_[p]) (hι : τ • ι = ι) :
    ι * τ • (g * c) - τ • (x * c) = τ • ((ι * g - x) * c) := by
  have h : (inertiaAlgHom τ) ((ι * g - x) * c) = ι * inertiaAlgHom τ (g * c) - inertiaAlgHom τ (x * c) := by
    rw [sub_mul, map_sub, mul_assoc, map_mul, inertiaAlgHom_apply τ ι, hι]
  simpa only [inertiaAlgHom_apply] using h.symm

section

variable {m : ℕ} {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ m))
  {N : Finset (Fin r → ℂ_[p])} (hN : (N : Set (Fin r → ℂ_[p])) = basisImageVectorSet b m)
  (hMst : ∀ σ : padicInertiaSubgroup p, ∀ y ∈ M, σ • y ∈ M)

include hζ hMst in
theorem liftConjugateSum_memF {x : ℂ_[p]} (hx : x ∈ cyclotomicCompositum M ζ) (i : Fin r) :
    liftConjugateSum b m N x i ∈ cyclotomicCompositum M ζ := by
  refine sum_mem fun v _ => ?_
  exact smul_mem_sup_adjoin_rootOfUnity M m ζ hζ.pow_eq_one _ (hMst _) _
    (mul_mem hx ((le_sup_left : M ≤ cyclotomicCompositum M ζ) (b i).2))

include hζ hN hMst in
theorem liftConjugateSum_mem [FiniteDimensional (completedMaxUnramified p) M] (hconj : AbsoluteGrothendieck.PadicGaloisTowers.Gal.conjugateInducedByInertia p)
    {x : ℂ_[p]} (hx : x ∈ cyclotomicCompositum M ζ) (i : Fin r) :
    liftConjugateSum b m N x i ∈ IntermediateField.adjoin (completedMaxUnramified p) {ζ} := by
  have hζi : IsIntegral (completedMaxUnramified p) ζ :=
    IsIntegral.of_pow (pow_pos hp.out.pos m) (by rw [hζ.pow_eq_one]; exact isIntegral_one)
  have hfdE : FiniteDimensional (completedMaxUnramified p) (IntermediateField.adjoin (completedMaxUnramified p) {ζ}) :=
    IntermediateField.adjoin.finiteDimensional hζi
  have hF := liftConjugateSum_memF b (N := N) hζ hMst hx i
  have hint : IsIntegral (completedMaxUnramified p) (liftConjugateSum b m N x i) :=
    IntermediateField.isIntegral_iff.1 (IsIntegral.of_finite (completedMaxUnramified p) (⟨_, hF⟩ : cyclotomicCompositum M ζ))
  have hintE : IsIntegral (IntermediateField.adjoin (completedMaxUnramified p) {ζ}) (liftConjugateSum b m N x i) :=
    hint.tower_top
  refine mem_of_minpoly_unique_root _ _ hintE fun z hz => ?_
  obtain ⟨ρ, hρE, hρz⟩ := hconj _ hfdE _ z hintE hz
  have hρm := (fixesRootOfUnityIff_holds m ζ hζ ρ).1 (hρE ζ (IntermediateField.mem_adjoin_simple_self _ _))
  rw [← hρz]
  exact liftConjugateSum_fix b hζ hN hx ρ hρm i

open Classical in
include hζ hN in
theorem liftConjugateSum_sum (l : Fin r → ℂ_[p])
    (hl : ∀ v ∈ N, ∑ i, l i * v i = if v = basisImageVector b 1 then 1 else 0)
    {x : ℂ_[p]} (hx : x ∈ cyclotomicCompositum M ζ) :
    ∑ i, l i * liftConjugateSum b m N x i = x := by
  have memN : ∀ v, v ∈ N ↔ v ∈ basisImageVectorSet b m := fun v => by rw [← Finset.mem_coe, hN]
  have h1 : ‖(inertiaCyclotomicChar p (1 : padicInertiaSubgroup p) : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
    rw [map_one, Units.val_one, sub_self, norm_zero]; positivity
  have hv0 : basisImageVector b 1 ∈ N := (memN _).2 ⟨1, h1, rfl⟩
  have e1 : ∀ v ∈ N, ∑ i, l i * (inertiaLiftOfVector b m v • (x * ((b i : M) : ℂ_[p]))) =
      inertiaLiftOfVector b m v • x * (if v = basisImageVector b 1 then 1 else 0) := by
    intro v hv
    rw [← hl v hv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hvi : inertiaLiftOfVector b m v • ((b i : M) : ℂ_[p]) = v i :=
      congrFun (inertiaLiftOfVector_spec b ((memN v).1 hv)).2 i
    rw [inertia_smul_mul₆, hvi]
    ring
  unfold liftConjugateSum
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl e1]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' N, if_pos hv0]
  have hs := inertiaLiftOfVector_spec b ((memN _).1 hv0)
  rw [agree_vec b hζ hs.1 h1 hs.2 x hx, inertia_one_smul₂]

include hζ hN hMst in
theorem liftConjugateSum_bound (γ : padicInertiaSubgroup p) (hγ : ∀ i, γ • ((b i : M) : ℂ_[p]) = ((b i : M) : ℂ_[p]))
    {x : ℂ_[p]} (hx : x ∈ cyclotomicCompositum M ζ) (i : Fin r) :
    ‖algebraMap ℚ_[p] ℂ_[p] ((inertiaCyclotomicChar p γ : ℤ_[p]) : ℚ_[p]) * γ • liftConjugateSum b m N x i -
        liftConjugateSum b m N x i‖ ≤
      ‖((b i : M) : ℂ_[p])‖ *
        ‖algebraMap ℚ_[p] ℂ_[p] ((inertiaCyclotomicChar p γ : ℤ_[p]) : ℚ_[p]) * γ • x - x‖ := by
  set ι := algebraMap ℚ_[p] ℂ_[p] ((inertiaCyclotomicChar p γ : ℤ_[p]) : ℚ_[p]) with hι
  have memN : ∀ v, v ∈ N ↔ v ∈ basisImageVectorSet b m := fun v => by rw [← Finset.mem_coe, hN]
  have hγM : ∀ y ∈ M, γ • y = y := fun y hy => by
    have := agree_M b (σ := γ) (τ := 1) (fun j => by rw [hγ j, inertia_one_smul₂]) hy
    rw [mem_inertiaEqualizerField_iff, inertia_one_smul₂] at this
    exact this
  have hxb : x * ((b i : M) : ℂ_[p]) ∈ cyclotomicCompositum M ζ :=
    mul_mem hx ((le_sup_left : M ≤ cyclotomicCompositum M ζ) (b i).2)
  have hcomm : ∀ v ∈ N, ∀ y ∈ cyclotomicCompositum M ζ,
      γ • inertiaLiftOfVector b m v • y = inertiaLiftOfVector b m v • γ • y := by
    intro v hv y hy
    have hτm := (inertiaLiftOfVector_spec b ((memN v).1 hv)).1
    have hτζ := (fixesRootOfUnityIff_holds m ζ hζ _).2 hτm
    rw [← inertia_mul_smul₃, ← inertia_mul_smul₃]
    refine agree_F b ζ (fun j => ?_) ?_ y hy
    · rw [inertia_mul_smul₃, inertia_mul_smul₃, hγ j, hγM _ (hMst _ _ (b j).2)]
    · rw [inertia_mul_smul₃, inertia_mul_smul₃, hτζ, inertiaCyclotomicChar_cyc m ζ hζ.pow_eq_one γ, inertia_smul_pow₂, hτζ]
  have hterm : ∀ v ∈ N, ι * γ • (inertiaLiftOfVector b m v • (x * ((b i : M) : ℂ_[p]))) -
      inertiaLiftOfVector b m v • (x * ((b i : M) : ℂ_[p])) =
      inertiaLiftOfVector b m v • ((ι * γ • x - x) * ((b i : M) : ℂ_[p])) := by
    intro v hv
    rw [hcomm v hv _ hxb, inertia_smul_mul₆ γ, hγ i]
    exact mul_smul_mul_sub_smul_mul_of_fixed _ _ _ _ _ (smul_algebraMap_inertiaCyclotomicChar _ _)
  unfold liftConjugateSum
  rw [← inertiaAlgHom_apply, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp only [inertiaAlgHom_apply]
  rw [Finset.sum_congr rfl hterm]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun v _ => ?_
  rw [sub_isom, norm_mul, mul_comm]

end

end AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup
