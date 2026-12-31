import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.MomentData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.RationalMoments
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.KernelOfDerivations

open MvPolynomial

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharZero K] {d : ℕ}

section MomentRationality

variable {HH : Type} [Field HH] [Algebra (GaussCompletion K d) HH]

def weightedPointMoment {Y : Type} [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH)
    (μ : MvPolynomial (Fin (d + 1)) K) : HH :=
  ∑ y, M y * MvPolynomial.eval₂ (constantsToExtension K d HH) (u y) μ

theorem weightedPointMoment_add {Y : Type} [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH)
    (p q : MvPolynomial (Fin (d + 1)) K) :
    weightedPointMoment u M (p + q) = weightedPointMoment u M p + weightedPointMoment u M q := by
  simp only [weightedPointMoment, MvPolynomial.eval₂_add, mul_add, Finset.sum_add_distrib]

theorem weightedPointMoment_C {Y : Type} [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH) (c : K)
    (p : MvPolynomial (Fin (d + 1)) K) :
    weightedPointMoment u M (MvPolynomial.C c * p) = constantsToExtension K d HH c * weightedPointMoment u M p := by
  simp only [weightedPointMoment, Finset.mul_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

theorem weightedPointMoment_X_mul_X_mul {Y : Type} [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH)
    (a : Fin (d + 1)) (hua : ∀ y, u y a = 1) (p : MvPolynomial (Fin (d + 1)) K) :
    weightedPointMoment u M (MvPolynomial.X a * MvPolynomial.X a * p) = weightedPointMoment u M p := by
  simp only [weightedPointMoment, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hua, one_mul]

theorem weightedPointMoment_deg2 {Y : Type} [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH)
    (j k : Fin (d + 1)) :
    weightedPointMoment u M (MvPolynomial.X j * MvPolynomial.X k : MvPolynomial (Fin (d + 1)) K) =
      ∑ y, M y * u y j * u y k := by
  simp only [weightedPointMoment, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, mul_assoc]

theorem weightedPointMoment_rel (D' : Fin (d + 1) → Derivation ℤ HH HH)
    (hD' : ∀ j f, D' j (algebraMap _ HH f) = algebraMap _ HH (gaussCompletionPderiv K d j f))
    {Y : Type} [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH) (a : Fin (d + 1))
    (hua : ∀ y, u y a = 1) (hM : ∀ y i k, D' i (M y * u y k) = D' k (M y * u y i))
    (hdu : ∀ y i j k, D' i (u y j) * u y k = D' k (u y j) * u y i)
    (p : MvPolynomial (Fin (d + 1)) K) (i : Fin (d + 1)) :
    D' i (weightedPointMoment u M p) = D' a (weightedPointMoment u M (p * MvPolynomial.X i)) := by
  simp only [weightedPointMoment, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h := closed_form_eval_mul_of_mvPolynomial D' hD' (u y) (M y) (hM y) (hdu y) p i a
  rw [hua y, mul_one] at h
  rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, mul_comm (M y),
    show ∀ A B C : HH, B * (A * C) = A * B * C from fun A B C => by ring]
  exact h

theorem exists_weightedPointMoment_eq_algebraMap [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH]
    {Y : Type} [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH)
    (hperm : ∀ σ : HH ≃ₐ[GaussCompletion K d] HH, ∃ π : Equiv.Perm Y,
      ∀ y, (∀ j, σ (u y j) = u (π y) j) ∧ σ (M y) = M (π y))
    (μ : MvPolynomial (Fin (d + 1)) K) :
    ∃ t : GaussCompletion K d, weightedPointMoment u M μ = algebraMap _ HH t := by
  obtain ⟨t, ht⟩ := galois_inv u M hperm (MvPolynomial.map (gaussCompletionConst K d) μ)
  refine ⟨t, ?_⟩
  rw [← ht]
  simp only [weightedPointMoment, MvPolynomial.eval₂_map]
  rfl

end MomentRationality

theorem T0_add {Γ : Type} [Fintype Γ] (x : Γ → Fin (d + 1) → K) (a : Fin (d + 1))
    (p q : MvPolynomial (Fin (d + 1)) K) :
    cuspMoment x a (p + q) = cuspMoment x a p + cuspMoment x a q := by
  simp only [cuspMoment, map_add, add_mul, add_div, Finset.sum_add_distrib]

theorem cuspMoment_C_mul {Γ : Type} [Fintype Γ] (x : Γ → Fin (d + 1) → K) (a : Fin (d + 1)) (c : K)
    (p : MvPolynomial (Fin (d + 1)) K) :
    cuspMoment x a (MvPolynomial.C c * p) = gaussCompletionConst K d c * cuspMoment x a p := by
  simp only [cuspMoment, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c' _ => ?_
  simp only [map_mul, MvPolynomial.eval_C]
  ring

theorem cuspMoment_X_mul_X_mul {Γ : Type} [Fintype Γ] (x : Γ → Fin (d + 1) → K) (hx : ∀ c j, x c j ≠ 0)
    (a : Fin (d + 1)) (p : MvPolynomial (Fin (d + 1)) K) :
    cuspMoment x a (MvPolynomial.X a * MvPolynomial.X a * p) = cuspMoment x a p := by
  simp only [cuspMoment]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [map_mul, MvPolynomial.eval_X, div_self (hx c a), one_mul]

variable {HH : Type} [Field HH] [Algebra (GaussCompletion K d) HH]
  [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH]

set_option maxHeartbeats 800000 in
theorem moment_mem_adjoinOmittedVarField (hK : isDiscretelyValuedNorm K) (D' : Fin (d + 1) → Derivation ℤ HH HH) {Y : Type}
    [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH) {Γ : Type} [Fintype Γ]
    (x : Γ → Fin (d + 1) → K) (a : Fin (d + 1)) (h : isMomentData K d HH D' u M x a)
    (μ : MvPolynomial (Fin (d + 1)) K) :
    ∃ t ∈ adjoinOmittedVarField (K := K) a, weightedPointMoment u M μ = algebraMap _ HH t := by
  obtain ⟨hD', -, hua, -, -, hperm, hM, hdu, hx, hAb⟩ := h
  choose τ hτ using fun ν => exists_weightedPointMoment_eq_algebraMap u M hperm ν
  have hinj : Function.Injective (algebraMap (GaussCompletion K d) HH) :=
    (algebraMap (GaussCompletion K d) HH).injective
  have τadd : ∀ p q, τ (p + q) = τ p + τ q := fun p q =>
    hinj (by rw [map_add, ← hτ, ← hτ, ← hτ, weightedPointMoment_add])
  have τC : ∀ c p, τ (MvPolynomial.C c * p) = gaussCompletionConst K d c * τ p := fun c p =>
    hinj (by rw [map_mul, ← hτ, ← hτ, weightedPointMoment_C]; rfl)
  have τaa : ∀ p, τ (MvPolynomial.X a * MvPolynomial.X a * p) = τ p := fun p =>
    hinj (by rw [← hτ, ← hτ, weightedPointMoment_X_mul_X_mul u M a hua])
  have τrel : ∀ p i, gaussCompletionPderiv K d i (τ p) = gaussCompletionPderiv K d a (τ (p * MvPolynomial.X i)) := fun p i =>
    hinj (by rw [← hD', ← hD', ← hτ, ← hτ]; exact weightedPointMoment_rel D' hD' u M a hua hM hdu p i)
  have τ2 : ∀ j k, τ (MvPolynomial.X j * MvPolynomial.X k) =
      cuspMoment x a (MvPolynomial.X j * MvPolynomial.X k) := fun j k =>
    hinj (by rw [← hτ, weightedPointMoment_deg2, hAb j k, cuspMoment_deg2 x hx a j k])
  obtain ⟨U, hU⟩ : ∃ U : MvPolynomial (Fin (d + 1)) K → GaussCompletion K d,
      ∀ ν, U ν = τ ν - cuspMoment x a ν := ⟨_, fun _ => rfl⟩
  have Uadd : ∀ p q, U (p + q) = U p + U q := by
    intro p q; simp only [hU, τadd, T0_add]; ring
  have UC : ∀ c p, U (MvPolynomial.C c * p) = gaussCompletionConst K d c * U p := by
    intro c p; simp only [hU, τC, cuspMoment_C_mul]; ring
  have Uaa : ∀ p, U (MvPolynomial.X a * MvPolynomial.X a * p) = U p := by
    intro p; simp only [hU, τaa, cuspMoment_X_mul_X_mul x hx]
  have U2 : ∀ j k, U (MvPolynomial.X j * MvPolynomial.X k) = 0 := by
    intro j k; simp only [hU, τ2, sub_self]
  let Dl : Fin (d + 1) → (GaussCompletion K d →ₗ[ℤ] GaussCompletion K d) := fun i =>
    (completedPartialDerivation (K := K) i).toLinearMap
  have hDl : ∀ i z, Dl i z = gaussCompletionPderiv K d i z := fun _ _ => rfl
  have Urel : ∀ p i, Dl i (U p) = Dl a (U (p * MvPolynomial.X i)) := by
    intro p i
    rw [hU, hU, map_sub, map_sub, hDl, hDl, hDl, hDl, τrel, cuspMoment_rel x hx a p i]
  have hcomm : ∀ i, Commute (Dl a) (Dl i) := fun i =>
    LinearMap.ext fun z => by
      simp only [Module.End.mul_apply, hDl]
      exact gaussCompletionPderiv_comm a i z
  have Q : ∀ p : MvPolynomial (Fin (d + 1)) K, ∀ j k, ∃ N : ℕ,
      (Dl a ^ N) (U (MvPolynomial.X j * MvPolynomial.X k * p)) = 0 := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      intro j k
      refine ⟨0, ?_⟩
      rw [pow_zero, Module.End.one_apply, mul_comm, UC, U2, mul_zero]
    | add p q hp hq =>
      intro j k
      obtain ⟨N1, h1⟩ := hp j k
      obtain ⟨N2, h2⟩ := hq j k
      refine ⟨N1 + N2, ?_⟩
      rw [mul_add, Uadd, map_add]
      have e1 : (Dl a ^ (N1 + N2)) (U (MvPolynomial.X j * MvPolynomial.X k * p)) = 0 := by
        rw [show N1 + N2 = N2 + N1 from Nat.add_comm _ _, pow_add, Module.End.mul_apply, h1, map_zero]
      have e2 : (Dl a ^ (N1 + N2)) (U (MvPolynomial.X j * MvPolynomial.X k * q)) = 0 := by
        rw [pow_add, Module.End.mul_apply, h2, map_zero]
      rw [e1, e2, add_zero]
    | mul_X p i hp =>
      intro j k
      obtain ⟨N, hN⟩ := hp j k
      refine ⟨N + 1, ?_⟩
      rw [← mul_assoc, pow_succ, Module.End.mul_apply, ← Urel, ← Module.End.mul_apply,
        ((hcomm i).pow_left N).eq, Module.End.mul_apply, hN, map_zero]
  obtain ⟨N, hN⟩ := Q μ a a
  rw [Uaa, Module.End.pow_apply] at hN
  have hN' : (gaussCompletionPderiv K d a)^[N] (U μ) = 0 := hN
  obtain ⟨e, he, hsum⟩ := poly_of_iterate hK a N (U μ) hN'
  have hUmem : U μ ∈ adjoinOmittedVarField (K := K) a := by
    rw [hsum]
    exact sum_mem fun i _ => mul_mem (Subfield.subset_closure (Set.mem_union_left _ (he i)))
      (pow_mem (Subfield.subset_closure (Set.mem_union_right _ (Set.mem_singleton _))) _)
  obtain ⟨r, hr⟩ := cuspMoment_mem x a μ
  have hcuspMomentMem : cuspMoment x a μ ∈ adjoinOmittedVarField (K := K) a := by
    rw [hr]
    exact rationalFunction_mem_adjoinOmittedVarField a r
  refine ⟨τ μ, ?_, hτ μ⟩
  have : τ μ = U μ + cuspMoment x a μ := by rw [hU]; ring
  rw [this]
  exact add_mem hUmem hcuspMomentMem

theorem moment_mem_adjoinOmittedVarField_of_coeff_mem (hK : isDiscretelyValuedNorm K) (D' : Fin (d + 1) → Derivation ℤ HH HH) {Y : Type}
    [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH) {Γ : Type} [Fintype Γ]
    (x : Γ → Fin (d + 1) → K) (a : Fin (d + 1)) (h : isMomentData K d HH D' u M x a)
    (μ : MvPolynomial (Fin (d + 1)) (GaussCompletion K d)) (hμ : ∀ m, μ.coeff m ∈ adjoinOmittedVarField a) :
    ∃ t ∈ adjoinOmittedVarField (K := K) a,
      ∑ y, M y * MvPolynomial.eval₂ (algebraMap _ HH) (u y) μ = algebraMap _ HH t := by
  classical
  choose t ht hTt using fun m : Fin (d + 1) →₀ ℕ =>
    moment_mem_adjoinOmittedVarField hK D' u M x a h (MvPolynomial.monomial m (1 : K))
  refine ⟨∑ m ∈ μ.support, μ.coeff m * t m, sum_mem fun m _ => mul_mem (hμ m) (ht m), ?_⟩
  rw [map_sum]
  simp only [map_mul, ← hTt]
  conv_lhs => rw [μ.as_sum]
  simp only [weightedPointMoment, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial, Finset.mul_sum,
    map_one, one_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun y _ => ?_
  ring

end
