import Mathlib
set_option autoImplicit false
open MvPowerSeries
noncomputable section
namespace ArtinGaloisProofs.AdicCompleteApproximation

theorem haus_eq {B : Type} [CommRing B] (I : Ideal B) [IsHausdorff I B] {x y : B}
    (h : ∀ j : ℕ, x - y ∈ I ^ j) : x = y := by
  rw [← sub_eq_zero]
  apply IsHausdorff.haus' (I := I) (x - y)
  intro n
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  exact h n

theorem isAdicComplete_of_finite (R M : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] : IsAdicComplete (IsLocalRing.maximalIdeal R) M := by
  rw [← AdicCompletion.of_bijective_iff]
  refine ⟨AdicCompletion.of_injective_iff.mpr inferInstance, fun y => ?_⟩
  obtain ⟨t, rfl⟩ :=
    AdicCompletion.ofTensorProduct_surjective_of_finite (IsLocalRing.maximalIdeal R) M y
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul r m =>
    obtain ⟨a, rfl⟩ := AdicCompletion.of_surjective (IsLocalRing.maximalIdeal R) R r
    refine ⟨a • m, ?_⟩
    have e : AdicCompletion.of (IsLocalRing.maximalIdeal R) R a =
        algebraMap R (AdicCompletion (IsLocalRing.maximalIdeal R) R) a := by
      rw [AdicCompletion.algebraMap_apply]; rfl
    rw [AdicCompletion.ofTensorProduct_tmul, e, algebraMap_smul, map_smul]
  | add s t hs ht =>
    obtain ⟨u, hu⟩ := hs
    obtain ⟨v, hv⟩ := ht
    exact ⟨u + v, by rw [map_add, hu, hv, map_add]⟩

variable {ι A : Type} [Finite ι] [CommRing A]

def Approx {B : Type} [CommRing B] (ψ : MvPolynomial ι A →+* B) (I : Ideal B)
    (G : MvPowerSeries ι A →+* B) : Prop :=
  ∀ j : ℕ, ∃ K : ℕ, Ideal.map ψ (MvPolynomial.idealOfVars ι A ^ K) ≤ I ^ j ∧
    ∀ f : MvPowerSeries ι A, G f - ψ (truncTotal K f) ∈ I ^ j

theorem exists_approx {B : Type} [CommRing B] (I : Ideal B) [IsAdicComplete I B]
    (ψ : MvPolynomial ι A →+* B) (k : ℕ)
    (hk : Ideal.map ψ (MvPolynomial.idealOfVars ι A) ^ k ≤ I) :
    ∃ G : MvPowerSeries ι A →+* B, Approx ψ I G := by
  have hle : ∀ j, Ideal.map ψ (MvPolynomial.idealOfVars ι A ^ (k * j)) ≤ I ^ j := by
    intro j
    rw [Ideal.map_pow, pow_mul]
    exact Ideal.pow_right_mono hk j
  let f : (j : ℕ) → MvPowerSeries ι A →+* B ⧸ I ^ j := fun j =>
    (Ideal.Quotient.lift (MvPolynomial.idealOfVars ι A ^ (k * j))
      ((Ideal.Quotient.mk (I ^ j)).comp ψ) (fun a ha => by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        exact hle j (Ideal.mem_map_of_mem ψ ha))).comp
      (truncTotalAlgHom ι A (k * j)).toRingHom
  have hf_apply : ∀ j x, f j x = Ideal.Quotient.mk (I ^ j) (ψ (truncTotal (k * j) x)) := by
    intro j x; rfl
  have hf : ∀ {m n : ℕ} (hmn : m ≤ n), (Ideal.Quotient.factorPow I hmn).comp (f n) = f m := by
    intro m n hmn
    refine RingHom.ext fun x => ?_
    rw [RingHom.comp_apply, hf_apply, hf_apply, Ideal.Quotient.factor_mk, Ideal.Quotient.eq,
      ← map_sub]
    exact hle m (Ideal.mem_map_of_mem ψ (truncTotal_sub_truncTotal_mem_pow_idealOfVars
      (Nat.mul_le_mul_left k hmn) le_rfl x))
  refine ⟨IsAdicComplete.liftRingHom I f hf, fun j => ⟨k * j, hle j, fun x => ?_⟩⟩
  have := IsAdicComplete.mk_liftRingHom I f hf j x
  rw [hf_apply] at this
  exact Ideal.Quotient.eq.mp this

theorem approx_unique {B : Type} [CommRing B] (I : Ideal B) [IsHausdorff I B]
    (ψ : MvPolynomial ι A →+* B) {G G' : MvPowerSeries ι A →+* B}
    (hG : Approx ψ I G) (hG' : Approx ψ I G') : G = G' := by
  refine RingHom.ext fun x => haus_eq I fun j => ?_
  obtain ⟨K₁, h₁, e₁⟩ := hG j
  obtain ⟨K₂, h₂, e₂⟩ := hG' j
  have hd : truncTotal K₁ x - truncTotal K₂ x ∈ MvPolynomial.idealOfVars ι A ^ min K₁ K₂ :=
    truncTotal_sub_truncTotal_mem_pow_idealOfVars (min_le_left _ _) (min_le_right _ _) x
  have hm : Ideal.map ψ (MvPolynomial.idealOfVars ι A ^ min K₁ K₂) ≤ I ^ j := by
    rcases le_total K₁ K₂ with h | h
    · rw [min_eq_left h]; exact h₁
    · rw [min_eq_right h]; exact h₂
  have h3 := hm (Ideal.mem_map_of_mem ψ hd)
  have e : G x - G' x = (G x - ψ (truncTotal K₁ x)) - (G' x - ψ (truncTotal K₂ x)) +
      ψ (truncTotal K₁ x - truncTotal K₂ x) := by
    rw [map_sub]; ring
  rw [e]
  exact Ideal.add_mem _ (Ideal.sub_mem _ (e₁ x) (e₂ x)) h3

theorem approx_coe {B : Type} [CommRing B] (I : Ideal B) [IsHausdorff I B]
    (ψ : MvPolynomial ι A →+* B) {G : MvPowerSeries ι A →+* B}
    (hG : Approx ψ I G) (P : MvPolynomial ι A) : G (P : MvPowerSeries ι A) = ψ P := by
  refine haus_eq I fun j => ?_
  obtain ⟨K, h₁, e₁⟩ := hG j
  have hd : truncTotal K (P : MvPowerSeries ι A) - P ∈ MvPolynomial.idealOfVars ι A ^ K := by
    rw [MvPolynomial.mem_pow_idealOfVars_iff']
    intro x hx
    rw [MvPolynomial.coeff_sub, coeff_truncTotal _ hx, MvPolynomial.coeff_coe, sub_self]
  have e : G P - ψ P = (G P - ψ (truncTotal K (P : MvPowerSeries ι A))) +
      ψ (truncTotal K (P : MvPowerSeries ι A) - P) := by
    rw [map_sub]; ring
  rw [e]
  exact Ideal.add_mem _ (e₁ _) (h₁ (Ideal.mem_map_of_mem ψ hd))

theorem approx_comp {B B' : Type} [CommRing B] [CommRing B'] (I : Ideal B) (I' : Ideal B')
    (ψ : MvPolynomial ι A →+* B) {G : MvPowerSeries ι A →+* B} (hG : Approx ψ I G)
    (χ : B →+* B') (hχ : Ideal.map χ I ≤ I') : Approx (χ.comp ψ) I' (χ.comp G) := by
  intro j
  obtain ⟨K, h₁, e₁⟩ := hG j
  have hj : Ideal.map χ (I ^ j) ≤ I' ^ j := by
    rw [Ideal.map_pow]; exact Ideal.pow_right_mono hχ j
  refine ⟨K, ?_, fun f => ?_⟩
  · rw [← Ideal.map_map]; exact (Ideal.map_mono h₁).trans hj
  · have := hj (Ideal.mem_map_of_mem χ (e₁ f))
    simpa [map_sub] using this

end ArtinGaloisProofs.AdicCompleteApproximation
