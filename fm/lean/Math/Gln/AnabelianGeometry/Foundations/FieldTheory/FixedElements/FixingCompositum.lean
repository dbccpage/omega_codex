import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part11

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem fixes_sup_fieldOfDefinition (hPs : ThetaFunctionFourthStatement) (hS0b : S0b) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (hL : IsAlgClosedFiniteTrdeg (k0 K k Ω)) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (a : T.M) (σ : Ω ≃ₐ[K] Ω)
    (hσ : ∀ c ∈ SectionRatioField₂ (k0 K k Ω) T a, σ c = c) : ∀ z ∈ k0 K k Ω ⊔ T.fl a, σ z = z := by
  set L := k0 K k Ω
  have hLQ : L ≤ SectionRatioField₂ L T a := fun c hc => IntermediateField.subset_adjoin K _ (Or.inl hc)
  have hσL : ∀ c ∈ L, σ c = c := fun c hc => hσ c (hLQ hc)
  obtain ⟨m, hm, hpm⟩ : ∃ m ∈ ({2, 3} : Finset ℕ), ¬ p ∣ m := by
    by_cases h2 : p = 2
    · refine ⟨3, by simp, ?_⟩
      subst h2; omega
    · refine ⟨2, by simp, fun hd => h2 ?_⟩
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hd
  have hm2 : 2 ≤ m ^ 2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> norm_num
  obtain ⟨N, ψ, hψ, hnz, hsep⟩ := hPs p K k Ω hp hU h T hT m hm hpm
  obtain ⟨j, hj⟩ := hnz a
  have hrg : ∀ i, T.IsRationalPeriodicFunction L (ψ j) (ψ i / ψ j) := fun i =>
    (hS0b p K k Ω hp hU h T hT L hL (m ^ 2) 0 (ψ i) hm2 (fun τ _ => smul_zero τ) (hψ i)).2.2.2 (ψ j) (hψ j)
  have hq : ∀ i, ψ i a / ψ j a ∈ SectionRatioField₂ L T a := fun i =>
    IntermediateField.subset_adjoin K _ (Or.inr ⟨m ^ 2, 0, ψ i, ψ j, hm2, fun τ _ => smul_zero τ, hψ i, hψ j, hj, rfl⟩)
  have key : ∀ i, ψ i (σ • a) / ψ j (σ • a) = ψ i a / ψ j a := by
    intro i
    have := ((hrg i).1 a hj).2.2 σ hσL
    simp only [Pi.div_apply] at this
    rw [this, hσ _ (hq i)]
  have hj' : ψ j (σ • a) ≠ 0 := by
    intro h0
    have := key j
    rw [h0, div_zero, div_self hj] at this
    exact zero_ne_one this
  have hlin : ∀ i, ψ i (σ • a) = (ψ j (σ • a) / ψ j a) * ψ i a := by
    intro i
    have := key i
    field_simp at this ⊢
    linear_combination this
  have hΛ := hsep a (σ • a) _ hlin
  have hfl : ∀ z ∈ T.fl a, σ z = z := hT.o5f a σ hΛ
  intro z hz
  let F : IntermediateField K Ω :=
    { carrier := {x | σ x = x}
      mul_mem' := fun {x y} (hx : σ x = x) (hy : σ y = y) => show σ (x * y) = x * y by rw [map_mul, hx, hy]
      one_mem' := show σ 1 = 1 from map_one σ
      add_mem' := fun {x y} (hx : σ x = x) (hy : σ y = y) => show σ (x + y) = x + y by rw [map_add, hx, hy]
      zero_mem' := show σ 0 = 0 from map_zero σ
      algebraMap_mem' := fun c => show σ (algebraMap K Ω c) = algebraMap K Ω c from σ.commutes c
      inv_mem' := fun x (hx : σ x = x) => show σ x⁻¹ = x⁻¹ by rw [map_inv₀, hx] }
  have hle : L ⊔ T.fl a ≤ F := sup_le (fun c hc => hσL c hc) (fun c hc => hfl c hc)
  exact hle hz

end PadicSections.G.Mv
