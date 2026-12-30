import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicGroups.TransversalSums.AugmentationProduct

noncomputable section

open Classical

namespace PadicSections.G.OperatorInductionStep

open PadicSections.G.PeriodicSumBox PadicSections.G.PadicShearMap PadicSections.G.TransversalBoxEmbedding PadicSections.G.TransversalSumDivisible PadicSections.G.DivisibilityFromNorm PadicSections.G.CommutingOperators

variable {l : ℕ} [Fact l.Prime] {r : ℕ}

theorem th_cons {Y : Type} [AddCommGroup Y] [Module ℤ_[l] Y]
    (α : Multiplicative (Fin r → ℤ_[l]) →* Module.End ℤ_[l] Y)
    (t : Multiplicative (Fin r → ℤ_[l])) (L : List (Multiplicative (Fin r → ℤ_[l]))) (y : Y) :
    th α (t :: L) y = α t (th α L y) - th α L y := by
  simp [th, Module.End.mul_apply]

theorem step (Y Z : ℕ → Type) [∀ m, AddCommGroup (Y m)] [∀ m, Module ℤ_[l] (Y m)]
    [∀ m, AddCommGroup (Z m)] [∀ m, Module ℤ_[l] (Z m)]
    (α : ∀ m, Multiplicative (Fin r → ℤ_[l]) →* Module.End ℤ_[l] (Y m))
    (β : ∀ m, Multiplicative (Fin r → ℤ_[l]) →* Module.End ℤ_[l] (Z m))
    (ν : ∀ m, Y m →ₗ[ℤ_[l]] Z m) (py : ∀ m M, Y M →ₗ[ℤ_[l]] Y m) (pz : ∀ m M, Z M →ₗ[ℤ_[l]] Z m)
    (uz : ∀ m M, Z m →ₗ[ℤ_[l]] Z M) (e : ∀ m, Z m →ₗ[ℤ_[l]] Z m →ₗ[ℤ_[l]] ℤ_[l])
    (W' : ∀ m, Submodule ℤ_[l] (Y m)) (W : ∀ m, Submodule ℤ_[l] (Z m))
    (hν : ∀ m γ, (ν m).comp (α m γ) = (β m γ).comp (ν m))
    (hpy : ∀ m M, m ≤ M → ∀ γ, (py m M).comp (α M γ) = (α m γ).comp (py m M))
    (hνp : ∀ m M, m ≤ M → (ν m).comp (py m M) = (pz m M).comp (ν M))
    (htr : ∀ m M, m ≤ M → ∀ ℋ : Finset (Multiplicative (Fin r → ℤ_[l])),
      (∀ h ∈ ℋ, ∃ γ₀ : Multiplicative (Fin r → ℤ_[l]), h = γ₀ ^ l ^ m) →
      (∀ γ, (∃ γ₀ : Multiplicative (Fin r → ℤ_[l]), γ = γ₀ ^ l ^ m) →
        ∃! h, h ∈ ℋ ∧ ∃ γ₁ : Multiplicative (Fin r → ℤ_[l]), h⁻¹ * γ = γ₁ ^ l ^ M) →
      ∀ z, uz m M (pz m M z) = ∑ h ∈ ℋ, β M h z)
    (hinv : ∀ m γ z w, e m (β m γ z) (β m γ w) = e m z w)
    (hadj : ∀ m M, m ≤ M → ∀ z w, e m (pz m M z) w = e M z (uz m M w))
    (hW' : ∀ m γ y, α m γ y - y ∈ W' m)
    (hW'l : ∀ m M, m ≤ M → W' m ≤ (W' M).map (py m M))
    (hWl : ∀ m M, m ≤ M → W m ≤ (W M).map (pz m M))
    (t : Multiplicative (Fin r → ℤ_[l])) (ht : t ≠ 1) (L : List (Multiplicative (Fin r → ℤ_[l])))
    (hQ : ∀ M, ∀ w' ∈ W' M, ∀ w ∈ W M, e M (ν M (th (α M) (t :: L) w')) w = 0) :
    ∀ m, ∀ w' ∈ W' m, ∀ w ∈ W m, e m (ν m (th (α m) L w')) w = 0 := by
  intro m w' hw' w hw
  have ht0 : Multiplicative.toAdd t ≠ 0 := fun h0 => ht (by rw [← ofAdd_toAdd t, h0, ofAdd_zero])
  obtain ⟨v, u, i, hu, htu⟩ := exists_dir _ ht0
  obtain ⟨ui, hui⟩ : ∃ ui, u i * ui = 1 := ⟨_, hu.mul_val_inv⟩
  refine padicInt_eq_zero_of_forall_pow_dvd₇ _ fun k => ?_
  obtain ⟨M, hMdef⟩ : ∃ M, M = m + v + k := ⟨_, rfl⟩
  have hmM : m ≤ M := by omega
  obtain ⟨w₁, hw₁, hpw₁⟩ := Submodule.mem_map.mp (hW'l m M hmM hw')
  obtain ⟨w₂, hw₂, hpw₂⟩ := Submodule.mem_map.mp (hWl m M hmM hw)
  let f : Multiplicative (Fin r → ℤ_[l]) → ℤ_[l] := fun γ =>
    e M (ν M (th (α M) L (α M γ w₁))) w₂
  have hf : ∀ γ, f (t * γ) = f γ := by
    intro γ
    have hmem : α M γ w₁ ∈ W' M := by
      have h1 := (W' M).add_mem (hW' M γ w₁) hw₁
      rwa [sub_add_cancel] at h1
    have h0 := hQ M _ hmem w₂ hw₂
    have h2 : th (α M) L (α M t (α M γ w₁)) =
        th (α M) (t :: L) (α M γ w₁) + th (α M) L (α M γ w₁) := by
      rw [← th_comm (α M) L t, th_cons]; abel
    simp only [f]
    rw [map_mul, Module.End.mul_apply, h2, map_add, map_add, LinearMap.add_apply, h0, zero_add]
  have hf' : ∀ γ, f (t⁻¹ * γ) = f γ := fun γ => by rw [← hf, mul_inv_cancel_left]
  have hfn : ∀ n : ℕ, ∀ γ, f (t⁻¹ ^ n * γ) = f γ := by
    intro n
    induction n with
    | zero => intro γ; simp
    | succ n ih => intro γ; rw [pow_succ', mul_assoc, hf', ih]
  have hs : Multiplicative.ofAdd ((l : ℤ_[l]) ^ m • (l : ℤ_[l]) ^ v • u) = t ^ l ^ m := by
    rw [← ofAdd_toAdd t]
    exact (pow_iff _ _ _).mpr (by rw [toAdd_ofAdd, htu])
  have hg : ∀ x, f ((x * Multiplicative.ofAdd ((l : ℤ_[l]) ^ m • (l : ℤ_[l]) ^ v • u))⁻¹) =
      f x⁻¹ := by
    intro x
    rw [hs, mul_inv_rev, ← inv_pow, hfn]
  have hterm : ∀ h, e M (ν M (th (α M) L w₁)) (β M h w₂) = f h⁻¹ := by
    intro h
    rw [← hinv M h⁻¹]
    have h4 : β M h⁻¹ (β M h w₂) = w₂ := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    rw [h4]
    have h5 := LinearMap.congr_fun (hν M h⁻¹) (th (α M) L w₁)
    simp only [LinearMap.comp_apply] at h5
    rw [← h5, th_comm]
  have hsum : e m (ν m (th (α m) L w')) w = ∑ h ∈ tr m M u i, f h⁻¹ := by
    rw [← hpw₁, ← hpw₂, ← map_augmentationProduct (α M) (α m) (py m M) (hpy m M hmM) L w₁]
    have h3 := LinearMap.congr_fun (hνp m M hmM) (th (α M) L w₁)
    simp only [LinearMap.comp_apply] at h3
    rw [h3, hadj m M hmM, htr m M hmM (tr m M u i) (tr_pow u i) (tr_prop u i ui hui hmM), map_sum]
    exact Finset.sum_congr rfl fun h _ => hterm h
  obtain ⟨S, hS⟩ := tr_sum u i ui hui hmM v (by omega) (fun h => f h⁻¹) hg
  refine ⟨S, ?_⟩
  rw [hsum, hS, nsmul_eq_mul, Nat.cast_pow, show M - m - v = k by omega]

end PadicSections.G.OperatorInductionStep
