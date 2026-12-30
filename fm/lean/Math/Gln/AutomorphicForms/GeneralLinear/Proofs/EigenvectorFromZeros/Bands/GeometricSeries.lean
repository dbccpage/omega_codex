import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Bands.PeriodicSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BandIntegrals

theorem split (f : ℤ → ℂ) (hf : HasSum f 0) (q : ℕ) :
    Summable (fun n : ℕ => f n) ∧ Summable (fun n : ℕ => f (-((n : ℤ) + (q + 1 : ℕ)))) ∧
    (∑' n : ℕ, f n) + ((∑ r ∈ Finset.range q, f (-((r : ℤ) + 1))) + ∑' n : ℕ, f (-((n : ℤ) + (q + 1 : ℕ)))) = 0 := by
  have sA : Summable fun n : ℕ => f n := hf.summable.comp_injective Nat.cast_injective
  have sB : Summable fun n : ℕ => f (-((n : ℤ) + 1)) :=
    hf.summable.comp_injective (i := fun n : ℕ => -((n : ℤ) + 1)) fun a b h => by simpa using h
  have sD : Summable fun n : ℕ => f (-((n : ℤ) + (q + 1 : ℕ))) :=
    hf.summable.comp_injective (i := fun n : ℕ => -((n : ℤ) + (q + 1 : ℕ))) fun a b h => by simpa using h
  refine ⟨sA, sD, ?_⟩
  have h1 := tsum_of_nat_of_neg_add_one (f := f) sA sB
  rw [hf.tsum_eq] at h1
  have h2 := sB.sum_add_tsum_nat_add q
  have e : ∀ i : ℕ, -(((i + q : ℕ) : ℤ) + 1) = -((i : ℤ) + (q + 1 : ℕ)) := fun i => by push_cast; ring
  simp only [e] at h2
  rw [h2]; exact h1.symm

theorem exists_hasSum_nonneg_and_neg_part {ι : Type} [Fintype ι] (q : ℕ) (c : ι → ℂ) (f : ι → ℤ → ℂ) (hs : ∀ j, HasSum (f j) 0)
    (hr : ∀ r : ℕ, r < q → ∑ j, c j * f j (-((r : ℤ) + 1)) = 0) :
    ∃ T : ℂ, HasSum (fun n : ℕ => ∑ j, c j * f j n) T ∧
      HasSum (fun n : ℕ => -∑ j, c j * f j (-((n : ℤ) + (q + 1 : ℕ)))) T := by
  have mid : ∑ j, c j * ∑ r ∈ Finset.range q, f j (-((r : ℤ) + 1)) = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun r hr' => hr r (Finset.mem_range.1 hr')
  have HA := hasSum_sum (s := Finset.univ) fun j _ => (split (f j) (hs j) q).1.hasSum.mul_left (c j)
  have HD := (hasSum_sum (s := Finset.univ) fun j _ => (split (f j) (hs j) q).2.1.hasSum.mul_left (c j)).neg
  have tot : ∑ j, c j * (∑' n : ℕ, f j n) = -∑ j, c j * ∑' n : ℕ, f j (-((n : ℤ) + (q + 1 : ℕ))) := by
    have : ∑ j, c j * ((∑' n : ℕ, f j n) + ((∑ r ∈ Finset.range q, f j (-((r : ℤ) + 1))) +
      ∑' n : ℕ, f j (-((n : ℤ) + (q + 1 : ℕ))))) = 0 := by
      simp only [fun j => (split (f j) (hs j) q).2.2, mul_zero, Finset.sum_const_zero]
    simp only [mul_add, Finset.sum_add_distrib, mid, zero_add] at this
    exact eq_neg_of_add_eq_zero_left this
  exact ⟨_, HA, tot ▸ HD⟩

theorem zp (g : ℂ) (r : ℕ) (k : ℤ) (h : k = -(r : ℤ)) : g ^ k = g⁻¹ ^ r := by
  rw [h, _root_.zpow_neg, zpow_natCast, inv_pow]

theorem alg {ι : Type} [Fintype ι] (q : ℕ) (c γ : ι → ℂ) (I : ℤ → ℂ)
    (hs : ∀ j, HasSum (fun n : ℤ => γ j ^ n * I n) 0)
    (hr : ∀ r : ℕ, 0 < r → r < q + 1 → ∑ j, c j * (γ j)⁻¹ ^ r = 0) :
    ∃ T : ℂ, HasSum (fun n : ℕ => (∑ j, c j * γ j ^ n) * I n) T ∧
      HasSum (fun n : ℕ => (-∑ j, c j * (γ j)⁻¹ ^ (n + (q + 1))) * I (-((n : ℤ) + (q + 1 : ℕ)))) T := by
  obtain ⟨T, h1, h2⟩ := exists_hasSum_nonneg_and_neg_part q c (fun j n => γ j ^ n * I n) hs (fun r hq => by
    have := hr (r + 1) r.succ_pos (by omega)
    simp only [fun j => zp (γ j) (r + 1) (-((r : ℤ) + 1)) (by push_cast; rfl), ← mul_assoc, ← Finset.sum_mul, this, zero_mul])
  refine ⟨T, ?_, ?_⟩
  · simpa only [zpow_natCast, ← mul_assoc, ← Finset.sum_mul] using h1
  · simpa only [fun (j : ι) (n : ℕ) => zp (γ j) (n + (q + 1)) (-((n : ℤ) + (q + 1 : ℕ))) (by push_cast; rfl),
      ← mul_assoc, ← Finset.sum_mul, ← neg_mul] using h2

end GeneralLinearForms.Proofs₂.BandIntegrals
