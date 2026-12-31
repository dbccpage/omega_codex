import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.GenericLine.ContinuousRoots

noncomputable section

namespace NonPolarizableAndCovers

open scoped Classical
open Polynomial

section IntD

variable {R S : Type*} [CommRing R] [CommRing S] (ψ : R →+* S)

theorem isIntegralElem_of_monic_root {k : ℕ} (c : Fin k → S) (hc : ∀ i, ψ.IsIntegralElem (c i)) (g : S)
    (hg : g ^ k + ∑ i : Fin k, c i * g ^ (i : ℕ) = 0) : ψ.IsIntegralElem g := by
  letI : Algebra R S := ψ.toAlgebra
  let B := integralClosure R S
  have hB : IsIntegral B g := by
    refine ⟨MonicOfCoeffs₂ (fun i => (⟨c i, hc i⟩ : B)), monicOfCoeffs_monic _, ?_⟩
    rw [← aeval_def, MonicOfCoeffs₂, map_add, map_pow, aeval_X, map_sum]
    simp only [map_mul, aeval_C, map_pow, aeval_X]
    exact hg
  exact isIntegral_trans (A := B) g hB

def A5IntD (Dv f : S) : Prop := ∃ N : ℕ, ψ.IsIntegralElem (Dv ^ N * f)

variable {ψ}

theorem isIntegralElem_pow {x : S} (hx : ψ.IsIntegralElem x) (k : ℕ) : ψ.IsIntegralElem (x ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact RingHom.isIntegralElem_one _
  | succ k ih => rw [pow_succ]; exact RingHom.IsIntegralElem.mul _ ih hx

theorem A5IntD.of_int {Dv f : S} (hf : ψ.IsIntegralElem f) : A5IntD ψ Dv f := ⟨0, by rw [pow_zero, one_mul]; exact hf⟩

theorem A5IntD.add {Dv f g : S} (hD : ψ.IsIntegralElem Dv) (hf : A5IntD ψ Dv f) (hg : A5IntD ψ Dv g) :
    A5IntD ψ Dv (f + g) := by
  obtain ⟨N, hN⟩ := hf
  obtain ⟨M, hM⟩ := hg
  refine ⟨N + M, ?_⟩
  have : Dv ^ (N + M) * (f + g) = Dv ^ M * (Dv ^ N * f) + Dv ^ N * (Dv ^ M * g) := by ring
  rw [this]
  exact RingHom.IsIntegralElem.add _ (RingHom.IsIntegralElem.mul _ (isIntegralElem_pow hD _) hN)
    (RingHom.IsIntegralElem.mul _ (isIntegralElem_pow hD _) hM)

theorem A5IntD.mul {Dv f g : S} (hf : A5IntD ψ Dv f) (hg : A5IntD ψ Dv g) : A5IntD ψ Dv (f * g) := by
  obtain ⟨N, hN⟩ := hf
  obtain ⟨M, hM⟩ := hg
  refine ⟨N + M, ?_⟩
  have : Dv ^ (N + M) * (f * g) = (Dv ^ N * f) * (Dv ^ M * g) := by ring
  rw [this]; exact RingHom.IsIntegralElem.mul _ hN hM

theorem A5IntD.pow {Dv f : S} (hf : A5IntD ψ Dv f) (k : ℕ) : A5IntD ψ Dv (f ^ k) := by
  induction k with
  | zero => exact A5IntD.of_int (by rw [pow_zero]; exact RingHom.isIntegralElem_one _)
  | succ k ih => rw [pow_succ]; exact ih.mul hf

theorem A5IntD.sum {Dv : S} (hD : ψ.IsIntegralElem Dv) {ι : Type*} (s : Finset ι) (f : ι → S)
    (hf : ∀ i ∈ s, A5IntD ψ Dv (f i)) : A5IntD ψ Dv (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => exact A5IntD.of_int (by rw [Finset.sum_empty]; exact RingHom.isIntegralElem_zero _)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add hD (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem A5IntD.mono {Dv f : S} (hD : ψ.IsIntegralElem Dv) {N : ℕ} (hN : ψ.IsIntegralElem (Dv ^ N * f))
    (M : ℕ) (hM : N ≤ M) : ψ.IsIntegralElem (Dv ^ M * f) := by
  have : Dv ^ M * f = Dv ^ (M - N) * (Dv ^ N * f) := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hM]
  rw [this]; exact RingHom.IsIntegralElem.mul _ (isIntegralElem_pow hD _) hN

theorem A5IntD.root {Dv : S} (hD : ψ.IsIntegralElem Dv) {k : ℕ} (c : Fin k → S) (hc : ∀ i, A5IntD ψ Dv (c i))
    (g : S) (hg : g ^ k + ∑ i : Fin k, c i * g ^ (i : ℕ) = 0) : A5IntD ψ Dv g := by
  choose Nc hNc using hc
  set N := ∑ i, Nc i
  have hle : ∀ i, Nc i ≤ N := fun i => Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  refine ⟨N, isIntegralElem_of_monic_root ψ (fun i => Dv ^ (N * (k - 1 - (i : ℕ))) * (Dv ^ N * c i)) (fun i =>
    RingHom.IsIntegralElem.mul _ (isIntegralElem_pow hD _) (A5IntD.mono hD (hNc i) N (hle i))) _ ?_⟩
  have key : ∀ i : Fin k, Dv ^ (N * (k - 1 - (i : ℕ))) * (Dv ^ N * c i) * (Dv ^ N * g) ^ (i : ℕ) =
      Dv ^ (N * k) * (c i * g ^ (i : ℕ)) := by
    intro i
    have hi := i.2
    have : N * k = N * (k - 1 - (i : ℕ)) + N + N * (i : ℕ) := by
      rw [← Nat.mul_succ, ← Nat.mul_add]; congr 1; omega
    rw [this, pow_add, pow_add, mul_pow, ← pow_mul]; ring
  rw [Finset.sum_congr rfl (fun i _ => key i), ← Finset.mul_sum, mul_pow, ← pow_mul, mul_comm N k, ← mul_add, hg,
    mul_zero]

end IntD

end NonPolarizableAndCovers

end
