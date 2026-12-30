import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.Statements

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace WeilPairingBilinear₂

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω) (n : ℕ)

structure Bil : Prop where
  add : ∀ A A' B, A ∈ T.TorsionPreimageSubgroup n → A' ∈ T.TorsionPreimageSubgroup n → B ∈ T.TorsionPreimageSubgroup n →
      T.ee n (A + A') B = T.ee n A B * T.ee n A' B ∧ T.ee n B (A + A') = T.ee n B A * T.ee n B A'
  lam : ∀ A B, A ∈ T.TorsionPreimageSubgroup n → B ∈ T.Λ → T.ee n A B = 1 ∧ T.ee n B A = 1

variable {T n}

theorem lam_le {y : T.M} (hy : y ∈ T.Λ) : y ∈ T.TorsionPreimageSubgroup n := by
  show n • y ∈ T.Λ
  exact T.Λ.nsmul_mem hy n

theorem nsmul_mem {A : T.M} (hA : A ∈ T.TorsionPreimageSubgroup n) (m : ℕ) : m • A ∈ T.TorsionPreimageSubgroup n := (T.TorsionPreimageSubgroup n).nsmul_mem hA m

theorem weilPairing_nsmul_left (hB : Bil T n) {A B : T.M} (hA : A ∈ T.TorsionPreimageSubgroup n) (hB' : B ∈ T.TorsionPreimageSubgroup n) (m : ℕ) :
    T.ee n (m • A) B = T.ee n A B ^ m := by
  induction m with
  | zero => simpa using (hB.lam B 0 hB' T.Λ.zero_mem).2
  | succ m ih => rw [succ_nsmul, (hB.add _ _ _ (nsmul_mem hA m) hA hB').1, ih, pow_succ]

theorem weilPairing_nsmul_right (hB : Bil T n) {A B : T.M} (hA : A ∈ T.TorsionPreimageSubgroup n) (hB' : B ∈ T.TorsionPreimageSubgroup n) (m : ℕ) :
    T.ee n A (m • B) = T.ee n A B ^ m := by
  induction m with
  | zero => simpa using (hB.lam A 0 hA T.Λ.zero_mem).1
  | succ m ih => rw [succ_nsmul, (hB.add _ _ _ (nsmul_mem hB' m) hB' hA).2, ih, pow_succ]

theorem weilPairing_congr (hB : Bil T n) {A A' B B' : T.M} (hA : A ∈ T.TorsionPreimageSubgroup n) (hBm : B ∈ T.TorsionPreimageSubgroup n)
    (hA' : A' - A ∈ T.Λ) (hB' : B' - B ∈ T.Λ) : T.ee n A' B' = T.ee n A B := by
  have e1 : A' = A + (A' - A) := by abel
  have e2 : B' = B + (B' - B) := by abel
  have hA2 : A + (A' - A) ∈ T.TorsionPreimageSubgroup n := (T.TorsionPreimageSubgroup n).add_mem hA (lam_le hA')
  rw [e1, e2, (hB.add _ _ _ hA (lam_le hA') ((T.TorsionPreimageSubgroup n).add_mem hBm (lam_le hB'))).1,
    (hB.lam _ _ ((T.TorsionPreimageSubgroup n).add_mem hBm (lam_le hB')) hA').2, mul_one,
    (hB.add _ _ _ hBm (lam_le hB') hA).2, (hB.lam _ _ hA hB').1, mul_one]

theorem weilPairing_sum_left (hB : Bil T n) {ι : Type} (s : Finset ι) (A : ι → T.M) (hA : ∀ i, A i ∈ T.TorsionPreimageSubgroup n)
    {B : T.M} (hBm : B ∈ T.TorsionPreimageSubgroup n) : T.ee n (∑ i ∈ s, A i) B = ∏ i ∈ s, T.ee n (A i) B := by
  induction s using Finset.induction_on with
  | empty => simpa using (hB.lam B 0 hBm T.Λ.zero_mem).2
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha,
      (hB.add _ _ _ (hA a) ((T.TorsionPreimageSubgroup n).sum_mem fun i _ => hA i) hBm).1, ih]

theorem weilPairing_sum_right (hB : Bil T n) {ι : Type} (s : Finset ι) (B : ι → T.M) (hBm : ∀ i, B i ∈ T.TorsionPreimageSubgroup n)
    {A : T.M} (hA : A ∈ T.TorsionPreimageSubgroup n) : T.ee n A (∑ i ∈ s, B i) = ∏ i ∈ s, T.ee n A (B i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (hB.lam A 0 hA T.Λ.zero_mem).1
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha,
      (hB.add _ _ _ (hBm a) ((T.TorsionPreimageSubgroup n).sum_mem fun i _ => hBm i) hA).2, ih]

theorem weilPairing_sum_nsmul_sum_nsmul (hB : Bil T n) {ι : Type} [Fintype ι] (A B : ι → T.M) (hA : ∀ i, A i ∈ T.TorsionPreimageSubgroup n)
    (hBm : ∀ i, B i ∈ T.TorsionPreimageSubgroup n) (a b : ι → ℕ) :
    T.ee n (∑ i, a i • A i) (∑ i', b i' • B i') = ∏ i, ∏ i', T.ee n (A i) (B i') ^ (a i * b i') := by
  rw [weilPairing_sum_left hB _ _ (fun i => nsmul_mem (hA i) _) ((T.TorsionPreimageSubgroup n).sum_mem fun i _ => nsmul_mem (hBm i) _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [weilPairing_nsmul_left hB (hA i) ((T.TorsionPreimageSubgroup n).sum_mem fun i _ => nsmul_mem (hBm i) _),
    weilPairing_sum_right hB _ _ (fun i => nsmul_mem (hBm i) _) (hA i), ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i' _ => ?_
  rw [weilPairing_nsmul_right hB (hA i) (hBm i'), ← pow_mul, mul_comm (b i')]

end WeilPairingBilinear₂
end G
end PadicSections
