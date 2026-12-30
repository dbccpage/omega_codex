import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic

namespace AbsoluteGrothendieck.DepthThreeToAllJets.KoszulHomologyDirections
variable {R M ι : Type} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι] (D : ι → R)

def koszulExactDegreeZero (A B : Submodule R M) : Prop := ∀ m ∈ A, ∃ n : ι → M, (∀ r, n r ∈ B) ∧ m = ∑ r, D r • n r
def koszulExactDegreeOne (A B : Submodule R M) : Prop := ∀ m : ι → M, (∀ r, m r ∈ A) → ∑ r, D r • m r = 0 →
  ∃ φ : ι → ι → M, (∀ r s, φ r s ∈ B ∧ φ s r = -φ r s) ∧ ∀ r, m r = ∑ s, D s • φ r s
def koszulExactDegreeTwo (A B : Submodule R M) : Prop := ∀ φ : ι → ι → M, (∀ r s, φ r s ∈ A ∧ φ s r = -φ r s) →
  (∀ r, ∑ s, D s • φ r s = 0) → ∃ ψ : ι → ι → ι → M,
    (∀ r s t, ψ r s t ∈ B ∧ ψ s r t = -ψ r s t ∧ ψ r t s = -ψ r s t) ∧ ∀ r s, φ r s = ∑ t, D t • ψ r s t
def actsInIdealAndMapsOnto (X : R) (A B : Submodule R M) : Prop :=
  (∃ a : ι → R, ∀ m ∈ B, X • m = ∑ r, D r • a r • m) ∧ ∀ m ∈ A, ∃ n ∈ B, X • n = m
def smulKernelPart (X : R) (A : Submodule R M) : Submodule R M where
  carrier := {m | m ∈ A ∧ X • m = 0}
  add_mem' := fun h h' => ⟨A.add_mem h.1 h'.1, by rw [smul_add, h.2, h'.2, add_zero]⟩
  zero_mem' := ⟨A.zero_mem, smul_zero _⟩
  smul_mem' := fun c _ h => ⟨A.smul_mem c h.1, by rw [smul_comm, h.2, smul_zero]⟩

variable {D} {X : R} {A B : Submodule R M}

theorem koszulExactDegreeZero_of_actsInIdealAndMapsOnto (h : actsInIdealAndMapsOnto D X A B) : koszulExactDegreeZero D A B := by
  obtain ⟨⟨a, ha⟩, hX⟩ := h
  intro m hm
  obtain ⟨n, hn, rfl⟩ := hX m hm
  exact ⟨fun r => a r • n, fun r => B.smul_mem _ hn, ha n hn⟩

theorem koszulExactDegreeOne_of_smulKernelPart (hD : ∀ r, ∀ m ∈ B, D r • m ∈ A) (h : actsInIdealAndMapsOnto D X A B) (h0 : koszulExactDegreeZero D (smulKernelPart X A) (smulKernelPart X B)) :
    koszulExactDegreeOne D A B := by
  obtain ⟨⟨a, ha⟩, hX⟩ := h
  intro m hm hc
  choose n hn hXn using fun r => hX (m r) (hm r)
  obtain ⟨n', hn', e⟩ := h0 (∑ r, D r • n r) ⟨A.sum_mem fun r _ => hD r _ (hn r), by
    simp only [Finset.smul_sum, smul_comm X, hXn, hc]⟩
  obtain ⟨k, hk, hXk, hz⟩ : ∃ k : ι → M, (∀ r, k r ∈ B) ∧ (∀ r, X • k r = m r) ∧ ∑ s, D s • k s = 0 :=
    ⟨fun r => n r - n' r, fun r => B.sub_mem (hn r) (hn' r).1, fun r => by rw [smul_sub, hXn, (hn' r).2, sub_zero],
      by simp only [smul_sub, Finset.sum_sub_distrib, e, sub_self]⟩
  refine ⟨fun r s => a s • k r - a r • k s,
    fun r s => ⟨B.sub_mem (B.smul_mem _ (hk r)) (B.smul_mem _ (hk s)), (neg_sub _ _).symm⟩, fun r => ?_⟩
  simp only [smul_sub (D _), Finset.sum_sub_distrib, ← ha _ (hk r), smul_comm (D _) (a r), ← Finset.smul_sum, hz,
    smul_zero, sub_zero, hXk]

theorem sum_smul_sum_smul_eq_zero_of_antisymm {t : R} (ht : 2 * t = 1) {n : ι → ι → M} (hn : ∀ r s, n s r = -n r s) :
    ∑ r, D r • ∑ s, D s • n r s = 0 := by
  have h : ∑ r, D r • ∑ s, D s • n r s = -∑ r, D r • ∑ s, D s • n r s := by
    simp only [Finset.smul_sum, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
      rw [hn r s, smul_neg, smul_neg, smul_comm]
  rw [eq_neg_iff_add_eq_zero, ← two_smul R] at h
  rw [← one_smul R (∑ r, _), ← ht, mul_comm, mul_smul, h, smul_zero]

theorem koszulExactDegreeTwo_of_smulKernelPart {t : R} (ht : 2 * t = 1) (hD : ∀ r, ∀ m ∈ B, D r • m ∈ A) (h : actsInIdealAndMapsOnto D X A B)
    (h1 : koszulExactDegreeOne D (smulKernelPart X A) (smulKernelPart X B)) : koszulExactDegreeTwo D A B := by
  obtain ⟨⟨a, ha⟩, hX⟩ := h
  intro φ hφ hc
  choose n0 hn0 hXn0 using fun r s => hX (φ r s) (hφ r s).1
  obtain ⟨n, hn, hna, hXn⟩ : ∃ n : ι → ι → M, (∀ r s, n r s ∈ B) ∧ (∀ r s, n s r = -n r s) ∧ ∀ r s, X • n r s = φ r s :=
    ⟨fun r s => t • (n0 r s - n0 s r), fun r s => B.smul_mem _ (B.sub_mem (hn0 r s) (hn0 s r)),
      fun r s => by rw [← smul_neg, neg_sub], fun r s => by
        rw [smul_comm, smul_sub, hXn0, hXn0, (hφ r s).2, sub_neg_eq_add, ← two_smul R, smul_smul, mul_comm, ht,
          one_smul]⟩
  obtain ⟨n', hn', e⟩ := h1 (fun r => ∑ s, D s • n r s) (fun r => ⟨A.sum_mem fun s _ => hD s _ (hn r s), by
    simp only [Finset.smul_sum, smul_comm X, hXn, hc]⟩) (sum_smul_sum_smul_eq_zero_of_antisymm ht hna)
  obtain ⟨k, hk, hka, hXk, hz⟩ : ∃ k : ι → ι → M, (∀ r s, k r s ∈ B) ∧ (∀ r s, k s r = -k r s) ∧
      (∀ r s, X • k r s = φ r s) ∧ ∀ r, ∑ s, D s • k r s = 0 :=
    ⟨fun r s => n r s - n' r s, fun r s => B.sub_mem (hn r s) (hn' r s).1.1,
      fun r s => by beta_reduce; rw [hna r s, (hn' r s).2]; abel, fun r s => by rw [smul_sub, hXn, (hn' r s).1.2, sub_zero],
      fun r => by simp only [smul_sub, Finset.sum_sub_distrib, ← e r, sub_self]⟩
  refine ⟨fun r s u => a u • k r s + a r • k s u - a s • k r u, fun r s u => ⟨B.sub_mem (B.add_mem (B.smul_mem _ (hk _ _))
    (B.smul_mem _ (hk _ _))) (B.smul_mem _ (hk _ _)), ?_, ?_⟩, fun r s => ?_⟩
  · simp only [hka r s, smul_neg]
    abel
  · simp only [hka s u, smul_neg]
    abel
  · simp only [smul_sub (D _), smul_add (D _), Finset.sum_sub_distrib, Finset.sum_add_distrib, ← ha _ (hk r s),
      smul_comm (D _) (a r), smul_comm (D _) (a s), ← Finset.smul_sum, hz, smul_zero, sub_zero, add_zero, hXk]

end AbsoluteGrothendieck.DepthThreeToAllJets.KoszulHomologyDirections
