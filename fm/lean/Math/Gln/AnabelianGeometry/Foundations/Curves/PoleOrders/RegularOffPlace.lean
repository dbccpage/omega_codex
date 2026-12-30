import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PoleOrders.PolynomialValuation
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.Uniformizer

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Polynomial

theorem exists_max_valuation_sum_smul_eq {k L Γ ι : Type*} [Field k] [Field L] [Algebra k L]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) {q : Γ} (hq0 : q ≠ 0) (hq1 : q < 1)
    (hc : ∀ a : k, a ≠ 0 → v (algebraMap k L a) = 1) (s : Finset ι) (g : ι → k) (w : ι → L)
    (e : ι → ℤ) (he : Set.InjOn e s) (hw : ∀ x ∈ s, v (w x) = q ^ (-(e x)))
    (hne : ∃ x ∈ s, g x ≠ 0) :
    ∃ x0 ∈ s, g x0 ≠ 0 ∧ (∀ x ∈ s, g x ≠ 0 → e x ≤ e x0) ∧
      v (∑ x ∈ s, g x • w x) = q ^ (-(e x0)) := by
  classical
  have hsub : ∀ x ∈ s, g x • w x ≠ 0 → g x ≠ 0 := fun x _ h h0 => h (by simp [h0])
  rw [← Finset.sum_filter_of_ne hsub]
  obtain ⟨x1, hx1, hg1⟩ := hne
  obtain ⟨x0, hx0, hmax, hv⟩ := exists_max_valuation_sum_eq_of_injOn v hq0 hq1 (s.filter fun x => g x ≠ 0)
    ⟨x1, Finset.mem_filter.2 ⟨hx1, hg1⟩⟩ (fun x => g x • w x) e
    (fun x hx x' hx' h => he (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx').1 h)
    (fun x hx => by
      rw [Algebra.smul_def, map_mul, hc _ (Finset.mem_filter.1 hx).2, one_mul,
        hw x (Finset.mem_filter.1 hx).1])
  rw [Finset.mem_filter] at hx0
  exact ⟨x0, hx0.1, hx0.2, fun x hx hg => hmax x (Finset.mem_filter.2 ⟨hx, hg⟩), hv⟩

theorem sum_aeval_mul_eq_sum_coeff_smul {k L : Type} [Field k] [Field L] [Algebra k L] {m : ℕ} (t : L)
    (y : Fin m → L) (p : Fin m → Polynomial k) (D : ℕ) (hD : ∀ i, (p i).natDegree < D) :
    ∑ i, Polynomial.aeval t (p i) * y i =
      ∑ x ∈ (Finset.univ ×ˢ Finset.range D : Finset (Fin m × ℕ)),
        (p x.1).coeff x.2 • (t ^ x.2 * y x.1) := by
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.aeval_eq_sum_range' (hD i), Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [smul_mul_assoc]

theorem exists_natDegree_lt_forall {k : Type} [Field k] {m : ℕ} (p : Fin m → Polynomial k) :
    ∃ D : ℕ, ∀ i, (p i).natDegree < D :=
  ⟨∑ i, (p i).natDegree + 1, fun i => Nat.lt_succ_of_le
    (Finset.single_le_sum (f := fun j => (p j).natDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i))⟩

def regularOffSubmodule {k L : Type} [Field k] [Field L] [Algebra k L] (c : HPlace k L) :
    Submodule k L where
  carrier := regularOffPlace c
  zero_mem' := fun P _ => P.1.zero_mem
  add_mem' := fun ha hb P hP => P.1.add_mem _ _ (ha P hP) (hb P hP)
  smul_mem' := fun a f hf P hP => by
    rw [Algebra.smul_def]; exact P.1.mul_mem _ _ (P.2.1 a) (hf P hP)

def valuationLeSubmodule {k L : Type} [Field k] [Field L] [Algebra k L] (c : HPlace k L)
    (γ : c.1.ValueGroup) : Submodule k L where
  carrier := {f | c.1.valuation f ≤ γ}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb => (c.1.valuation.map_add a b).trans (max_le ha hb)
  smul_mem' := fun a f hf => by
    show c.1.valuation (a • f) ≤ γ
    rw [Algebra.smul_def, map_mul]
    refine (mul_le_of_le_one_left' ?_).trans hf
    rw [ValuationSubring.valuation_le_one_iff]; exact c.2.1 a

theorem mem_regularOff_of_valuation_le {k L : Type} [Field k] [Field L] [Algebra k L] (hF : IsFunField k L)
    (c : HPlace k L) (G : HDiv k L) (f : L) (hG : ∀ P, P ≠ c → G P = 0)
    (hf : ∀ (V : HPlace k L) (u : L), V ≠ c → IsUnif V u →
      V.1.valuation f ≤ V.1.valuation u ^ (-(G V))) :
    f ∈ regularOffPlace c := by
  intro P hP
  obtain ⟨u, hu⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hF P
  have h := hf P u hP hu
  rw [hG P hP, neg_zero, zpow_zero, ValuationSubring.valuation_le_one_iff] at h
  exact h

theorem placeMultipleDivisor_apply_of_ne {k L : Type} [Field k] [Field L] [Algebra k L] {c P : HPlace k L}
    (j : ℤ) (hP : P ≠ c) : placeMultipleDivisor c j P = 0 := by
  classical
  unfold placeMultipleDivisor; rw [Finsupp.single_apply, if_neg (Ne.symm hP)]

theorem placeMultipleDivisor_apply_self {k L : Type} [Field k] [Field L] [Algebra k L] (c : HPlace k L)
    (j : ℤ) : placeMultipleDivisor c j c = j := by
  unfold placeMultipleDivisor; rw [Finsupp.single_eq_same]

theorem valuation_zpow_mul_of_hasPoleOrderAt {k L : Type} [Field k] [Field L] [Algebra k L] {c : HPlace k L} {u t y : L}
    {m : ℕ} {n : ℤ} (hu : IsUnif c u) (ht : HasPoleOrderAt c t m) (hy : HasPoleOrderAt c y n) (s : ℤ) :
    c.1.valuation (t ^ s * y) = c.1.valuation u ^ (-((m : ℤ) * s + n)) := by
  have := valuation_const_mul_zpow_mul hu ht hy (one_ne_zero (α := k)) s
  rwa [map_one, one_mul] at this

end G
end PadicSections
