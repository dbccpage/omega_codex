import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.BaseChange.BaseField

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem C_mem_PolyZ (S : W4Base p Cp G) {C1 : Subfield Cp} {c : Cp} (hc : c ∈ C1) :
    (C c : S.PS) ∈ lieCoordPolySubring S C1 :=
  Subring.subset_closure (Or.inl (Or.inl (Or.inl ⟨c, hc, rfl⟩)))

theorem X_mem_PolyZ (S : W4Base p Cp G) (C1 : Subfield Cp) (i : Fin S.g) :
    (X i : S.PS) ∈ lieCoordPolySubring S C1 := by
  refine Fin.cases ?_ (fun l => ?_) i
  · exact Subring.subset_closure (Or.inl (Or.inl (Or.inr rfl)))
  · exact Subring.subset_closure (Or.inr ⟨l, rfl⟩)

theorem C_ta_mul_X_mem_lieCoordPolySubring (S : W4Base p Cp G) (C1 : Subfield Cp) (j : Fin S.d) :
    (C (S.ta j.succ) * X 0 : S.PS) ∈ lieCoordPolySubring S C1 :=
  Subring.subset_closure (Or.inl (Or.inr ⟨j, rfl⟩))

theorem monomial_one_mem (S : W4Base p Cp G) (C1 : Subfield Cp) (I : Fin S.g →₀ ℕ) :
    (monomial I (1 : Cp) : S.PS) ∈ lieCoordPolySubring S C1 := by
  induction I using Finsupp.induction with
  | zero =>
    have h1 : (monomial 0 (1 : Cp) : S.PS) = 1 := by
      ext J
      rw [coeff_monomial, coeff_one]
    rw [h1]; exact one_mem _
  | single_add i k I _ _ ih =>
    rw [show (monomial (Finsupp.single i k + I) (1 : Cp) : S.PS) =
        monomial (Finsupp.single i k) 1 * monomial I 1 by rw [monomial_mul_monomial, mul_one]]
    refine mul_mem ?_ ih
    rw [← X_pow_eq]
    exact pow_mem (X_mem_PolyZ S C1 i) k

def parameterPolySubring (S : W4Base p Cp G) (C1 : Subfield Cp) : Subring Cp :=
  Subring.closure ((C1 : Set Cp) ∪ Set.range fun j : Fin S.d => S.ta j.succ)

theorem exists_C_mul_X_pow_mem_lieCoordPolySubring (S : W4Base p Cp G) (C1 : Subfield Cp) {c : Cp} (hc : c ∈ parameterPolySubring S C1) :
    ∃ D : ℕ, ∀ D' : ℕ, D ≤ D' → (C c * X 0 ^ D' : S.PS) ∈ lieCoordPolySubring S C1 := by
  have hX0 : ∀ k : ℕ, (X 0 ^ k : S.PS) ∈ lieCoordPolySubring S C1 :=
    fun k => pow_mem (X_mem_PolyZ S C1 0) k
  induction hc using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨j, rfl⟩
    · exact ⟨0, fun D' _ => mul_mem (C_mem_PolyZ S hx) (hX0 D')⟩
    · refine ⟨1, fun D' hD' => ?_⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hD'
      rw [pow_add, pow_one, ← mul_assoc]
      exact mul_mem (C_ta_mul_X_mem_lieCoordPolySubring S C1 j) (hX0 k)
  | zero => exact ⟨0, fun D' _ => by rw [map_zero, zero_mul]; exact zero_mem _⟩
  | one => exact ⟨0, fun D' _ => by rw [map_one, one_mul]; exact hX0 D'⟩
  | add x y _ _ hx hy =>
    obtain ⟨Dx, hDx⟩ := hx
    obtain ⟨Dy, hDy⟩ := hy
    exact ⟨max Dx Dy, fun D' hD' => by
      rw [map_add, add_mul]
      exact add_mem (hDx D' (le_of_max_le_left hD')) (hDy D' (le_of_max_le_right hD'))⟩
  | neg x _ hx =>
    obtain ⟨Dx, hDx⟩ := hx
    exact ⟨Dx, fun D' hD' => by rw [map_neg, neg_mul]; exact neg_mem (hDx D' hD')⟩
  | mul x y _ _ hx hy =>
    obtain ⟨Dx, hDx⟩ := hx
    obtain ⟨Dy, hDy⟩ := hy
    refine ⟨Dx + Dy, fun D' hD' => ?_⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hD'
    rw [hk, show (C (x * y) * X 0 ^ (Dx + Dy + k) : S.PS) =
        (C x * X 0 ^ Dx) * (C y * X 0 ^ (Dy + k)) by rw [map_mul]; ring]
    exact mul_mem (hDx Dx le_rfl) (hDy (Dy + k) (Nat.le_add_right _ _))

theorem eq_sum_monomial (S : W4Base p Cp G) (g : S.PS) (N : Finset (Fin S.g →₀ ℕ))
    (hg : ∀ I ∉ N, coeff I g = 0) : g = ∑ I ∈ N, monomial I (coeff I g) := by
  classical
  ext J
  rw [map_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact hg J h

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift
