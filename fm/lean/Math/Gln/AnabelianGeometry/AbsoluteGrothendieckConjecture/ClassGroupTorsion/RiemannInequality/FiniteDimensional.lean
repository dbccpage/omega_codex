import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.RiemannInequality.RegularFunctionsConstant
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.RiemannInequality.RiemannRochSpace

namespace AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg LL dm Dv IsRiemannGenus)
open scoped IntermediateField 
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]


def principalDivisor₂ (f : F) : Dv k F := Finsupp.ofSupportFinite (fun V : Place k F => ord V f) (finite_support_ord₃ f)

theorem principalDivisor_apply₃ (f : F) (V : Place k F) : principalDivisor₂ f V = ord V f := rfl

theorem span_riemannRochSpace_add_single_le_sup (D : Dv k F) (P : Place k F) : ∃ g : F,
    Submodule.span k (LL (D + Finsupp.single P 1)) ≤
      Submodule.span k (LL D) ⊔ Submodule.span k {g} := by
  classical
  by_cases hsub : Submodule.span k (LL (D + Finsupp.single P 1)) ≤ Submodule.span k (LL D)
  · exact ⟨0, hsub.trans le_sup_left⟩
  obtain ⟨g, hg, hgn⟩ := SetLike.not_le_iff_exists.mp hsub
  refine ⟨g, fun f hf => ?_⟩
  rw [mem_span_riemannRochSpace_iff] at hg hgn hf
  push Not at hgn
  obtain ⟨hg0, V0, hV0⟩ := hgn
  have hgd := hg.resolve_left hg0
  have hsP : ∀ V, V ≠ P → (D + Finsupp.single P 1 : Dv k F) V = D V := fun V hV => by
    rw [Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hV), add_zero]
  have hsP' : (D + Finsupp.single P 1 : Dv k F) P = D P + 1 := by
    rw [Finsupp.add_apply, Finsupp.single_eq_same]
  have hV0P : V0 = P := by
    by_contra hne
    have := hgd V0
    rw [hsP V0 hne] at this
    omega
  subst hV0P
  have hord : ord V0 g = -D V0 - 1 := by
    have := hgd V0
    rw [hsP'] at this
    omega
  have hfV : f = 0 ∨ -D V0 - 1 ≤ ord V0 f :=
    Or.imp id (fun h => by have := h V0; rw [hsP'] at this; omega) hf
  obtain ⟨c, hc⟩ := ord_value V0 hg0 hord hfV
  have hmem : f - c • g ∈ Submodule.span k (LL D) := by
    rw [mem_span_riemannRochSpace_iff]
    by_cases h0 : f - c • g = 0
    · exact Or.inl h0
    right
    intro V
    by_cases hV : V = V0
    · subst hV
      have := hc.resolve_left h0
      omega
    · have h1 : f = 0 ∨ -D V ≤ ord V f :=
        Or.imp id (fun h => by have := h V; rw [hsP V hV] at this; exact this) hf
      have h2 : -(c • g) = 0 ∨ -D V ≤ ord V (-(c • g)) := by
        by_cases hc0 : c = 0
        · left
          simp [hc0]
        · right
          rw [ord_neg, ord_smul V hc0]
          have := hgd V
          rw [hsP V hV] at this
          exact this
      rw [sub_eq_add_neg] at h0 ⊢
      exact (ord_add_ge V h1 h2).resolve_left h0
  exact Submodule.mem_sup.mpr ⟨f - c • g, hmem, c • g,
    Submodule.smul_mem _ c (Submodule.mem_span_singleton_self g), sub_add_cancel f (c • g)⟩

theorem span_riemannRochSpace_zero : Submodule.span k (LL (0 : Dv k F)) = Submodule.span k {(1 : F)} := by
  apply le_antisymm
  · intro f hf
    rw [mem_span_riemannRochSpace_iff] at hf
    rcases hf with hf | hf
    · rw [hf]
      exact Submodule.zero_mem _
    · obtain ⟨c, hc⟩ := exists_eq_algebraMap_of_ord_nonneg (k := k) (f := f) (fun V => by simpa using hf V)
      rw [hc, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self 1)
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_span_riemannRochSpace_iff]
    right
    intro V
    rw [ord_one]
    simp

theorem finiteDimensional_riemannRochSpace_add_single_one (D : Dv k F) (P : Place k F) (hD : FiniteDimensional k (Submodule.span k (LL D))) :
    FiniteDimensional k (Submodule.span k (LL (D + Finsupp.single P 1))) := by
  obtain ⟨g, hg⟩ := span_riemannRochSpace_add_single_le_sup D P
  exact Submodule.finiteDimensional_of_le hg

theorem finiteDimensional_riemannRochSpace_add_single_nat (D : Dv k F) (P : Place k F) (hD : FiniteDimensional k (Submodule.span k (LL D))) :
    ∀ n : ℕ, FiniteDimensional k (Submodule.span k (LL (D + Finsupp.single P (n : ℤ)))) := by
  intro n
  induction n with
  | zero => rw [Nat.cast_zero, Finsupp.single_zero, add_zero]; exact hD
  | succ n ih =>
    have e : D + Finsupp.single P ((n + 1 : ℕ) : ℤ) = D + Finsupp.single P (n : ℤ) + Finsupp.single P 1 := by
      rw [Nat.cast_succ, Finsupp.single_add, add_assoc]
    rw [e]
    exact finiteDimensional_riemannRochSpace_add_single_one _ P ih

theorem finiteDimensional_riemannRochSpace_add_single_int (D : Dv k F) (P : Place k F) (hD : FiniteDimensional k (Submodule.span k (LL D)))
    (n : ℤ) : FiniteDimensional k (Submodule.span k (LL (D + Finsupp.single P n))) := by
  classical
  rcases le_or_gt n 0 with hn | hn
  · have hle : D + Finsupp.single P n ≤ D := fun V => by
      rw [Finsupp.add_apply, Finsupp.single_apply]
      split_ifs <;> omega
    exact Submodule.finiteDimensional_of_le (span_riemannRochSpace_mono hle)
  · have := finiteDimensional_riemannRochSpace_add_single_nat D P hD n.toNat
    rwa [Int.toNat_of_nonneg hn.le] at this

theorem finiteDimensional_riemannRochSpace₃ (D : Dv k F) : FiniteDimensional k (Submodule.span k (LL D)) := by
  induction D using Finsupp.induction with
  | zero => rw [span_riemannRochSpace_zero]; infer_instance
  | single_add a b f _ _ ih =>
    rw [add_comm]
    exact finiteDimensional_riemannRochSpace_add_single_int f a ih b


end
end AbsoluteGrothendieck.ClassGroupPTorsion.C
