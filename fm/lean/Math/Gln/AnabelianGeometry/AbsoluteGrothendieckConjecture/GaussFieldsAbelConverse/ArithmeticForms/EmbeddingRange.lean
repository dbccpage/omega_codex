import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.ArithmeticForms.DerivationComparison

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.ArithmeticForms₂

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] {K : Type} [NontriviallyNormedField K]
  [IsUltrametricDist K] {iK : K →+* ℂ_[p]} {d : ℕ}

variable (B : ho_Dat p CC K iK d) [CharZero K]
  (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH]

theorem ho_range (z : CC) : z ∈ baseAdjoinGenerator B HH ↔ ∃ a, ho_j B HH a = z := by
  constructor
  · intro hz
    have hle : baseAdjoinGenerator B HH ≤ (ho_j B HH).fieldRange := by
      rw [baseAdjoinGenerator, Subfield.closure_le]
      rintro w (⟨f, rfl⟩ | hw)
      · exact ⟨algebraMap _ HH f, ho_j_alg B HH f⟩
      · rw [Set.mem_singleton_iff.1 hw, ho_x_eq]
        exact ⟨_, rfl⟩
    exact RingHom.mem_fieldRange.1 (hle hz)
  · rintro ⟨a, rfl⟩
    set Hx := baseAdjoinGenerator B HH
    let Sub : Subalgebra (GaussCompletion K d) HH :=
      { carrier := {b | ho_j B HH b ∈ Hx}
        mul_mem' := fun {b c} hb hc => by
          simp only [Set.mem_setOf_eq, map_mul] at hb hc ⊢
          exact Hx.mul_mem hb hc
        add_mem' := fun {b c} hb hc => by
          simp only [Set.mem_setOf_eq, map_add] at hb hc ⊢
          exact Hx.add_mem hb hc
        algebraMap_mem' := fun f => by
          simp only [Set.mem_setOf_eq]
          rw [ho_j_alg]
          exact Subfield.subset_closure (Or.inl ⟨f, rfl⟩) }
    have hα : ho_α (K := K) (d := d) HH ∈ Sub := by
      show ho_j B HH (ho_α (K := K) (d := d) HH) ∈ Hx
      have hpN : ((p : ℕ) : CC) ^ ho_N B HH ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
      have hx : ho_x B HH ∈ Hx := Subfield.subset_closure (Or.inr rfl)
      have he : ho_j B HH (ho_α (K := K) (d := d) HH) =
          ho_x B HH * (((p : ℕ) : CC) ^ ho_N B HH)⁻¹ := by
        rw [ho_x]
        field_simp
      rw [he]
      exact Hx.mul_mem hx (Hx.inv_mem (Hx.pow_mem (natCast_mem _ p) _))
    have hint : IsIntegral (GaussCompletion K d) (ho_α (K := K) (d := d) HH) :=
      Algebra.IsIntegral.isIntegral _
    have hadj : Algebra.adjoin (GaussCompletion K d) {ho_α (K := K) (d := d) HH} ≤ Sub :=
      Algebra.adjoin_le (Set.singleton_subset_iff.2 hα)
    have ha : a ∈ Algebra.adjoin (GaussCompletion K d) {ho_α (K := K) (d := d) HH} := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
        IntermediateField.mem_toSubalgebra, ho_α_spec]
      exact IntermediateField.mem_top
    exact hadj ha

theorem extension_embedding_mem_FF (a : HH) : ho_j B HH a ∈ (ho_S B HH).FF := by
  have h := (ho_range B HH _).2 ⟨a, rfl⟩
  exact (Subfield.closure_mono (Set.union_subset_union_left _ (ho_H0_le B))) h

theorem ho_y_ne (k : Fin (d + 1)) : B.S0.y (Fin.cast B.hg.symm k) ≠ 0 := by
  intro h
  have h1 := B.ι_norm (gaussCompletionVar K d k)
  rw [B.ι_θ, h, norm_zero, norm_gaussCompletionVar] at h1
  exact zero_ne_one h1

end AbsoluteGrothendieck.GaussFieldAbelConverse.ArithmeticForms₂

end
