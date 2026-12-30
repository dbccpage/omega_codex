import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.FiniteDomination.Statements

set_option autoImplicit false

noncomputable section

namespace ArtinAllFieldsLemmas.LevelThreeCompact

open Matrix ArtinSoluble.Z.K ArtinSoluble.Z.K.Ad ArtinAllFieldsProofs.Dim

def intMat (N : ℕ) : Submonoid (Matrix (Fin N) (Fin N) (Af ℚ)) where
  carrier := {M | ∀ i j, M i j ∈ integralFiniteAdeles₈ ℚ}
  one_mem' i j := by
    by_cases h : i = j
    · subst h; rw [Matrix.one_apply_eq]; exact one_mem _
    · rw [Matrix.one_apply_ne h]; exact zero_mem _
  mul_mem' {A B} hA hB i j := by
    rw [Matrix.mul_apply]; exact sum_mem fun l _ => mul_mem (hA i l) (hB l j)

def congMat (N : ℕ) : Set (Matrix (Fin N) (Fin N) (Af ℚ)) :=
  {M | ∀ i j, M i j - (1 : Matrix (Fin N) (Fin N) (Af ℚ)) i j
    ∈ (fun x : Af ℚ => 3 * x) '' (integralFiniteAdeles₈ ℚ : Set (Af ℚ))}

theorem isClosed_congMat (N : ℕ) : IsClosed (congMat N) := by
  have c : IsClosed ((fun x : Af ℚ => 3 * x) '' (integralFiniteAdeles₈ ℚ : Set (Af ℚ))) :=
    (isCompact_integral_finiteAdeles.image (continuous_const_mul _)).isClosed
  simp only [congMat, Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    c.preimage ((continuous_id.matrix_elem i j).sub continuous_const)

theorem isCompact_intMat (N : ℕ) : IsCompact (intMat N : Set (Matrix (Fin N) (Fin N) (Af ℚ))) :=
  isCompact_integral_finiteAdeles.matrix

theorem coe_three : ((3 : integralFiniteAdeles₈ ℚ) : Af ℚ) = 3 :=
  map_ofNat (integralFiniteAdeles₈ ℚ).subtype 3

theorem levelThree_eq_units_inter (N : ℕ) :
    (U3 N : Set (GL (Fin N) (Af ℚ))) =
      ((intMat N).units : Set (GL (Fin N) (Af ℚ))) ∩ Units.val ⁻¹' congMat N := by
  ext g
  constructor
  · rintro ⟨h, hh, rfl⟩
    refine ⟨⟨fun i j => (h.val i j).2, fun i j => ((h⁻¹).val i j).2⟩, fun i j => ?_⟩
    have e := congrArg (fun u : GL (Fin N) (integralFiniteAdeles₈ ℚ ⧸ Ideal.span {(3 : integralFiniteAdeles₈ ℚ)}) => u.val i j)
      (MonoidHom.mem_ker.1 hh)
    change Ideal.Quotient.mk (Ideal.span {(3 : integralFiniteAdeles₈ ℚ)}) (h.val i j) =
      (1 : Matrix (Fin N) (Fin N) (integralFiniteAdeles₈ ℚ ⧸ Ideal.span {(3 : integralFiniteAdeles₈ ℚ)})) i j at e
    have e' : Ideal.Quotient.mk (Ideal.span {(3 : integralFiniteAdeles₈ ℚ)}) (h.val i j) =
        Ideal.Quotient.mk (Ideal.span {(3 : integralFiniteAdeles₈ ℚ)})
          ((1 : Matrix (Fin N) (Fin N) (integralFiniteAdeles₈ ℚ)) i j) := by
      rw [e]
      by_cases k : i = j
      · subst k; simp
      · simp [Matrix.one_apply_ne k]
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 e')
    refine ⟨x, x.2, ?_⟩
    have hx' := congrArg (Subtype.val : integralFiniteAdeles₈ ℚ → Af ℚ) hx
    change (3 : Af ℚ) * (x : Af ℚ) = (h.val i j : Af ℚ) - _
    by_cases k : i = j
    · subst k; simpa [coe_three, mul_comm] using hx'
    · simpa [coe_three, Matrix.one_apply_ne k, mul_comm] using hx'
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have inj : Function.Injective
        ((integralFiniteAdeles₈ ℚ).subtype.mapMatrix : Matrix (Fin N) (Fin N) (integralFiniteAdeles₈ ℚ) →+* _) :=
      Matrix.map_injective Subtype.val_injective
    let A : Matrix (Fin N) (Fin N) (integralFiniteAdeles₈ ℚ) := fun i j => ⟨g.val i j, h1 i j⟩
    let B : Matrix (Fin N) (Fin N) (integralFiniteAdeles₈ ℚ) := fun i j => ⟨(g⁻¹).val i j, h2 i j⟩
    have a : A * B = 1 := inj (by rw [map_mul, map_one]; exact g.mul_inv)
    have b : B * A = 1 := inj (by rw [map_mul, map_one]; exact g.inv_mul)
    refine ⟨⟨A, B, a, b⟩, MonoidHom.mem_ker.2 (Units.ext ?_), Units.ext rfl⟩
    funext i j
    obtain ⟨x, hx, e⟩ := h3 i j
    change Ideal.Quotient.mk (Ideal.span {(3 : integralFiniteAdeles₈ ℚ)}) (A i j) = _
    have e' : A i j - (1 : Matrix (Fin N) (Fin N) (integralFiniteAdeles₈ ℚ)) i j = ⟨x, hx⟩ * 3 := by
      apply Subtype.ext
      change _ = _ at e
      by_cases k : i = j
      · subst k; simpa [A, coe_three, mul_comm] using e.symm
      · simpa [A, coe_three, Matrix.one_apply_ne k, mul_comm] using e.symm
    rw [Ideal.Quotient.eq.2 (Ideal.mem_span_singleton'.2 ⟨_, e'.symm⟩)]
    by_cases k : i = j
    · subst k; simp
    · simp [Matrix.one_apply_ne k]

theorem isCompact_levelThree (N : ℕ) : IsCompact (U3 N : Set (GL (Fin N) (Af ℚ))) := by
  rw [levelThree_eq_units_inter]
  exact (Submonoid.units_isCompact (isCompact_intMat N)).inter_right
    ((isClosed_congMat N).preimage Units.continuous_val)

end ArtinAllFieldsLemmas.LevelThreeCompact

namespace ArtinAllFieldsProofs.Dim

theorem u3Compact_holds : ArtinAllFieldsProofs.Dim.U3Compact := by
  unfold ArtinAllFieldsProofs.Dim.U3Compact
  exact ArtinAllFieldsLemmas.LevelThreeCompact.isCompact_levelThree

end ArtinAllFieldsProofs.Dim

end
