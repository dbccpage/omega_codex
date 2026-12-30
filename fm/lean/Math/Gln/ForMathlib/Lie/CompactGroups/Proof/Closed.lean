import Gln.ForMathlib.Lie.CompactGroups.Proof.Basic
import Gln.ForMathlib.Lie.MatrixGroups.Theorems
import Gln.ForMathlib.Operators.QuantumControl.UnitaryGroups

open NormedSpace Filter Topology
open scoped Matrix

namespace Science.CompactGroups

open QuantumControl

attribute [local instance 100] LieRing.ofAssociativeRing

theorem exp_mul_of_isIdempotentElem {A : Type*} [NormedRing A] [NormedAlgebra ℚ A] [CompleteSpace A] {X P : A}
    (hP : IsIdempotentElem P) (h : Commute X P) : exp (X * P) = exp X * P + (1 - P) := by
  have a : SemiconjBy P (X * P) X := by rw [SemiconjBy, ← mul_assoc, ← h.eq, mul_assoc, hP.eq]
  have b : SemiconjBy (1 - P) 0 (X * P) := by rw [SemiconjBy, mul_assoc, mul_sub, hP.eq]; simp
  have a' : P * exp (X * P) = exp X * P := a.exp_right
  have b' : (1 - P) * exp 0 = exp (X * P) * (1 - P) := b.exp_right
  rw [exp_zero, mul_one] at b'
  rw [← a', b', (h.symm.mul_right (.refl P)).exp_right.eq, ← mul_add, add_sub_cancel, mul_one]

variable {n : Type*} [Fintype n] [DecidableEq n] {𝔨 : LieSubalgebra ℝ (Matrix n n ℝ)}

private theorem isCompact_orthogonalGroup : IsCompact (Matrix.orthogonalGroup n ℝ : Set (Matrix n n ℝ)) :=
  isCompact_iff_compactSpace.2 WeylIntegration.instCompactSpaceUnitaryGroup

variable (skew : ∀ X ∈ 𝔨, Xᵀ = -X) (center : ∀ Z ∈ 𝔨, (∀ X ∈ 𝔨, ⁅X, Z⁆ = 0) → Z = 0)

include skew center

theorem mem_span_lie {X : Matrix n n ℝ} (hX : X ∈ 𝔨) : X ∈ Submodule.span ℝ {W | ∃ Y ∈ 𝔨, ∃ Z ∈ 𝔨, W = ⁅Y, Z⁆} := by
  obtain ⟨P, h₁, -, h₂⟩ := exists_projection (Submodule.span ℝ {W | ∃ Y ∈ 𝔨, ∃ Z ∈ 𝔨, W = ⁅Y, Z⁆})
  have mem : X - P X ∈ 𝔨 := sub_mem hX (Submodule.span_le (p := 𝔨.toSubmodule) |>.2
    (by rintro _ ⟨_, hY, _, hZ, rfl⟩; exact 𝔨.lie_mem hY hZ) (h₁ X))
  exact sub_eq_zero.1 (center _ mem fun Y hY => lie_eq_zero_of_orthogonal skew
    (fun A hA B hB => h₂ X _ (Submodule.subset_span ⟨A, hA, B, hB, rfl⟩)) hY (𝔨.lie_mem hY mem)) ▸ h₁ X

open scoped Matrix.Norms.Operator ComplexOrder in
private theorem eq_zero_of_lie_eq_zero {Z : Matrix n n ℝ} (hZ : Zᵀ = -Z) (comm : ∀ X ∈ 𝔨, ⁅X, Z⁆ = 0)
    (mem : Z ∈ lieAlgebraOf (reachable (𝔨 : Set (Matrix n n ℝ))).topologicalClosure) : Z = 0 := by
  let c : Matrix n n ℝ →+* Matrix n n ℂ := Complex.ofRealHom.mapMatrix
  have cont : Continuous c := continuous_id.matrix_map Complex.continuous_ofReal
  have smul (t : ℝ) (X) : c (t • X) = t • c X := by ext; simp [c]
  have herm {X : Matrix n n ℝ} (hX : Xᵀ = -X) : IsSelfAdjoint (Complex.I • c X) := by
    ext i j
    simp [c, show X j i = -X i j from congrFun (congrFun hX i) j]
  by_contra ne
  obtain ⟨a, ha, a0⟩ : ∃ a ∈ spectrum ℝ (Complex.I • c Z), a ≠ 0 := by
    by_contra! h
    have : Complex.I • c Z = 0 := by
      rw [← cfc_id' ℝ (Complex.I • c Z) (herm hZ), cfc_congr (g := 0) h, cfc_zero]
    exact ne (Matrix.ext fun i j => by simpa [c] using congrFun (congrFun this i) j)
  have fin (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ (Complex.I • c Z)) := Matrix.finite_real_spectrum.continuousOn f
  set P := cfc (fun x : ℝ => if x = a then (1 : ℝ) else 0) (Complex.I • c Z)
  have idem : IsIdempotentElem P := by
    rw [IsIdempotentElem, ← cfc_mul _ _ _ (fin _) (fin _)]
    exact cfc_congr fun x _ => by split_ifs <;> simp
  have eig : Complex.I • c Z * P = a • P := by
    rw [← cfc_smul _ _ _ (fin _)]
    nth_rw 1 [← cfc_id' ℝ (Complex.I • c Z) (herm hZ)]
    rw [← cfc_mul _ _ _ (fin _) (fin _)]
    exact cfc_congr fun x _ => by split_ifs with h <;> simp [h]
  have sa : IsSelfAdjoint P := cfc_predicate _ _
  have tr : P.trace ≠ 0 := fun h => by
    have : P = cfc (0 : ℝ → ℝ) (Complex.I • c Z) := by
      rw [cfc_zero, ← Matrix.trace_conjTranspose_mul_self_eq_zero_iff, show Pᴴ = P from sa, idem.eq, h]
    simpa using eqOn_of_cfc_eq_cfc this (fin _) (fin _) (herm hZ) ha
  have commP {X} (h : ⁅X, Z⁆ = 0) : Commute (c X) P :=
    ((((show Commute X Z from sub_eq_zero.1 h).map c).symm.smul_left _).cfc_real _).symm
  let S : Submonoid (Matrix n n ℝ) :=
    { carrier := {g | Commute (c g) P ∧ (c g * P + (1 - P)).det = 1}
      one_mem' := by simp
      mul_mem' := fun {g h} hg hh => ⟨map_mul c g h ▸ hg.1.mul_left hh.1, by
        have : c (g * h) * P + (1 - P) = (c g * P + (1 - P)) * (c h * P + (1 - P)) := by
          have : P * (c h * P) = c h * P := by rw [← mul_assoc, ← hh.1.eq, mul_assoc, idem.eq]
          simp only [map_mul, add_mul, mul_add, sub_mul, mul_sub, mul_one, one_mul, mul_assoc, this, idem.eq]
          abel
        rw [this, Matrix.det_mul, hg.2, hh.2, one_mul]⟩ }
  have closed : IsClosed (S : Set (Matrix n n ℝ)) := (isClosed_eq (by fun_prop) (by fun_prop)).inter
    (isClosed_eq (by fun_prop) continuous_const)
  have det {X} (hX : Xᵀ = -X) (h : ⁅X, Z⁆ = 0) :
      Commute (c (exp X)) P ∧ (c (exp X) * P + (1 - P)).det = Complex.exp (c X * P).trace := by
    rw [show c (exp X) = exp (c X) from map_exp c cont X,
      show exp (c X) * P + (1 - P) = exp (c X * P) from (exp_mul_of_isIdempotentElem idem (commP h)).symm]
    have := det_exp_smul (((IsSelfAdjoint.commute_iff (herm hX) sa).1 ((commP h).smul_left _))) (-Complex.I)
    exact ⟨(commP h).exp_left, by simpa [smul_smul, ← mul_assoc] using this⟩
  have le : reachable (𝔨 : Set (Matrix n n ℝ)) ≤ S := by
    rw [reachable_eq_closure, Submonoid.closure_le]
    rintro _ ⟨X, hX, rfl⟩
    refine ⟨(det (skew X hX) (comm X hX)).1, (det (skew X hX) (comm X hX)).2.trans ?_⟩
    suffices (c X * P).trace = 0 by rw [this, Complex.exp_zero]
    refine Submodule.span_induction (p := fun X _ => (c X * P).trace = 0) ?_ (by simp)
      (fun _ _ _ _ a b => by simp [add_mul, a, b]) (fun _ _ _ a => by simp [smul, a]) (mem_span_lie skew center hX)
    rintro _ ⟨A, hA, B, hB, rfl⟩
    rw [Ring.lie_def, map_sub, map_mul, map_mul, sub_mul, Matrix.trace_sub, mul_assoc (c B), (commP (comm A hA)).eq,
      ← mul_assoc, Matrix.trace_mul_comm _ (c A), mul_assoc, sub_self]
  have one (t : ℝ) : Complex.exp (t * (c Z * P).trace) = 1 := by
    have := (det (X := t • Z) (by simp [hZ]) (by simp)).2
    rw [(Submonoid.topologicalClosure_minimal _ le closed (mem t)).2, smul] at this
    simpa using this.symm
  have zero := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (c Z * P).trace).cexp).unique
    ((hasDerivAt_const 0 1).congr_of_eventuallyEq (.of_forall one))
  have := congrArg Matrix.trace eig
  rw [smul_mul_assoc, Matrix.trace_smul, Matrix.trace_smul, show (c Z * P).trace = 0 by simpa using zero] at this
  simp [a0, tr] at this

open scoped Matrix.Norms.Operator in
theorem isCompact_reachable : IsCompact (reachable (𝔨 : Set (Matrix n n ℝ)) : Set (Matrix n n ℝ)) := by
  set K := reachable (𝔨 : Set (Matrix n n ℝ))
  have closed := K.isClosed_topologicalClosure
  have orth : K.topologicalClosure ≤ Matrix.orthogonalGroup n ℝ :=
    K.topologicalClosure_minimal (reachable_le_orthogonalGroup skew) isCompact_orthogonalGroup.isClosed
  have inv (g) (hg : g ∈ K.topologicalClosure) : Ring.inverse g ∈ K.topologicalClosure :=
    inverse_eq_transpose (orth hg) ▸ map_mem_closure (continuous_id.matrix_transpose) hg
      fun _ => transpose_mem_reachable skew
  obtain ⟨𝔥, h𝔥⟩ := exists_lieSubalgebra closed inv
  have near := MatrixGroups.eventually_mem_of_span K.le_topologicalClosure (fun _ h _ => closed.closure_subset h) inv
    (S := 𝔨) (fun X hX t => exp_mem (𝔨.smul_mem t hX)) fun Y hY => by
      obtain ⟨P, h₁, -, h₂⟩ := exists_projection 𝔨.toSubmodule
      have mem : Y - P Y ∈ lieAlgebraOf K.topologicalClosure := h𝔥.le (sub_mem (h𝔥.ge hY)
        (h𝔥.ge fun t => K.le_topologicalClosure (exp_mem (𝔨.smul_mem t (h₁ Y)))))
      have sk := transpose_eq_neg fun t => orth (mem t)
      refine Submodule.subset_span (sub_eq_zero.1 (eq_zero_of_lie_eq_zero skew center sk (fun X hX => ?_) mem) ▸ h₁ Y)
      refine lie_eq_zero_of_orthogonal skew (fun A hA B hB => h₂ Y _ (𝔨.lie_mem hA hB)) hX ?_
      rw [← lie_skew]
      refine neg_mem (deriv_mem (S := 𝔨.toSubmodule) (hasDerivAt_conj _ X) fun t _ => ?_)
      have := 𝔨.toSubmodule.closed_of_finiteDimensional.closure_subset (map_mem_closure (f := fun g => g * X * gᵀ)
        (by fun_prop) (mem t) fun g hg => conj_mem skew hg hX)
      rwa [transpose_exp (by rw [Matrix.transpose_smul, sk, smul_neg]), ← smul_neg] at this
  refine isCompact_orthogonalGroup.of_isClosed_subset (isClosed_of_closure_subset fun x hx => ?_)
    (reachable_le_orthogonalGroup skew)
  have t : Tendsto (fun g => gᵀ * x) (𝓝 x) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (orth hx).1
  obtain ⟨g, hg, h⟩ := ((mem_closure_iff_frequently.1 hx).and_eventually (t.eventually near)).exists
  have := mul_mem hg (h (mul_mem (K.le_topologicalClosure (transpose_mem_reachable skew hg)) hx))
  rwa [← mul_assoc, show g * gᵀ = 1 from (reachable_le_orthogonalGroup skew hg).2, one_mul] at this

end Science.CompactGroups
