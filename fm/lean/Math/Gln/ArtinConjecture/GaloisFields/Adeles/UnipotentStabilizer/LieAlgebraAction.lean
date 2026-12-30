import Gln.ArtinConjecture.GaloisFields.Adeles.UnipotentStabilizer.StrictlyUpperTriangular
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Matrix
noncomputable section
namespace ArtinGaloisProofs.StabiliserUnipotent
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {N : ℕ}

abbrev AdelicMatrix₄ (k : DworkFamily.St.Fld) [NumberField k] (N : ℕ) : Type := Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)

def evI (w : InfinitePlace k) : RamanujanSelberg.Ad k →+* w.Completion where
  toFun x := x.1 w
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def evF : RamanujanSelberg.Ad k →+* AutomorphicRepresentationsGL.FiniteAdeles₄ k where
  toFun x := x.2
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem continuous_evalInfinite (w : InfinitePlace k) : Continuous (evI (k := k) w) :=
  (continuous_apply w).comp (continuous_fst (X := InfiniteAdeleRing k) (Y := IsDedekindDomain.FiniteAdeleRing (𝓞 k) k))

theorem continuous_evalFinite : Continuous (evF (k := k)) :=
  continuous_snd (X := InfiniteAdeleRing k) (Y := IsDedekindDomain.FiniteAdeleRing (𝓞 k) k)

theorem norm_two' (w : InfinitePlace k) : ‖(2 : w.Completion)‖ = 2 := by
  rw [← (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _), map_ofNat]
  simp

variable (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (S : AdelicMatrix₄ k N)

def cm (X : AdelicMatrix₄ k N) : AdelicMatrix₄ k N := X.map c

theorem cm_add (X Y : AdelicMatrix₄ k N) : cm c (X + Y) = cm c X + cm c Y := Matrix.map_add _ (map_add c) X Y
theorem cm_neg (X : AdelicMatrix₄ k N) : cm c (-X) = -cm c X := Matrix.map_neg _ (map_neg c) X
theorem cm_sub (X Y : AdelicMatrix₄ k N) : cm c (X - Y) = cm c X - cm c Y := Matrix.map_sub _ (map_sub c) X Y
theorem cm_mul (X Y : AdelicMatrix₄ k N) : cm c (X * Y) = cm c X * cm c Y :=
  Matrix.map_mul (f := (c : RamanujanSelberg.Ad k →+* RamanujanSelberg.Ad k))
theorem cm_one : cm c (1 : AdelicMatrix₄ k N) = 1 := Matrix.map_one _ (map_zero c) (map_one c)
theorem cm_smul (a : RamanujanSelberg.Ad k) (X : AdelicMatrix₄ k N) : cm c (a • X) = c a • cm c X := by
  ext i j; simp [cm, map_mul]

def Lie : AddSubgroup (AdelicMatrix₄ k N) where
  carrier := {X | SU X ∧ S * cm c X = X * S}
  add_mem' := fun {X Y} hX hY => ⟨strictlyUpper_add hX.1 hY.1, by rw [cm_add, mul_add, hX.2, hY.2, add_mul]⟩
  zero_mem' := ⟨strictlyUpper_zero, by simp [cm]⟩
  neg_mem' := fun {X} hX => ⟨strictlyUpper_neg hX.1, by rw [cm_neg, mul_neg, hX.2, neg_mul]⟩

variable {c S}

theorem mem_lie {X : AdelicMatrix₄ k N} : X ∈ Lie c S ↔ SU X ∧ S * cm c X = X * S := Iff.rfl

theorem lie_mul {X Y : AdelicMatrix₄ k N} (hX : X ∈ Lie c S) (hY : Y ∈ Lie c S) : X * Y ∈ Lie c S :=
  ⟨strictlyUpper_mul hX.1 hY.1, by rw [cm_mul, ← mul_assoc, hX.2, mul_assoc, hY.2, mul_assoc]⟩

theorem lie_smul {a : RamanujanSelberg.Ad k} (ha : c a = a) {X : AdelicMatrix₄ k N} (hX : X ∈ Lie c S) : a • X ∈ Lie c S :=
  ⟨strictlyUpper_smul a hX.1, by rw [cm_smul, ha, mul_smul_comm, hX.2, smul_mul_assoc]⟩

theorem lie_closed (hc : Continuous c) : IsClosed (Lie c S : Set (AdelicMatrix₄ k N)) := by
  have e : (Lie c S : Set (AdelicMatrix₄ k N)) = (⋂ (i : Fin N) (j : Fin N) (_ : j ≤ i), {X : AdelicMatrix₄ k N | X i j = 0}) ∩
      {X | S * cm c X = X * S} := by
    ext X; simp only [SetLike.mem_coe, mem_lie, SU, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [e]
  refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply j).comp (continuous_apply i)) continuous_const) (isClosed_eq ?_ ?_)
  · exact continuous_const.matrix_mul (continuous_id.matrix_map hc)
  · exact continuous_id.matrix_mul continuous_const

def act (b : Bool) (P X : AdelicMatrix₄ k N) : AdelicMatrix₄ k N := if b then P * X else X * P

theorem act_add (b : Bool) (P X Y : AdelicMatrix₄ k N) : act b P (X + Y) = act b P X + act b P Y := by
  cases b <;> simp [act, mul_add, add_mul]
theorem act_add_left (b : Bool) (P Q X : AdelicMatrix₄ k N) : act b (P + Q) X = act b P X + act b Q X := by
  cases b <;> simp [act, mul_add, add_mul]
theorem act_one (b : Bool) (X : AdelicMatrix₄ k N) : act b 1 X = X := by cases b <;> simp [act]
theorem act_zero (b : Bool) (X : AdelicMatrix₄ k N) : act b 0 X = 0 := by cases b <;> simp [act]
theorem act_smul (b : Bool) (P X : AdelicMatrix₄ k N) (a : RamanujanSelberg.Ad k) : act b P (a • X) = a • act b P X := by
  cases b
  · simp only [act, Bool.false_eq_true, if_false]; exact smul_mul_assoc a X P
  · simp only [act, if_true]; exact mul_smul_comm a P X
theorem act_nsmul (b : Bool) (P X : AdelicMatrix₄ k N) (m : ℕ) : act b (m • P) X = m • act b P X := by
  cases b
  · simp only [act, Bool.false_eq_true, if_false]; exact mul_smul_comm m X P
  · simp only [act, if_true]; exact smul_mul_assoc m P X
theorem act_sum (b : Bool) {ι : Type} (s : Finset ι) (P : ι → AdelicMatrix₄ k N) (X : AdelicMatrix₄ k N) :
    act b (∑ i ∈ s, P i) X = ∑ i ∈ s, act b (P i) X := by
  cases b <;> simp [act, Finset.sum_mul, Finset.mul_sum]
theorem act_pow (b : Bool) (P X : AdelicMatrix₄ k N) (i j : ℕ) : act b (P ^ i) (act b (P ^ j) X) = act b (P ^ (i + j)) X := by
  cases b
  · simp only [act, Bool.false_eq_true, if_false, mul_assoc, ← pow_add, add_comm j i]
  · simp only [act, if_true, ← mul_assoc, ← pow_add]
theorem act_mul_comm (b : Bool) (P Q X : AdelicMatrix₄ k N) (h : P * Q = Q * P) :
    act b P (act b Q X) = act b (P * Q) X := by
  cases b
  · simp only [act, Bool.false_eq_true, if_false, mul_assoc, h]
  · simp only [act, if_true, ← mul_assoc]
theorem act_cont (b : Bool) (P : AdelicMatrix₄ k N) : Continuous (act b P) := by
  cases b
  · exact continuous_id.matrix_mul continuous_const
  · exact continuous_const.matrix_mul continuous_id

theorem lie_act (b : Bool) {A X : AdelicMatrix₄ k N} (hA : A ∈ Lie c S) (hX : X ∈ Lie c S) : act b A X ∈ Lie c S := by
  cases b
  · exact lie_mul hX hA
  · exact lie_mul hA hX

theorem lie_act_unit (b : Bool) {P X : AdelicMatrix₄ k N} (hA : P - 1 ∈ Lie c S) (hX : X ∈ Lie c S) :
    act b P X ∈ Lie c S := by
  have e : P = 1 + (P - 1) := by abel
  rw [e, act_add_left, act_one]
  exact add_mem hX (lie_act b hA hX)

end ArtinGaloisProofs.StabiliserUnipotent
