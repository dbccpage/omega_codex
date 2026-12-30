import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Examples.Statement

namespace AbsoluteGrothendieck.ResiduesAndForms.C.NondegenerateWitnesses

def orderTwoGroup : Type := ℤˣ

instance : CommGroup orderTwoGroup := inferInstanceAs (CommGroup ℤˣ)
instance : DecidableEq orderTwoGroup := inferInstanceAs (DecidableEq ℤˣ)
instance : Fintype orderTwoGroup := inferInstanceAs (Fintype ℤˣ)

def orderTwoElement : orderTwoGroup := (-1 : ℤˣ)

theorem existsCocycleDescentData_cases (σ : orderTwoGroup) : σ = 1 ∨ σ = orderTwoElement := Int.units_eq_one_or σ

theorem orderTwoElement_ne_one : orderTwoElement ≠ 1 := by
  show (-1 : ℤˣ) ≠ 1
  decide

theorem orderTwoElement_mul_self : orderTwoElement * orderTwoElement = 1 := by
  show (-1 : ℤˣ) * (-1) = 1
  decide

def orderTwoCoordPerm (σ : orderTwoGroup) : Fin 2 → Fin 2 := if σ = 1 then id else Equiv.swap 0 1

theorem orderTwoCoordPerm_mul (σ τ : orderTwoGroup) (i : Fin 2) :
    orderTwoCoordPerm (σ * τ) i = orderTwoCoordPerm τ (orderTwoCoordPerm σ i) := by
  rcases existsCocycleDescentData_cases σ with rfl | rfl <;> rcases existsCocycleDescentData_cases τ with rfl | rfl <;>
    fin_cases i <;> simp [orderTwoCoordPerm, orderTwoElement_mul_self, orderTwoElement_ne_one]

instance existsCocycleDescentData_act : MulSemiringAction orderTwoGroup (Fin 2 → ℚ_[2]) where
  smul σ x := fun i => x (orderTwoCoordPerm σ i)
  one_smul x := funext fun i => congrArg x (by simp [orderTwoCoordPerm])
  mul_smul σ τ x := funext fun i => congrArg x (orderTwoCoordPerm_mul σ τ i)
  smul_zero σ := rfl
  smul_add σ x y := rfl
  smul_one σ := rfl
  smul_mul σ x y := rfl

theorem existsCocycleDescentData_smul (σ : orderTwoGroup) (x : Fin 2 → ℚ_[2]) :
    σ • x = fun i => x (orderTwoCoordPerm σ i) := rfl

theorem existsCocycleDescentData_norm (σ : orderTwoGroup) (x : Fin 2 → ℚ_[2]) : ‖σ • x‖ = ‖x‖ := by
  rw [existsCocycleDescentData_smul]
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i => norm_le_pi_norm x _
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    have h : ∃ j, orderTwoCoordPerm σ j = i := by
      rcases existsCocycleDescentData_cases σ with rfl | rfl
      · exact ⟨i, by simp [orderTwoCoordPerm]⟩
      · exact ⟨Equiv.swap 0 1 i, by simp [orderTwoCoordPerm, orderTwoElement_ne_one]⟩
    obtain ⟨j, rfl⟩ := h
    exact norm_le_pi_norm (fun i => x (orderTwoCoordPerm σ i)) j

theorem existsCocycleDescentData_two : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by
  have h := Padic.norm_p (p := 2)
  simpa using h

theorem existsCocycleDescentData_three : ‖(3 : ℚ_[2])‖ = 1 := by
  have h : ‖((3 : ℕ) : ℚ_[2])‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr (by norm_num)
  simpa using h

noncomputable def orderTwoCocycle (σ : orderTwoGroup) : Fin 2 → ℚ_[2] :=
  if σ = 1 then 1 else fun i => if i = 0 then 3⁻¹ else 3

theorem existsCocycleDescentData_thm :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : CompactSpace G) (_ : TotallyDisconnectedSpace G)
      (M : Type) (_ : NormedRing M) (_ : NormOneClass M) (_ : IsUltrametricDist M)
      (_ : CompleteSpace M) (_ : MulSemiringAction G M) (C₁ ε : ℝ) (U : G → M),
      (∀ (g : G) (x : M), ‖g • x‖ = ‖x‖) ∧
      (∀ H : Subgroup G, IsOpen (H : Set G) → H.Normal →
        ∃ α : M, α ∈ Subring.center M ∧ (∀ h ∈ H, h • α = α) ∧ ‖α‖ ≤ C₁ ∧
          ∃ Q : Finset G, (∀ g : G, ∃! q, q ∈ Q ∧ q⁻¹ * g ∈ H) ∧ ∑ q ∈ Q, q • α = 1) ∧
      Continuous U ∧ (∀ σ τ, U (σ * τ) = U σ * σ • U τ) ∧ (∀ σ, ‖U σ - 1‖ ≤ ε) ∧
      0 ≤ ε ∧ C₁ * ε < 1 ∧ (∃ σ, U σ ≠ 1) ∧ ∃ (g : G) (x : M), g • x ≠ x := by
  let tG : TopologicalSpace orderTwoGroup := ⊥
  have : DiscreteTopology orderTwoGroup := ⟨rfl⟩
  have hTG : IsTopologicalGroup orderTwoGroup :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  refine ⟨orderTwoGroup, inferInstance, tG, hTG, inferInstance, inferInstance, Fin 2 → ℚ_[2],
    inferInstance, inferInstance, inferInstance, inferInstance, existsCocycleDescentData_act, 1, 2⁻¹, orderTwoCocycle,
    existsCocycleDescentData_norm, ?_, continuous_of_discreteTopology, ?_, ?_,
    by norm_num, by norm_num, ⟨orderTwoElement, ?_⟩, ⟨orderTwoElement, fun i => if i = 0 then 1 else 0, ?_⟩⟩
  · intro H _ _
    by_cases hH : orderTwoElement ∈ H
    · refine ⟨1, Subring.one_mem _, fun h _ => smul_one h, by simp, {1}, ?_, by simp⟩
      intro g
      refine ⟨1, ⟨Finset.mem_singleton_self _, ?_⟩, fun q hq => Finset.mem_singleton.mp hq.1⟩
      rcases existsCocycleDescentData_cases g with rfl | rfl
      · simp
      · simpa using hH
    · have hH1 : ∀ h ∈ H, h = 1 := fun h hh => by
        rcases existsCocycleDescentData_cases h with rfl | rfl
        · rfl
        · exact absurd hh hH
      refine ⟨fun i => if i = 0 then 1 else 0, Subring.mem_center_iff.mpr fun g => mul_comm _ _,
        fun h hh => by rw [hH1 h hh, one_smul], ?_, {1, orderTwoElement}, ?_, ?_⟩
      · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
        fin_cases i <;> simp
      · intro g
        refine ⟨g, ⟨?_, by simp⟩, fun q hq => ?_⟩
        · rcases existsCocycleDescentData_cases g with rfl | rfl <;> simp
        · have := hH1 _ hq.2
          rw [inv_mul_eq_one] at this
          exact this
      · rw [Finset.sum_pair orderTwoElement_ne_one.symm, existsCocycleDescentData_smul, existsCocycleDescentData_smul]
        funext i
        fin_cases i <;> simp [orderTwoCoordPerm, orderTwoElement_ne_one]
  · intro σ τ
    rw [existsCocycleDescentData_smul]
    rcases existsCocycleDescentData_cases σ with rfl | rfl <;>
    rcases existsCocycleDescentData_cases τ with rfl | rfl <;>
    funext i <;> fin_cases i <;> simp [orderTwoCocycle, orderTwoCoordPerm, orderTwoElement_ne_one, orderTwoElement_mul_self]
  · intro σ
    rcases existsCocycleDescentData_cases σ with rfl | rfl
    · simp [orderTwoCocycle]
    · refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
      fin_cases i
      · show ‖(3⁻¹ : ℚ_[2]) - 1‖ ≤ 2⁻¹
        have h : (3⁻¹ : ℚ_[2]) - 1 = -(2 * 3⁻¹) := by ring
        rw [h, norm_neg, norm_mul, norm_inv, existsCocycleDescentData_two, existsCocycleDescentData_three]
        norm_num
      · show ‖(3 : ℚ_[2]) - 1‖ ≤ 2⁻¹
        have h : (3 : ℚ_[2]) - 1 = 2 := by norm_num
        rw [h, existsCocycleDescentData_two]
  · intro h
    have := congrFun h 1
    simp [orderTwoCocycle, orderTwoElement_ne_one] at this
  · rw [existsCocycleDescentData_smul]
    intro h
    have := congrFun h 0
    simp [orderTwoCoordPerm, orderTwoElement_ne_one] at this

example : existsCocycleDescentData := @existsCocycleDescentData_thm

end AbsoluteGrothendieck.ResiduesAndForms.C.NondegenerateWitnesses
