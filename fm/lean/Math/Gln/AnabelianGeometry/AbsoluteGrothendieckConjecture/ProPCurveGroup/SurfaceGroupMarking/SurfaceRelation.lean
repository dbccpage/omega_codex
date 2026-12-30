import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.SurfaceGroupMarking.InductiveStepSystem

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open scoped commutatorElement
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights

section
variable {P : Type} [Group P]

theorem mk_gen_mod {k : ℕ} (y y' : Fin k → P) (hy : Subgroup.closure (Set.range y) ⊔ mk_L P 1 = ⊤)
    (h : ∀ i, (y' i)⁻¹ * y i ∈ mk_L P 1) : Subgroup.closure (Set.range y') ⊔ mk_L P 1 = ⊤ := by
  rw [eq_top_iff, ← hy]
  refine sup_le ?_ le_sup_right
  rw [Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  have e : y i = y' i * ((y' i)⁻¹ * y i) := by group
  rw [e]
  exact Subgroup.mul_mem _ (le_sup_left (a := Subgroup.closure (Set.range y')) (Subgroup.subset_closure ⟨i, rfl⟩))
    (le_sup_right (b := mk_L P 1) (h i))

theorem mk_gen_sys {g n : ℕ} (α β α' β' : Fin g → P) (x : Fin n → P) (u : Fin n → P)
    (hy : Subgroup.closure (Set.range (Fin.append (Fin.append α β) x)) ⊔ mk_L P 1 = ⊤)
    (ha : ∀ l, (α l)⁻¹ * α' l ∈ mk_L P 1) (hb : ∀ l, (β l)⁻¹ * β' l ∈ mk_L P 1) :
    Subgroup.closure (Set.range (Fin.append (Fin.append α' β') (fun c => u c * x c * (u c)⁻¹))) ⊔ mk_L P 1 = ⊤ := by
  refine mk_gen_mod _ _ hy fun i => ?_
  refine Fin.addCases (fun i => ?_) (fun c => ?_) i
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) i
    · simp only [Fin.append_left]
      have := inv_mem (ha l)
      rwa [mul_inv_rev, inv_inv] at this
    · simp only [Fin.append_left, Fin.append_right]
      have := inv_mem (hb l)
      rwa [mul_inv_rev, inv_inv] at this
  · simp only [Fin.append_right]
    have e : (u c * x c * (u c)⁻¹)⁻¹ * x c = ⁅u c, (x c)⁻¹⁆ := by
      simp only [commutatorElement_def]; group
    rw [e]
    exact commutator_mem_lowerCentralSeries_succ (j := 0) (Subgroup.mem_top _) _

variable (p : ℕ) [Fact p.Prime]

theorem mk_core [Finite P] (hP : IsPGroup p P) {g n : ℕ} (α β : Fin g → P) (x : Fin n → P)
    (hy : Subgroup.closure (Set.range (Fin.append (Fin.append α β) x)) ⊔ mk_L P 1 = ⊤)
    (hr : rel α β x ∈ mk_L P 2) :
    ∃ (α' β' : Fin g → P) (u : Fin n → P), (∀ l, (α l)⁻¹ * α' l ∈ mk_L P 1) ∧
      (∀ l, (β l)⁻¹ * β' l ∈ mk_L P 1) ∧ rel α' β' (fun c => u c * x c * (u c)⁻¹) = 1 := by
  have claim : ∀ k : ℕ, ∃ (α' β' : Fin g → P) (u : Fin n → P), (∀ l, (α l)⁻¹ * α' l ∈ mk_L P 1) ∧
      (∀ l, (β l)⁻¹ * β' l ∈ mk_L P 1) ∧ rel α' β' (fun c => u c * x c * (u c)⁻¹) ∈ mk_L P (k + 2) := by
    intro k
    induction k with
    | zero =>
      refine ⟨α, β, 1, fun l => by simp [Subgroup.one_mem], fun l => by simp [Subgroup.one_mem], ?_⟩
      have e : (fun c => (1 : Fin n → P) c * x c * ((1 : Fin n → P) c)⁻¹) = x := by funext c; simp
      rw [e]
      exact hr
    | succ k ih =>
      obtain ⟨α', β', u, ha, hb, hw⟩ := ih
      obtain ⟨δ, G, u', hδ, hG, hw'⟩ := exists_rel_mem_lowerCentralSeries_add_two (Nat.le_add_left 1 k) α' β' _
        (mk_gen_sys α β α' β' x u hy ha hb) hw
      have h1 : ∀ {z : P}, z ∈ mk_L P (k + 1) → z ∈ mk_L P 1 :=
        fun hz => (⊤ : Subgroup P).lowerCentralSeries_antitone (Nat.le_add_left 1 k) hz
      refine ⟨fun l => α' l * δ l, fun l => β' l * (G l)⁻¹, fun c => u' c * u c, fun l => ?_, fun l => ?_, ?_⟩
      · rw [← mul_assoc]; exact Subgroup.mul_mem _ (ha l) (h1 (hδ l))
      · rw [← mul_assoc]; exact Subgroup.mul_mem _ (hb l) (inv_mem (h1 (hG l)))
      · have e : (fun c => (u' c * u c) * x c * (u' c * u c)⁻¹) =
            fun c => u' c * (u c * x c * (u c)⁻¹) * (u' c)⁻¹ := by
          funext c; group
        rw [e]
        exact hw'
  obtain ⟨J, hJ⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.1 hP.isNilpotent
  obtain ⟨α', β', u, ha, hb, hw⟩ := claim J
  refine ⟨α', β', u, ha, hb, ?_⟩
  have h2 : rel α' β' (fun c => u c * x c * (u c)⁻¹) ∈ (⊤ : Subgroup P).lowerCentralSeries J :=
    (⊤ : Subgroup P).lowerCentralSeries_antitone (Nat.le_add_right J 2) hw
  rw [hJ] at h2
  exact Subgroup.mem_bot.1 h2

end
end AbsoluteGrothendieck.CurveSurfaceGroup
