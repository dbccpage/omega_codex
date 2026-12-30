import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SurfaceGroupLift.CommutatorProductVariation

namespace AbsoluteGrothendieck.InertiaProjectiveLifting.Lift
open AbsoluteGrothendieck.SenOperatorDepthTwo
open scoped commutatorElement
noncomputable section

variable {Q : Type} [Group Q]
variable (A : Subgroup Q) (hN : A.Normal) (hc : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x)
include hN hc

theorem exists_variationSubgroup : ∀ (g : ℕ) (v : Fin g × Fin 2 → Q), ∃ I : Subgroup Q, I ≤ A ∧
    (∀ m : Fin g × Fin 2 → Q, (∀ i, m i ∈ A) →
      ∃ y ∈ I, w21_x (fun i => m i * v i) = y * w21_x v) ∧
    (∀ y ∈ I, ∃ m : Fin g × Fin 2 → Q, (∀ i, m i ∈ A) ∧
      w21_x (fun i => m i * v i) = y * w21_x v) ∧
    (∀ i : Fin g, ∃ P : Q, ∀ u ∈ A,
      ⁅u, P * (v (i, 0) * v (i, 1) * (v (i, 0))⁻¹) * P⁻¹⁆ ∈ I ∧
      ⁅u, P * (⁅v (i, 0), v (i, 1)⁆ * (v (i, 0))⁻¹) * P⁻¹⁆ ∈ I) := by
  intro g
  induction g with
  | zero =>
    intro v
    refine ⟨⊥, bot_le, fun m _ => ⟨1, Subgroup.one_mem _, ?_⟩, fun y hy => ⟨fun _ => 1, fun _ => A.one_mem, ?_⟩,
      fun i => i.elim0⟩
    · simp [commutatorProduct_zero]
    · rw [Subgroup.mem_bot] at hy
      simp [commutatorProduct_zero, hy]
  | succ g ih =>
    intro v
    obtain ⟨I', hI', h1, h2, h3⟩ := ih (fun i : Fin g × Fin 2 => v (i.1.succ, i.2))
    set a := v (0, 0) with ha
    set b := v (0, 1) with hb
    set c := ⁅a, b⁆ with hcdef
    set X' := w21_x (fun i : Fin g × Fin 2 => v (i.1.succ, i.2)) with hX'
    have hX : w21_x v = c * X' := commutatorProduct_succ v
    let J : Subgroup Q := I'.map (MulAut.conj c).toMonoidHom
    have hJ : J ≤ A := by
      rintro _ ⟨y, hy, rfl⟩
      exact hN.conj_mem _ (hI' hy) c
    have hJm : ∀ y ∈ I', c * y * c⁻¹ ∈ J := fun y hy => ⟨y, hy, rfl⟩
    let I1 : Subgroup Q := abelianSubgroupProduct A hc (commutatorsWith A hN hc (a * b * a⁻¹)) (commutatorsWith A hN hc (c * a⁻¹))
      (commutatorsWith_le A hN hc _) (commutatorsWith_le A hN hc _)
    have hI1 : I1 ≤ A := abelianSubgroupProduct_le A hc _ _ _ _
    refine ⟨abelianSubgroupProduct A hc I1 J hI1 hJ, abelianSubgroupProduct_le A hc _ _ _ _, ?_, ?_, ?_⟩
    · intro m hm
      obtain ⟨y', hy', e'⟩ := h1 (fun i : Fin g × Fin 2 => m (i.1.succ, i.2)) (fun i => hm _)
      refine ⟨⁅m (0, 0), a * b * a⁻¹⁆ * ⁅a * m (0, 1) * a⁻¹, c * a⁻¹⁆ * (c * y' * c⁻¹),
        ⟨_, ⟨_, ⟨_, hm _, rfl⟩, _, ⟨_, hN.conj_mem _ (hm (0, 1)) a, rfl⟩, rfl⟩, _, hJm y' hy', rfl⟩, ?_⟩
      rw [commutatorProduct_succ (fun i => m i * v i), hX]
      have e2 : w21_x (fun i : Fin g × Fin 2 => m (i.1.succ, i.2) * v (i.1.succ, i.2)) = y' * X' := e'
      rw [e2]
      have e3 : ⁅m (0, 0) * v (0, 0), m (0, 1) * v (0, 1)⁆ =
          ⁅m (0, 0), a * b * a⁻¹⁆ * ⁅a * m (0, 1) * a⁻¹, c * a⁻¹⁆ * c :=
        commutator_mul_mul_of_mem_abelian A hN hc (hm (0, 0)) (hm (0, 1)) a b
      rw [e3]
      group
    · rintro _ ⟨_, ⟨_, ⟨u, hu, rfl⟩, _, ⟨u', hu', rfl⟩, rfl⟩, _, ⟨y', hy', rfl⟩, rfl⟩
      obtain ⟨m', hm', e'⟩ := h2 y' hy'
      let m : Fin (g + 1) × Fin 2 → Q := fun i =>
        Fin.cases (motive := fun _ => Q) (if i.2 = 0 then u else a⁻¹ * u' * a) (fun j => m' (j, i.2)) i.1
      have m00 : m (0, 0) = u := rfl
      have m01 : m (0, 1) = a⁻¹ * u' * a := rfl
      have ms : ∀ i : Fin g × Fin 2, m (i.1.succ, i.2) = m' i := fun i => rfl
      have hu'' : a⁻¹ * u' * a ∈ A := by
        have := hN.conj_mem _ hu' a⁻¹
        rwa [inv_inv] at this
      refine ⟨m, ?_, ?_⟩
      · rintro ⟨i, j⟩
        refine Fin.cases ?_ (fun k => ?_) i
        · show (if j = 0 then u else a⁻¹ * u' * a) ∈ A
          split_ifs
          · exact hu
          · exact hu''
        · exact hm' (k, j)
      · rw [commutatorProduct_succ (fun i => m i * v i), hX]
        have e2 : w21_x (fun i : Fin g × Fin 2 => m (i.1.succ, i.2) * v (i.1.succ, i.2)) = y' * X' := by
          simp only [ms]; exact e'
        rw [e2]
        have e3 : ⁅m (0, 0) * v (0, 0), m (0, 1) * v (0, 1)⁆ =
            ⁅u, a * b * a⁻¹⁆ * ⁅u', c * a⁻¹⁆ * c := by
          rw [m00, m01, ← ha, ← hb, commutator_mul_mul_of_mem_abelian A hN hc hu hu'' a b]
          have : a * (a⁻¹ * u' * a) * a⁻¹ = u' := by group
          rw [this]
        rw [e3]
        show _ = ⁅u, a * b * a⁻¹⁆ * ⁅u', c * a⁻¹⁆ * (c * y' * c⁻¹) * (c * X')
        group
    · intro i
      refine Fin.cases ?_ (fun k => ?_) i
      · refine ⟨1, fun u hu => ⟨⟨_, ⟨_, ⟨u, hu, rfl⟩, 1, Subgroup.one_mem _, rfl⟩, 1, Subgroup.one_mem _, ?_⟩,
          ⟨_, ⟨1, Subgroup.one_mem _, _, ⟨u, hu, rfl⟩, rfl⟩, 1, Subgroup.one_mem _, ?_⟩⟩⟩
        · simp only [one_mul, inv_one, mul_one]; try rfl
        · simp only [one_mul, inv_one, mul_one]; try rfl
      · obtain ⟨P', hP'⟩ := h3 k
        refine ⟨c * P', fun u hu => ?_⟩
        have hu2 : c⁻¹ * u * c ∈ A := by
          have := hN.conj_mem _ hu c⁻¹
          rwa [inv_inv] at this
        obtain ⟨q1, q2⟩ := hP' _ hu2
        refine ⟨⟨1, Subgroup.one_mem _, _, hJm _ q1, ?_⟩, ⟨1, Subgroup.one_mem _, _, hJm _ q2, ?_⟩⟩
        · simp only [commutatorElement_def]; group
        · simp only [commutatorElement_def]; group

end
end AbsoluteGrothendieck.InertiaProjectiveLifting.Lift
