import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.Statement

namespace AbsoluteGrothendieck.InertiaProjectiveLifting.Lift
open AbsoluteGrothendieck.SenOperatorDepthTwo
open scoped commutatorElement
noncomputable section

variable {Q : Type} [Group Q]

theorem commutatorProduct_succ {g : ℕ} (v : Fin (g + 1) × Fin 2 → Q) :
    w21_x v = ⁅v (0, 0), v (0, 1)⁆ * w21_x (fun i : Fin g × Fin 2 => v (i.1.succ, i.2)) := by
  simp only [w21_x, List.finRange_succ, List.map_cons, List.prod_cons, List.map_map,
    commutatorElement_def]
  rfl

theorem commutatorProduct_zero (v : Fin 0 × Fin 2 → Q) : w21_x v = 1 := by
  simp [w21_x]

theorem map_commutatorProduct {Q' : Type} [Group Q'] (φ : Q →* Q') {g : ℕ} (v : Fin g × Fin 2 → Q) :
    φ (w21_x v) = w21_x (fun i => φ (v i)) := by
  simp only [w21_x, map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp

variable (A : Subgroup Q) (hN : A.Normal) (hc : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x)
include hN hc

theorem commutator_mul_left_of_mem_abelian {u u' : Q} (hu : u ∈ A) (hu' : u' ∈ A) (h : Q) :
    ⁅u * u', h⁆ = ⁅u, h⁆ * ⁅u', h⁆ := by
  have m1 : h * u⁻¹ * h⁻¹ ∈ A := hN.conj_mem _ (A.inv_mem hu) h
  have m2 : h * u'⁻¹ * h⁻¹ ∈ A := hN.conj_mem _ (A.inv_mem hu') h
  calc ⁅u * u', h⁆ = u * u' * ((h * u'⁻¹ * h⁻¹) * (h * u⁻¹ * h⁻¹)) := by
        simp only [commutatorElement_def]; group
    _ = u * u' * ((h * u⁻¹ * h⁻¹) * (h * u'⁻¹ * h⁻¹)) := by rw [hc _ m2 _ m1]
    _ = u * (u' * (h * u⁻¹ * h⁻¹)) * (h * u'⁻¹ * h⁻¹) := by group
    _ = u * ((h * u⁻¹ * h⁻¹) * u') * (h * u'⁻¹ * h⁻¹) := by rw [hc _ hu' _ m1]
    _ = ⁅u, h⁆ * ⁅u', h⁆ := by simp only [commutatorElement_def]; group

theorem commutator_mem_abelian_normal {u : Q} (hu : u ∈ A) (h : Q) : ⁅u, h⁆ ∈ A := by
  have m1 : h * u⁻¹ * h⁻¹ ∈ A := hN.conj_mem _ (A.inv_mem hu) h
  have : ⁅u, h⁆ = u * (h * u⁻¹ * h⁻¹) := by simp only [commutatorElement_def]; group
  rw [this]; exact A.mul_mem hu m1

theorem commutator_mul_right_eq_of_mem_abelian {u w : Q} (hu : u ∈ A) (hw : w ∈ A) (h : Q) :
    ⁅u, w * h⁆ = ⁅u, h⁆ := by
  have m1 : h * u⁻¹ * h⁻¹ ∈ A := hN.conj_mem _ (A.inv_mem hu) h
  calc ⁅u, w * h⁆ = u * (w * (h * u⁻¹ * h⁻¹)) * w⁻¹ := by
        simp only [commutatorElement_def]; group
    _ = u * ((h * u⁻¹ * h⁻¹) * w) * w⁻¹ := by rw [hc _ hw _ m1]
    _ = ⁅u, h⁆ := by simp only [commutatorElement_def]; group

theorem commutator_mul_mul_of_mem_abelian {u n : Q} (hu : u ∈ A) (hn : n ∈ A) (a b : Q) :
    ⁅u * a, n * b⁆ = ⁅u, a * b * a⁻¹⁆ * ⁅a * n * a⁻¹, ⁅a, b⁆ * a⁻¹⁆ * ⁅a, b⁆ := by
  have e1 : ⁅u * a, n * b⁆ = ⁅u, (a * n * a⁻¹) * (a * b * a⁻¹)⁆ *
      (⁅a * n * a⁻¹, ⁅a, b⁆ * a⁻¹⁆ * ⁅a, b⁆) := by
    simp only [commutatorElement_def]; group
  rw [e1, commutator_mul_right_eq_of_mem_abelian A hN hc hu (hN.conj_mem _ hn a), mul_assoc ⁅u, a * b * a⁻¹⁆]

def commutatorsWith (h : Q) : Subgroup Q where
  carrier := {y | ∃ u ∈ A, y = ⁅u, h⁆}
  mul_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨u', hu', rfl⟩
    exact ⟨u * u', A.mul_mem hu hu', (commutator_mul_left_of_mem_abelian A hN hc hu hu' h).symm⟩
  one_mem' := ⟨1, A.one_mem, by simp⟩
  inv_mem' := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨u⁻¹, A.inv_mem hu, ?_⟩
    have := commutator_mul_left_of_mem_abelian A hN hc hu (A.inv_mem hu) h
    rw [mul_inv_cancel, commutatorElement_one_left] at this
    exact inv_eq_of_mul_eq_one_right this.symm

theorem commutatorsWith_le (h : Q) : commutatorsWith A hN hc h ≤ A := by
  rintro _ ⟨u, hu, rfl⟩
  exact commutator_mem_abelian_normal A hN hc hu h

omit hN in
def abelianSubgroupProduct (I J : Subgroup Q) (hI : I ≤ A) (hJ : J ≤ A) : Subgroup Q where
  carrier := {y | ∃ n ∈ I, ∃ z ∈ J, y = n * z}
  mul_mem' := by
    rintro _ _ ⟨n, hn, z, hz, rfl⟩ ⟨n', hn', z', hz', rfl⟩
    refine ⟨n * n', I.mul_mem hn hn', z * z', J.mul_mem hz hz', ?_⟩
    calc n * z * (n' * z') = n * (z * n') * z' := by group
      _ = n * (n' * z) * z' := by rw [hc _ (hJ hz) _ (hI hn')]
      _ = n * n' * (z * z') := by group
  one_mem' := ⟨1, I.one_mem, 1, J.one_mem, by simp⟩
  inv_mem' := by
    rintro _ ⟨n, hn, z, hz, rfl⟩
    refine ⟨n⁻¹, I.inv_mem hn, z⁻¹, J.inv_mem hz, ?_⟩
    rw [mul_inv_rev, hc _ (A.inv_mem (hJ hz)) _ (A.inv_mem (hI hn))]

omit hN in
theorem abelianSubgroupProduct_le (I J : Subgroup Q) (hI : I ≤ A) (hJ : J ≤ A) :
    abelianSubgroupProduct A hc I J hI hJ ≤ A := by
  rintro _ ⟨n, hn, z, hz, rfl⟩
  exact A.mul_mem (hI hn) (hJ hz)

end
end AbsoluteGrothendieck.InertiaProjectiveLifting.Lift
