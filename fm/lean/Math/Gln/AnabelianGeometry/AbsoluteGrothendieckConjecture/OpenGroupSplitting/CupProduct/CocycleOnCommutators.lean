import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Statement

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.CupProductCocycle

variable {G A : Type} [Group G] [CommRing A]

theorem cup_hom1 {ψ : G → A} (ha : ∀ u v, ψ (u * v) = ψ u + ψ v) : ψ 1 = 0 := by
  have h := ha 1 1
  rw [mul_one] at h
  linear_combination -h

theorem cup_homInv {ψ : G → A} (ha : ∀ u v, ψ (u * v) = ψ u + ψ v) (a : G) : ψ a⁻¹ = -ψ a := by
  have h := ha a a⁻¹
  rw [mul_inv_cancel, cup_hom1 ha] at h
  linear_combination -h

theorem additive_commutator_eq_zero {ψ : G → A} (ha : ∀ u v, ψ (u * v) = ψ u + ψ v) (a b : G) :
    ψ (a * b * a⁻¹ * b⁻¹) = 0 := by
  rw [ha, ha, ha, cup_homInv ha, cup_homInv ha]
  ring

theorem cup_kill {ψ : G → A} (ha : ∀ u v, ψ (u * v) = ψ u + ψ v) :
    ∀ {g : ℕ} (α β : Fin g → G), ψ (List.ofFn fun i => α i * β i * (α i)⁻¹ * (β i)⁻¹).prod = 0
  | 0, _, _ => by simp [cup_hom1 ha]
  | g + 1, α, β => by
    rw [List.ofFn_succ, List.prod_cons, ha, additive_commutator_eq_zero ha, cup_kill ha (fun i => α i.succ)
      (fun i => β i.succ), add_zero]

theorem cup_m1 {ψ ψ' m : G → A} (ha : ∀ u v, ψ (u * v) = ψ u + ψ v)
    (hm : ∀ u v, m (u * v) = m u + m v + ψ u * ψ' v) : m 1 = 0 := by
  have h := hm 1 1
  rw [mul_one, cup_hom1 ha] at h
  linear_combination -h

theorem cup_mInv {ψ ψ' m : G → A} (ha : ∀ u v, ψ (u * v) = ψ u + ψ v)
    (ha' : ∀ u v, ψ' (u * v) = ψ' u + ψ' v)
    (hm : ∀ u v, m (u * v) = m u + m v + ψ u * ψ' v) (a : G) :
    m a⁻¹ = ψ a * ψ' a - m a := by
  have h := hm a a⁻¹
  rw [mul_inv_cancel, cup_m1 ha hm, cup_homInv ha'] at h
  linear_combination -h

theorem cup_comm {ψ ψ' m : G → A} (ha : ∀ u v, ψ (u * v) = ψ u + ψ v)
    (ha' : ∀ u v, ψ' (u * v) = ψ' u + ψ' v)
    (hm : ∀ u v, m (u * v) = m u + m v + ψ u * ψ' v) (a b : G) :
    m (a * b * a⁻¹ * b⁻¹) = ψ a * ψ' b - ψ b * ψ' a := by
  simp only [hm, ha, cup_mInv ha ha' hm, cup_homInv ha, cup_homInv ha']
  ring

theorem cup_prod {ψ ψ' m : G → A} (ha : ∀ u v, ψ (u * v) = ψ u + ψ v)
    (ha' : ∀ u v, ψ' (u * v) = ψ' u + ψ' v)
    (hm : ∀ u v, m (u * v) = m u + m v + ψ u * ψ' v) :
    ∀ {g : ℕ} (α β : Fin g → G), m (List.ofFn fun i => α i * β i * (α i)⁻¹ * (β i)⁻¹).prod =
      ∑ i, (ψ (α i) * ψ' (β i) - ψ (β i) * ψ' (α i))
  | 0, _, _ => by simp [cup_m1 ha hm]
  | g + 1, α, β => by
    rw [List.ofFn_succ, List.prod_cons, hm, additive_commutator_eq_zero ha, zero_mul, add_zero, cup_comm ha ha' hm,
      cup_prod ha ha' hm (fun i => α i.succ) (fun i => β i.succ), Fin.sum_univ_succ]

theorem prod_commutators_mul_eq_one_of_rel {g : ℕ} (α β : Fin g → G) (y : Fin 1 → G) (h : AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel α β y = 1) :
    (List.ofFn fun i => α i * β i * (α i)⁻¹ * (β i)⁻¹).prod * y 0 = 1 := by
  unfold AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel at h
  simpa using h

theorem additive_cusp_eq_zero_of_rel {ψ : G → A} (ha : ∀ u v, ψ (u * v) = ψ u + ψ v) {g : ℕ} (α β : Fin g → G)
    (y : Fin 1 → G) (h : AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel α β y = 1) : ψ (y 0) = 0 := by
  have e := congrArg ψ (prod_commutators_mul_eq_one_of_rel α β y h)
  rw [ha, cup_kill ha, zero_add, cup_hom1 ha] at e
  exact e

theorem cupCocycle_cusp_eq_neg_sum {ψ ψ' m : G → A} (ha : ∀ u v, ψ (u * v) = ψ u + ψ v)
    (ha' : ∀ u v, ψ' (u * v) = ψ' u + ψ' v)
    (hm : ∀ u v, m (u * v) = m u + m v + ψ u * ψ' v) {g : ℕ} (α β : Fin g → G)
    (y : Fin 1 → G) (h : AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel α β y = 1) :
    m (y 0) = -∑ i, (ψ (α i) * ψ' (β i) - ψ (β i) * ψ' (α i)) := by
  have e := congrArg m (prod_commutators_mul_eq_one_of_rel α β y h)
  rw [hm, cup_prod ha ha' hm, cup_kill ha, zero_mul, add_zero, cup_m1 ha hm] at e
  linear_combination e

theorem cup_conj {ψ ψ' m : G → A} (ha : ∀ u v, ψ (u * v) = ψ u + ψ v)
    (ha' : ∀ u v, ψ' (u * v) = ψ' u + ψ' v)
    (hm : ∀ u v, m (u * v) = m u + m v + ψ u * ψ' v) {x : G} (hx : ψ x = 0) (hx' : ψ' x = 0)
    (t : G) : m (t * x * t⁻¹) = m x := by
  rw [hm, hm, ha, hx, hx', cup_mInv ha ha' hm, cup_homInv ha']
  ring

end AbsoluteGrothendieck.SenSplittingMarkedGroup.CupProductCocycle
