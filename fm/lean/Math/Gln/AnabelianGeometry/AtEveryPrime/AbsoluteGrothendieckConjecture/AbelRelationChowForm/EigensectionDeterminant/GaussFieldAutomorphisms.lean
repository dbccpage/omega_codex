import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.EigensectionDeterminant.GaussFieldAutomorphisms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.EigensectionDeterminant.Statement

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.EigensectionDeterminant
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem PowerSeries

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M)

theorem beta_mem_FF_atEveryPrime (a : M.B) : z.β a ∈ z.G.FF := by
  unfold PtAtEveryPrime.β
  exact z.G.FF.sum_mem fun j _ => z.G.FF.mul_mem (theta_mem_FF _ j) (io_mem_FF₂ _ _)
variable {z}

theorem beta_add_of_beta_linear_atEveryPrime (hβ : ∀ a, z.β a = ∑ i, z.G.io (GaussFieldAbelConverse.zc p (a i)) * z.β (Pi.single i 1)) (a b : M.B) :
    z.β (a + b) = z.β a + z.β b := by
  rw [hβ, hβ a, hβ b, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply, map_add, map_add, add_mul]

theorem beta_zero_of_beta_linear_atEveryPrime (hβ : ∀ a, z.β a = ∑ i, z.G.io (GaussFieldAbelConverse.zc p (a i)) * z.β (Pi.single i 1)) :
    z.β 0 = 0 := by
  rw [hβ]; simp

theorem β_sum_atEveryPrime (hβ : ∀ a, z.β a = ∑ i, z.G.io (GaussFieldAbelConverse.zc p (a i)) * z.β (Pi.single i 1)) {ι : Type}
    (s : Finset ι) (a : ι → M.B) : z.β (∑ i ∈ s, a i) = ∑ i ∈ s, z.β (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using beta_zero_of_beta_linear_atEveryPrime hβ
  | @insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, beta_add_of_beta_linear_atEveryPrime hβ, ih]

theorem beta_P_eq_sub_of_eqv_atEveryPrime {x : z.G.CC} {σ : z.G.De} (h : Eqv z.β x (σ.1 x)) : z.β (z.P x σ) = σ.1 x - x := by
  obtain ⟨a, ha⟩ := h
  exact Classical.epsilon_spec (p := fun b => z.β b = σ.1 x - x) ⟨a, by rw [ha]; ring⟩

theorem apply_sum_eq_add_beta_classCocycleSum_atEveryPrime (hβ : ∀ a, z.β a = ∑ i, z.G.io (GaussFieldAbelConverse.zc p (a i)) * z.β (Pi.single i 1))
    {x : Fin M.R → z.G.CC} {i0 : Fin M.R} (h0 : x i0 = 0) {σ : z.G.De}
    (hE : ∀ i, Eqv z.β (x i) (σ.1 (x i))) :
    σ.1 (∑ i, x i) = ∑ i, x i + z.β (classCocycleSumEraseAtEveryPrime z x i0 σ) := by
  unfold classCocycleSumEraseAtEveryPrime
  rw [β_sum_atEveryPrime hβ, Finset.sum_congr rfl fun i _ => beta_P_eq_sub_of_eqv_atEveryPrime (hE i),
    Finset.sum_erase _ (by rw [h0, map_zero, sub_zero]), map_sum, Finset.sum_sub_distrib]
  ring

end

end

end AbsoluteGrothendieck.PointsSpecialisationsForms.EigensectionDeterminant
