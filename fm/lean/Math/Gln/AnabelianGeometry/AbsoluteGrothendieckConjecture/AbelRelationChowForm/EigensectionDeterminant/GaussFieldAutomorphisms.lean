import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.EigensectionDeterminant.NormalisedSolution

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.EigensectionDeterminant
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {g : ℕ} (G : GaussField₂ p g)

theorem mem_FF_of_mem_constants₂ {a : G.CC} (ha : a ∈ G.C') : a ∈ G.FF := by
  have h : a ∈ (G.FF : Set G.CC) := by
    rw [G.FF_eq]; exact subset_closure (Subfield.subset_closure (Or.inl ha))
  exact h

theorem theta_mem_FF (j : Fin g) : G.θ j ∈ G.FF := by
  have h : G.θ j ∈ (G.FF : Set G.CC) := by
    rw [G.FF_eq]; exact subset_closure (Subfield.subset_closure (Or.inr ⟨j, rfl⟩))
  exact h

theorem io_mem_FF₂ (a : ℂ_[p]) : G.io a ∈ G.FF := mem_FF_of_mem_constants₂ G ((G.memIffMemRangeEmbedding _).2 ⟨a, rfl⟩)

def gaussAutRingHom (σ : G.De) : G.CC →+* G.CC := (σ.1 : G.CC ≃+* G.CC).toRingHom

theorem gaussAutRingHom_apply (σ : G.De) (a : G.CC) : gaussAutRingHom G σ a = σ.1 a := rfl

theorem gaussAutRingHom_norm (σ : G.De) (a : G.CC) : ‖gaussAutRingHom G σ a‖ = ‖a‖ := σ.2.1 a

theorem gaussAutRingHom_apply_of_mem_FF (σ : G.De) {a : G.CC} (ha : a ∈ G.FF) : gaussAutRingHom G σ a = a := σ.2.2 a ha

theorem map_gaussAutRingHom_of_coeff_mem_FF (σ : G.De) {f : PowerSeries G.CC} (hf : ∀ n, coeff n f ∈ G.FF) :
    PowerSeries.map (gaussAutRingHom G σ) f = f := by
  ext n
  rw [coeff_map, gaussAutRingHom_apply_of_mem_FF G σ (hf n)]

end

section
variable {X : Ctx p} {M : Mod X} (z : Pt M)

theorem beta_mem_FF (a : M.B) : z.β a ∈ z.G.FF := by
  unfold Pt.β
  exact z.G.FF.sum_mem fun j _ => z.G.FF.mul_mem (theta_mem_FF _ j) (io_mem_FF₂ _ _)

variable {z}
theorem beta_add_of_beta_linear (hβ : ∀ a, z.β a = ∑ i, z.G.io (GaussFieldAbelConverse.zc p (a i)) * z.β (Pi.single i 1)) (a b : M.B) :
    z.β (a + b) = z.β a + z.β b := by
  rw [hβ, hβ a, hβ b, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply, map_add, map_add, add_mul]

theorem beta_zero_of_beta_linear (hβ : ∀ a, z.β a = ∑ i, z.G.io (GaussFieldAbelConverse.zc p (a i)) * z.β (Pi.single i 1)) :
    z.β 0 = 0 := by
  rw [hβ]; simp

theorem β_sum (hβ : ∀ a, z.β a = ∑ i, z.G.io (GaussFieldAbelConverse.zc p (a i)) * z.β (Pi.single i 1)) {ι : Type}
    (s : Finset ι) (a : ι → M.B) : z.β (∑ i ∈ s, a i) = ∑ i ∈ s, z.β (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using beta_zero_of_beta_linear hβ
  | @insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, beta_add_of_beta_linear hβ, ih]

theorem beta_P_eq_sub_of_eqv {x : z.G.CC} {σ : z.G.De} (h : Eqv z.β x (σ.1 x)) : z.β (z.P x σ) = σ.1 x - x := by
  obtain ⟨a, ha⟩ := h
  exact Classical.epsilon_spec (p := fun b => z.β b = σ.1 x - x) ⟨a, by rw [ha]; ring⟩

theorem apply_sum_eq_add_beta_classCocycleSum (hβ : ∀ a, z.β a = ∑ i, z.G.io (GaussFieldAbelConverse.zc p (a i)) * z.β (Pi.single i 1))
    {x : Fin M.R → z.G.CC} {i0 : Fin M.R} (h0 : x i0 = 0) {σ : z.G.De}
    (hE : ∀ i, Eqv z.β (x i) (σ.1 (x i))) :
    σ.1 (∑ i, x i) = ∑ i, x i + z.β (classCocycleSumErase z x i0 σ) := by
  unfold classCocycleSumErase
  rw [β_sum hβ, Finset.sum_congr rfl fun i _ => beta_P_eq_sub_of_eqv (hE i),
    Finset.sum_erase _ (by rw [h0, map_zero, sub_zero]), map_sum, Finset.sum_sub_distrib]
  ring

end
end
end AbsoluteGrothendieck.PointsSpecialisationsForms.EigensectionDeterminant
