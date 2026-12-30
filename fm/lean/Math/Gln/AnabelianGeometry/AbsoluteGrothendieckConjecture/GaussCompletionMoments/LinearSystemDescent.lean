import Mathlib

noncomputable section

theorem mem_subfield_of_unique_kernel_solution {H : Type*} [Field H] (F : Subfield H) {ι : Type*} {m : ℕ}
    (A : ι → Fin m → H) (hA : ∀ i l, A i l ∈ F) (v : Fin m → H) (k : Fin m) (hk : v k = 1)
    (hv : ∀ i, ∑ l, A i l * v l = 0)
    (huniq : ∀ w : Fin m → H, (∀ i, ∑ l, A i l * w l = 0) → w = w k • v) :
    ∀ l, v l ∈ F := by
  classical
  let r : ι → (Fin m → F) := fun i l => ⟨A i l, hA i l⟩
  let U : Submodule F (Fin m → F) := Submodule.span F (Set.range r)
  let φ : (Fin m → F) →ₗ[F] H :=
    { toFun := fun x => ∑ l, (x l : H) * v l
      map_add' := by
        intro x y
        simp only [Pi.add_apply, Subfield.coe_add, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        simp only [Pi.smul_apply, smul_eq_mul, Subfield.coe_mul, RingHom.id_apply,
          Finset.smul_sum, mul_assoc]
        rfl }
  have hφU : U ≤ LinearMap.ker φ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact hv i
  have hφe : φ (fun j => if k = j then 1 else 0) = 1 := by
    change ∑ l, ((if k = l then (1 : F) else 0 : F) : H) * v l = 1
    rw [Finset.sum_eq_single k]
    · simp [hk]
    · intro l _ hl
      simp [Ne.symm hl]
    · simp
  have he : (fun j => if k = j then (1 : F) else 0) ∉ U := by
    intro h
    have h' := hφU h
    rw [LinearMap.mem_ker, hφe] at h'
    exact one_ne_zero h'
  obtain ⟨f, hf, hUf⟩ := Submodule.exists_le_ker_of_lt_top U
    (lt_top_iff_ne_top.mpr (fun h => he (h ▸ Submodule.mem_top)))
  let u : Fin m → F := fun l => f (fun j => if l = j then 1 else 0)
  have hfx : ∀ x, f x = ∑ l, x l * u l := fun x => by
    rw [LinearMap.pi_apply_eq_sum_univ f x]
    rfl
  have hu0 : u ≠ 0 := by
    intro h0
    apply hf
    refine LinearMap.ext fun x => ?_
    rw [hfx, h0]
    simp
  have husol : ∀ i, ∑ l, A i l * (u l : H) = 0 := by
    intro i
    have h1 : f (r i) = 0 := hUf (Submodule.subset_span ⟨i, rfl⟩)
    rw [hfx] at h1
    have h2 := congrArg (fun z : F => (z : H)) h1
    simpa [r] using h2
  have hw := huniq (fun l => (u l : H)) husol
  have hwk : (u k : H) ≠ 0 := by
    intro h0
    apply hu0
    funext l
    have := congrFun hw l
    simp only [Pi.smul_apply, smul_eq_mul, h0, zero_mul] at this
    exact Subtype.ext this
  intro l
  have hl : v l = (u k : H)⁻¹ * (u l : H) := by
    have := congrFun hw l
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [this, ← mul_assoc, inv_mul_cancel₀ hwk, one_mul]
  rw [hl]
  exact F.mul_mem (F.inv_mem (u k).2) (u l).2

end
