import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.Statement

namespace AbsoluteGrothendieck.W83.GenusFunctionFields
open Module

theorem dual_apply_eq_sum_single {Ω : Type} [Field Ω] {m : ℕ} (F : Module.Dual Ω (Fin m → Ω)) (x : Fin m → Ω) :
    F x = ∑ i, F (Pi.single i 1) * x i := by
  have hx : x = ∑ i, x i • (Pi.single i (1 : Ω) : Fin m → Ω) := by
    ext j; simp [Pi.single_apply]
  conv_lhs => rw [hx]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem mem_span_of_annihilator_multiple {Ω : Type} [Field Ω] {m : ℕ} (S : Set (Fin m → Ω)) (θ : Fin m → Ω)
    (h : ∀ w : Fin m → Ω, (∀ u ∈ S, ∑ i, w i * u i = 0) → ∃ c : Ω, ∀ i, w i = c * θ i)
    (u : Fin m → Ω) (hu : ∑ i, θ i * u i = 0) : u ∈ Submodule.span Ω S := by
  by_contra hn
  obtain ⟨F, hF1, hF2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  obtain ⟨c, hc⟩ := h (fun i => F (Pi.single i 1)) (fun u' hu' => by
    rw [← dual_apply_eq_sum_single]
    have : F u' ∈ (Submodule.span Ω S).map F := Submodule.mem_map_of_mem (Submodule.subset_span hu')
    rw [hF2, Submodule.mem_bot] at this
    exact this)
  apply hF1
  rw [dual_apply_eq_sum_single]
  simp_rw [hc, mul_assoc, ← Finset.mul_sum, hu, mul_zero]

theorem finrank_span_add_one_le_of_hyperplane {Ω : Type} [Field Ω] {m : ℕ} (S : Set (Fin m → Ω)) (θ : Fin m → Ω) (i0 : Fin m)
    (h0 : θ i0 ≠ 0) (hS : ∀ u ∈ S, ∑ i, θ i * u i = 0) : finrank Ω (Submodule.span Ω S) + 1 ≤ m := by
  let L : (Fin m → Ω) →ₗ[Ω] Ω :=
    { toFun := fun u => ∑ i, θ i * u i
      map_add' := fun x y => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring) }
  have h1 : Submodule.span Ω S ≤ LinearMap.ker L :=
    Submodule.span_le.mpr (fun u hu => LinearMap.mem_ker.mpr (hS u hu))
  have h2 := LinearMap.finrank_range_add_finrank_ker L
  have h3 : LinearMap.range L ≠ ⊥ := by
    intro h
    have : L (Pi.single i0 1) ∈ LinearMap.range L := LinearMap.mem_range_self L _
    rw [h, Submodule.mem_bot] at this
    apply h0
    have e : L (Pi.single i0 1) = θ i0 := by
      show ∑ i, θ i * (Pi.single i0 (1 : Ω) : Fin m → Ω) i = θ i0
      simp [Pi.single_apply]
    rw [← e]; exact this
  have h4 : 0 < finrank Ω (LinearMap.range L) :=
    Nat.pos_of_ne_zero (fun h => h3 (Submodule.finrank_eq_zero.mp h))
  have h5 := Submodule.finrank_mono h1
  rw [Module.finrank_fin_fun] at h2
  omega

end AbsoluteGrothendieck.W83.GenusFunctionFields
