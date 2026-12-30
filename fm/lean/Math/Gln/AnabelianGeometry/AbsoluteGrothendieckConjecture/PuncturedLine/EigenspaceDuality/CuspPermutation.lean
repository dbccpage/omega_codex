import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Defs

namespace AbsoluteGrothendieck.PuncturedLineGroup.EigenspaceDuality
open AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
variable {F : Type} [Group F] {U : Subgroup F} [U.Normal]

theorem relIndex_zpowers_eq_orderOf_quotient (y : F) : U.relIndex (Subgroup.zpowers y) = orderOf (y : F ⧸ U) := by
  have h := Subgroup.relIndex_ker (Subgroup.zpowers y) (QuotientGroup.mk' U)
  rwa [QuotientGroup.ker_mk', MonoidHom.map_zpowers, Nat.card_zpowers] at h

theorem cu_mul_left_eq_conj (f t z : F) : cu U (f * t) z = f * cu U t z * f⁻¹ := by
  have e : f * t * z * (f * t)⁻¹ = f * (t * z * t⁻¹) * f⁻¹ := by group
  have h : orderOf ((f * (t * z * t⁻¹) * f⁻¹ : F) : F ⧸ U) = orderOf ((t * z * t⁻¹ : F) : F ⧸ U) := by
    rw [← (MulAut.conj (f : F ⧸ U)).orderOf_eq ((t * z * t⁻¹ : F) : F ⧸ U), MulAut.conj_apply]
    rfl
  rw [cu, cu, e, relIndex_zpowers_eq_orderOf_quotient, relIndex_zpowers_eq_orderOf_quotient, h, conj_pow]

theorem cu_mem_subgroup (t z : F) : cu U t z ∈ U := U.pow_relIndex_mem (Subgroup.mem_zpowers _)

variable [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F] {n n1 : ℕ} {x : Fin n → F} {cb : Fin n1 → Fin n}
  {tb : Fin n1 → F}

theorem conj_mul_eq_conj_of_mem_procyclic {y z : F} (h : z ∈ Cyc y) (t : F) : t * z * y * (t * z)⁻¹ = t * y * t⁻¹ := by
  have h1 : Cyc y ≤ Subgroup.centralizer {y} := Subgroup.topologicalClosure_minimal _
    (Subgroup.zpowers_le.2 (Subgroup.mem_centralizer_singleton_iff.2 rfl)) (Set.isClosed_centralizer _)
  have h2 : z * y = y * z := Subgroup.mem_centralizer_singleton_iff.1 (h1 h)
  rw [mul_assoc t z y, h2]
  group

theorem exists_perm_cusps_conj (hL : ListsCuspDoubleCosets x U cb tb) (f : F) : ∃ τ : Equiv.Perm (Fin n1), ∀ b : Fin n1, ∃ u ∈ U,
    f * cu U (tb b) (x (cb b)) * f⁻¹ = u * cu U (tb (τ b)) (x (cb (τ b))) * u⁻¹ := by
  choose τ h1 u hu z hz h2 using fun b : Fin n1 => (hL (cb b) (f * tb b)).exists
  have hi : Function.Injective τ := fun b b' h => by
    have e1 : cb b' = cb b := by rw [← h1 b', ← h, h1]
    refine (hL (cb b) (tb b')).unique ⟨rfl, f⁻¹ * (u b' * (u b)⁻¹) * f⁻¹⁻¹,
      Subgroup.Normal.conj_mem inferInstance _ (U.mul_mem (hu b') (U.inv_mem (hu b))) _, (z b)⁻¹ * z b',
      mul_mem (inv_mem (hz b)) (e1 ▸ hz b'), ?_⟩ ⟨e1, 1, U.one_mem, 1, one_mem _, by simp⟩
    have a1 : tb b' = f⁻¹ * (u b' * tb (τ b) * z b') := by rw [h, ← h2, inv_mul_cancel_left]
    have a2 : tb b = f⁻¹ * (u b * tb (τ b) * z b) := by rw [← h2, inv_mul_cancel_left]
    generalize tb (τ b) = s at a1 a2
    rw [a1, a2]
    group
  refine ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hi), fun b => ⟨u b, hu b, ?_⟩⟩
  rw [← cu_mul_left_eq_conj, ← cu_mul_left_eq_conj, Equiv.ofBijective_apply, h1, h2, cu, cu, conj_mul_eq_conj_of_mem_procyclic (hz b)]

theorem exists_conj_cusp_pow_eq (hL : ListsCuspDoubleCosets x U cb tb) (c : Fin n) (f : F) (a : ℕ) (h : f * x c ^ a * f⁻¹ ∈ U) :
    ∃ (b : Fin n1) (u : F) (k : ℕ), u ∈ U ∧ f * x c ^ a * f⁻¹ = u * cu U (tb b) (x (cb b)) ^ k * u⁻¹ := by
  obtain ⟨b, rfl, u, hu, z, hz, rfl⟩ := (hL c f).exists
  rw [← conj_pow, conj_mul_eq_conj_of_mem_procyclic hz] at h ⊢
  have h1 : orderOf ((u * tb b * x (cb b) * (u * tb b)⁻¹ : F) : F ⧸ U) ∣ a := by
    rw [orderOf_dvd_iff_pow_eq_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact h
  obtain ⟨k, hk⟩ := h1
  refine ⟨b, u, k, hu, ?_⟩
  rw [← conj_pow, ← cu_mul_left_eq_conj, cu, relIndex_zpowers_eq_orderOf_quotient, ← pow_mul, ← hk]

end AbsoluteGrothendieck.PuncturedLineGroup.EigenspaceDuality
