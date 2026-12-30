import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.Blocks.Subquotients

namespace AbsoluteGrothendieck.HolonomyTower.PlaneBlocks
open AbsoluteGrothendieck.HolonomyTower
noncomputable section
variable {k K V : Type} [Field k] [Field K] [Algebra k K] [AddCommGroup V] [Module K V] [Module k V]
  [IsScalarTower k K V]

def isSemilinearSymmetry (Θ : V → V) (s : K) (La : Submodule k V) (G : V ≃+ V) (τ : k ≃+* k) (c : k) : Prop :=
  (∀ (a : k) v, G (a • v) = τ a • G v) ∧ (∃ e : k, e ≠ 0 ∧ ∀ v, G (s • v) = s • e • G v) ∧
    (∀ g, G g ∈ La ↔ g ∈ La) ∧ ∃ κ : k, ∀ v, Θ (G v) = G (Θ v) + c • G v + s • κ • G v

theorem comm_ringEquiv_symm {E : k → k} {τ : k ≃+* k} (h : Comm E τ) : Comm E τ.symm := by
  intro a
  apply τ.injective
  rw [h, τ.apply_symm_apply, τ.apply_symm_apply]

theorem semilinearSymmetry_symm {Θ : V → V} {s : K} {La : Submodule k V} {G : V ≃+ V} {τ : k ≃+* k} {c : k}
    (h : isSemilinearSymmetry Θ s La G τ c) : isSemilinearSymmetry Θ s La G.symm τ.symm (-τ.symm c) := by
  obtain ⟨h1, ⟨e, he, h2⟩, h3, κ, h4⟩ := h
  have h5 : ∀ (a : k) v, G (s • τ.symm (e⁻¹ * a) • v) = s • a • G v := by
    intro a v
    rw [h2, h1, τ.apply_symm_apply, smul_smul e, ← mul_assoc, mul_inv_cancel₀ he, one_mul]
  refine ⟨fun a v => G.injective ?_, ⟨τ.symm (e⁻¹ * 1), by simp [he], fun v => G.injective ?_⟩, fun g => ?_,
    -τ.symm (e⁻¹ * κ), fun v => G.injective ?_⟩
  · rw [h1]; simp
  · rw [h5]; simp
  · rw [← h3]; simp
  · obtain ⟨w, rfl⟩ := G.surjective v
    rw [G.symm_apply_apply, neg_smul, neg_smul, smul_neg, map_add, map_add, map_neg, map_neg, h5, h1,
      G.apply_symm_apply, τ.apply_symm_apply, h4]
    abel

theorem occurs_twist_action_of_occurs (hP : SubquotientTransport) [CharZero k] {E : k → k} {tn : k → SimpleObjectsUpToShift E → SimpleObjectsUpToShift E}
    {ac : (k ≃+* k) → SimpleObjectsUpToShift E → SimpleObjectsUpToShift E} (hE : Der E) (hA : Acts E tn ac) {Θ : V → V} (hΘ : Leib E Θ) {s : K}
    {La : Submodule k V} {G : V ≃+ V} {τ : k ≃+* k} {c : k} (hτ : Comm E τ) (h : isSemilinearSymmetry Θ s La G τ c)
    {W W' : Submodule K V} (hW : ∀ g, G g ∈ W' ↔ g ∈ W) (hst : IsStableSubmodule₈ Θ (sm s (cap La W')))
    (hle : sm s (cap La W') ≤ cap La W') {y : SimpleObjectsUpToShift E} (hy : IsSubquotientOf E Θ y (sm s (cap La W)) (cap La W)) :
    IsSubquotientOf E Θ (tn c (ac τ y)) (sm s (cap La W')) (cap La W') := by
  obtain ⟨h1, ⟨e, he, h2⟩, h3, κ, h4⟩ := h
  have hc : ∀ v, G v ∈ cap La W' ↔ v ∈ cap La W := fun v => by rw [mem_cap_iff, mem_cap_iff, h3, hW]
  refine (hP k E tn ac V V Θ Θ hE hA hΘ hΘ).1 G.toAddMonoidHom τ c 0 y _ _ _ _ hτ (fun a v _ => h1 a v) hst hle
    (fun v hv => (hc v).2 hv) (fun v _ hv => ?_) (fun v hv => ?_) hy
  · obtain ⟨u, hu, hu'⟩ := mem_scaledSubmodule_iff.1 hv
    refine mem_scaledSubmodule_iff.2 ⟨G.symm (e⁻¹ • u), (hc _).1 ?_, G.injective ?_⟩
    · rw [G.apply_symm_apply]; exact Submodule.smul_mem _ _ hu
    · rw [h2, G.apply_symm_apply, smul_inv_smul₀ he]; exact hu'
  · refine mem_scaledSubmodule_iff.2 ⟨κ • G v, Submodule.smul_mem _ _ ((hc v).2 hv), ?_⟩
    change _ = Θ (G v) - G (Θ v) - (c + ((0 : ℤ) : k)) • G v
    rw [h4, Int.cast_zero, add_zero]
    abel

theorem classAction_symm_apply {E : k → k} {tn : k → SimpleObjectsUpToShift E → SimpleObjectsUpToShift E} {ac : (k ≃+* k) → SimpleObjectsUpToShift E → SimpleObjectsUpToShift E} (hA : Acts E tn ac)
    {τ : k ≃+* k} (hτ : Comm E τ) (y : SimpleObjectsUpToShift E) : ac τ.symm (ac τ y) = y := by
  rw [← hA.ac_mul _ _ _ (comm_ringEquiv_symm hτ) hτ, RingEquiv.self_trans_symm, hA.ac_one]

theorem classAction_bijective {E : k → k} {tn : k → SimpleObjectsUpToShift E → SimpleObjectsUpToShift E} {ac : (k ≃+* k) → SimpleObjectsUpToShift E → SimpleObjectsUpToShift E} (hA : Acts E tn ac)
    {τ : k ≃+* k} (hτ : Comm E τ) : Function.Bijective (ac τ) :=
  Function.bijective_iff_has_inverse.2 ⟨ac τ.symm, classAction_symm_apply hA hτ, fun y => by
    simpa using classAction_symm_apply hA (comm_ringEquiv_symm hτ) y⟩

theorem occurs_twist_action_iff (hP : SubquotientTransport) [CharZero k] {E : k → k} {tn : k → SimpleObjectsUpToShift E → SimpleObjectsUpToShift E}
    {ac : (k ≃+* k) → SimpleObjectsUpToShift E → SimpleObjectsUpToShift E} (hE : Der E) (hA : Acts E tn ac) {Θ : V → V} (hΘ : Leib E Θ) {s : K}
    {La : Submodule k V} {G : V ≃+ V} {τ : k ≃+* k} {c : k} (hτ : Comm E τ) (h : isSemilinearSymmetry Θ s La G τ c)
    {W W' : Submodule K V} (hW : ∀ g, G g ∈ W' ↔ g ∈ W) (hst : IsStableSubmodule₈ Θ (sm s (cap La W)))
    (hle : sm s (cap La W) ≤ cap La W) (hst' : IsStableSubmodule₈ Θ (sm s (cap La W')))
    (hle' : sm s (cap La W') ≤ cap La W') (y : SimpleObjectsUpToShift E) :
    IsSubquotientOf E Θ (tn c (ac τ y)) (sm s (cap La W')) (cap La W') ↔ IsSubquotientOf E Θ y (sm s (cap La W)) (cap La W) := by
  refine ⟨fun hy => ?_, occurs_twist_action_of_occurs hP hE hA hΘ hτ h hW hst' hle'⟩
  have := occurs_twist_action_of_occurs hP hE hA hΘ (comm_ringEquiv_symm hτ) (semilinearSymmetry_symm h) (W := W') (W' := W)
    (fun g => by rw [← hW]; simp) hst hle hy
  rwa [hA.action_twist _ _ _ (comm_ringEquiv_symm hτ), ← hA.additiveActionAdd, neg_add_cancel, hA.additiveActionZero, classAction_symm_apply hA hτ] at this

end
end AbsoluteGrothendieck.HolonomyTower.PlaneBlocks
