import Mathlib

namespace PadicSections
namespace G

theorem exists_invariant_of_image_invariant {F E : Type} [Field F] [Field E] [Algebra F E]
    (X H : Subgroup (E ≃ₐ[F] E)) (W : ValuationSubring E)
    (hst : ∀ σ ∈ X, ∀ y ∈ W, σ y ∈ W) (a : E) (ha : a ∈ W) (hHa : ∀ h ∈ H, h a = a)
    (M : ℕ) (hM : (H.subgroupOf X).index ∣ M) (hM0 : M ≠ 0) (u : ℤ)
    (hu : (M : E) * (u : E) = 1)
    {R : Type} [CommRing R] (r : W →+* R)
    (hr : ∀ σ ∈ X, ∀ h : σ a ∈ W, r ⟨σ a, h⟩ = r ⟨a, ha⟩) :
    ∃ a' : W, (∀ σ ∈ X, σ (a' : E) = a') ∧ r a' = r ⟨a, ha⟩ := by
  classical
  have hstab : H.subgroupOf X ≤ MulAction.stabilizer X a := by
    intro σ hσ
    rw [MulAction.mem_stabilizer_iff, Subgroup.smul_def, AlgEquiv.smul_def]
    exact hHa _ (Subgroup.mem_subgroupOf.1 hσ)
  have hidx : (MulAction.stabilizer X a).index ∣ M := (Subgroup.index_dvd_of_le hstab).trans hM
  rw [MulAction.index_stabilizer] at hidx
  have hpos : 0 < (MulAction.orbit X a).ncard := Nat.pos_of_dvd_of_pos hidx (Nat.pos_of_ne_zero hM0)
  have hfin : (MulAction.orbit X a).Finite := Set.finite_of_ncard_pos hpos
  set s := hfin.toFinset with hs
  have hcard : s.card = (MulAction.orbit X a).ncard := (Set.ncard_eq_toFinset_card _ hfin).symm
  obtain ⟨m, hm⟩ := hidx
  have hmemS : ∀ y, y ∈ s ↔ ∃ σ ∈ X, σ a = y := by
    intro y
    rw [hs, Set.Finite.mem_toFinset, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨g, rfl⟩; exact ⟨g, g.2, rfl⟩
    · rintro ⟨σ, hσ, rfl⟩; exact ⟨⟨σ, hσ⟩, rfl⟩
  have hsW : ∀ y ∈ s, y ∈ W := by
    intro y hy
    obtain ⟨σ, hσ, rfl⟩ := (hmemS y).1 hy
    exact hst σ hσ a ha
  have hinv : (s.card : E) * (((m : ℤ) * u : ℤ) : E) = 1 := by
    rw [hcard]; push_cast
    rw [← mul_assoc, ← Nat.cast_mul, ← hm]; exact hu
  set c : ℤ := (m : ℤ) * u with hc
  have hinvW : ((s.card : W)) * (c : W) = 1 := Subtype.ext (by push_cast; exact hinv)
  refine ⟨(c : W) * ∑ y ∈ s.attach, ⟨y.1, hsW y.1 y.2⟩, ?_, ?_⟩
  have hsum : ((∑ y ∈ s.attach, (⟨y.1, hsW y.1 y.2⟩ : W) : W) : E) = ∑ y ∈ s, y := by
    rw [AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_attach s (fun y => y)
  · intro σ hσ
    have hperm : ∑ y ∈ s, σ y = ∑ y ∈ s, y := by
      refine Finset.sum_nbij' (fun y => σ y) (fun y => σ.symm y) ?_ ?_ ?_ ?_ ?_
      · intro y hy
        obtain ⟨τ, hτ, rfl⟩ := (hmemS y).1 hy
        exact (hmemS _).2 ⟨σ * τ, X.mul_mem hσ hτ, rfl⟩
      · intro y hy
        obtain ⟨τ, hτ, rfl⟩ := (hmemS y).1 hy
        exact (hmemS _).2 ⟨σ⁻¹ * τ, X.mul_mem (X.inv_mem hσ) hτ, rfl⟩
      · intro y _; exact σ.symm_apply_apply y
      · intro y _; exact σ.apply_symm_apply y
      · intro y _; rfl
    rw [MulMemClass.coe_mul, hsum, map_mul, map_sum, hperm]
    congr 1
    simp
  · rw [map_mul]
    have hterm : ∀ y ∈ s.attach, r (⟨y.1, hsW y.1 y.2⟩ : W) = r ⟨a, ha⟩ := by
      intro y _
      obtain ⟨σ, hσ, hy⟩ := (hmemS y.1).1 y.2
      have := hr σ hσ (hy ▸ hsW y.1 y.2)
      rw [← this]; congr 1; exact Subtype.ext hy.symm
    rw [map_sum, Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_attach, nsmul_eq_mul, ← mul_assoc,
      ← map_natCast r, ← map_mul, mul_comm ((c : ℤ) : W), hinvW, map_one, one_mul]

end G
end PadicSections
