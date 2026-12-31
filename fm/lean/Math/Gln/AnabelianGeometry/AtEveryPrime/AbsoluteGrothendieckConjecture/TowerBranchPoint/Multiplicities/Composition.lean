import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.Multiplicities.Composition
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EtaBound.StabiliserIndex
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.Defs

namespace AbsoluteGrothendieck.W82.Mu
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 AbsoluteGrothendieck.W72.Eta

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p}

theorem mu_sub_beta_atEveryPrime {M M1 : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z1 : PtAtEveryPrime M1} {j : M1.B →ₗ[ℤ_[p]] M.B}
    {ι : Fin (M.d + 1) ≃ Fin (M1.d + 1)} {φ : z.G.CC ≃+* z1.G.CC} (h : SubAtEveryPrime z z1 j ι φ) (a : M1.B) :
    z1.β a = φ (z.β (j a)) := by
  unfold PtAtEveryPrime.β
  rw [map_sum, ← Equiv.sum_comp ι]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, h.2.2.2.2.2 i, h.2.2.1 i a, h.2.2.2.2.1]

theorem mu_sub_trans_atEveryPrime {M M1 M2 : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z1 : PtAtEveryPrime M1} {z2 : PtAtEveryPrime M2} {j1 : M1.B →ₗ[ℤ_[p]] M.B}
    {ι1 : Fin (M.d + 1) ≃ Fin (M1.d + 1)} {φ1 : z.G.CC ≃+* z1.G.CC} {j2 : M2.B →ₗ[ℤ_[p]] M1.B}
    {ι2 : Fin (M1.d + 1) ≃ Fin (M2.d + 1)} {φ2 : z1.G.CC ≃+* z2.G.CC} (h1 : SubAtEveryPrime z z1 j1 ι1 φ1)
    (h2 : SubAtEveryPrime z1 z2 j2 ι2 φ2) : SubAtEveryPrime z z2 (j1 ∘ₗ j2) (ι1.trans ι2) (φ1.trans φ2) := by
  refine ⟨h2.1.trans h1.1, fun v hv => ?_, fun i a => ?_, fun a => ?_, fun a => ?_, fun i => ?_⟩
  · rw [h1.2.1 v (h2.1 hv), h2.2.1 v hv, LinearMap.comp_apply]
  · rw [Equiv.trans_apply, h2.2.2.1, h1.2.2.1, LinearMap.comp_apply]
  · rw [RingEquiv.trans_apply, h2.2.2.2.1, h1.2.2.2.1]
  · rw [RingEquiv.trans_apply, h1.2.2.2.2.1, h2.2.2.2.2.1]
  · rw [RingEquiv.trans_apply, h1.2.2.2.2.2, h2.2.2.2.2.2, Equiv.trans_apply]

open Classical in
theorem mu_comp_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) {M M1 M2 : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z1 : PtAtEveryPrime M1} {z2 : PtAtEveryPrime M2}
    {j1 : M1.B →ₗ[ℤ_[p]] M.B} {ι1 : Fin (M.d + 1) ≃ Fin (M1.d + 1)} {φ1 : z.G.CC ≃+* z1.G.CC}
    {φ2 : z1.G.CC ≃+* z2.G.CC} (h1 : SubAtEveryPrime z z1 j1 ι1 φ1) (n1 n2 : ℕ)
    (F1 : ∀ κ XX, z1.Reps XX → ∑ x ∈ XX.filter (fun x => ∃ a, x = φ1 (κ + z.β a)), z1.m x = n1 * z.m κ)
    (F2 : ∀ κ XX, z2.Reps XX → ∑ x ∈ XX.filter (fun x => ∃ a, x = φ2 (κ + z1.β a)), z2.m x = n2 * z1.m κ)
    (κ : z.G.CC) (XX : Finset z2.G.CC) (hX : z2.Reps XX) :
    ∑ x ∈ XX.filter (fun x => ∃ a, x = (φ1.trans φ2) (κ + z.β a)), z2.m x = (n2 * n1) * z.m κ := by
  obtain ⟨XX1, hX1⟩ := (hC X M1 z1).2.2.2.1
  have hb := mu_sub_beta_atEveryPrime h1
  have key : ∑ x ∈ XX.filter (fun x => ∃ a, x = (φ1.trans φ2) (κ + z.β a)), z2.m x =
      ∑ y ∈ XX1.filter (fun y => ∃ a, y = φ1 (κ + z.β a)),
        ∑ x ∈ XX.filter (fun x => ∃ b, x = φ2 (y + z1.β b)), z2.m x := by
    rw [← Finset.sum_biUnion]
    · refine (Finset.sum_subset (fun x hx => ?_) fun x hx hn => ?_).symm
      · obtain ⟨y, hy, hx⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨-, a, rfl⟩ := Finset.mem_filter.mp hy
        obtain ⟨hx, b, rfl⟩ := Finset.mem_filter.mp hx
        refine Finset.mem_filter.mpr ⟨hx, a + j1 b, ?_⟩
        rw [RingEquiv.trans_apply, et_add_atEveryPrime, ← add_assoc, map_add φ1 (κ + z.β a) (z.β (j1 b)), ← hb]
      · obtain ⟨hx, a, rfl⟩ := Finset.mem_filter.mp hx
        by_cases hw : z1.Cl (φ1 (κ + z.β a))
        · obtain ⟨y, hy, b, e⟩ := hX1.2.2 _ hw
          refine absurd (Finset.mem_biUnion.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, a - j1 b, ?_⟩,
            Finset.mem_filter.mpr ⟨hx, b, ?_⟩⟩) hn
          · rw [et_sub_atEveryPrime, ← add_sub_assoc, map_sub, ← hb, e]
            ring
          · rw [RingEquiv.trans_apply, e]
        · have h0 := F2 (φ1 (κ + z.β a)) XX hX
          rw [Nat.eq_zero_of_not_pos hw, mul_zero, Finset.sum_eq_zero_iff] at h0
          exact h0 _ (Finset.mem_filter.mpr ⟨hx, 0, by rw [et_zero_atEveryPrime, add_zero, RingEquiv.trans_apply]⟩)
    · intro y hy y' hy' hne
      refine Finset.disjoint_left.mpr fun x hx hx' => hne ?_
      obtain ⟨-, b, rfl⟩ := Finset.mem_filter.mp hx
      obtain ⟨-, b', e⟩ := Finset.mem_filter.mp hx'
      refine hX1.2.1 y (Finset.mem_filter.mp hy).1 y' (Finset.mem_filter.mp hy').1 ⟨b - b', ?_⟩
      rw [et_sub_atEveryPrime]
      linear_combination -(φ2.injective e)
  rw [key, Finset.sum_congr rfl fun y _ => F2 y XX hX, ← Finset.mul_sum, F1 κ XX1 hX1, mul_assoc]

end

end AbsoluteGrothendieck.W82.Mu
