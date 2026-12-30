import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.SurfaceGroupCharacters.Automorphisms

namespace AbsoluteGrothendieck.LeglessGraphSystems.SurfaceGroupCharacters
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients AbsoluteGrothendieck.VertexKernelTriviality AbsoluteGrothendieck.VertexKernelTriviality.CharacterKernels Filter
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll QuotientKernel)
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
noncomputable section

theorem toZModPow_pow_eq_one_of_modEq {p : ℕ} [Fact p.Prime] {u : ℤ_[p]} {n k K : ℕ} (hK : K ≤ k)
    (h : (PadicInt.toZModPow k u).val ^ n ≡ 1 [MOD p ^ K]) :
    PadicInt.toZModPow K (u ^ n) = PadicInt.toZModPow K 1 := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h1 := (ZMod.natCast_eq_natCast_iff _ _ _).2 h
  rw [Nat.cast_pow, ZMod.natCast_val, PadicInt.cast_toZModPow K k hK, Nat.cast_one] at h1
  rw [map_pow, h1, map_one]

theorem su0_key {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] {p : ℕ} [Fact p.Prime] {g : ℕ} {α β : Fin g → F} (hT : OpenSubgroupsAreSurfaceGroups) (hg : 2 ≤ g)
    (he : PreAll α β (nil F)) {N : Subgroup F} (hN : IsOpen (N : Set F)) {w : F} (hn : w ∈ SubgroupNormaliser N) (hw : w ∉ N)
    {c : ℕ} (hc : w ^ p ^ c ∈ N) {φ : MulAut F} (hφ : Continuous φ) {n : ℕ} (hn0 : 0 < n) (hk : PreservesSubgroup (φ ^ n) N)
    (hS : Sig p φ N (w ^ p ^ c)) (b : ℕ) : ∀ᶠ K : ℕ in atTop, ∀ y ∈ N, ∀ x : F, x = y * w ^ p ^ c * y⁻¹ →
      x ^ p ^ b ∉ QuotientKernel (allCharactersHom N (cyclicPrimePowerGroup p (c + K))) ∧ (φ ^ n) x * x⁻¹ ∉ QuotientKernel (allCharactersHom N (cyclicPrimePowerGroup p (c + K))) := by
  have hp : p.Prime := Fact.out
  obtain ⟨i, u, hi, hu, hki, hS⟩ := hS
  obtain ⟨K0, hK0⟩ := not_forall.1 fun h => hu n hn0 (PadicInt.ext_of_toZModPow.1 h)
  filter_upwards [eventually_ge_atTop K0, eventually_gt_atTop b] with K hK hb y hy x hx
  obtain ⟨V, hV, hwV, ψ, h1, h2⟩ := exists_character_large_order_on_coset (l := p) (j := c + K) hT hg he hN hn hw
    (by rw [pow_add, pow_mul]; exact N.pow_mem hc _)
  let χ : gr_H N (cyclicPrimePowerGroup p (c + K)) := ⟨ψ.comp (Subgroup.inclusion hV),
    h1.comp_continuous (continuous_subtype_val.subtype_mk _)⟩
  have h3 := h2 1 N.one_mem
  have h6 : ψ ⟨1 * w, V.mul_mem (hV N.one_mem) hwV⟩ ^ p ^ c = χ.1 ⟨_, hc⟩ := by
    rw [← map_pow]
    exact congrArg ψ (Subtype.ext (show (1 * w) ^ p ^ c = w ^ p ^ c by rw [one_mul]))
  generalize ψ ⟨1 * w, V.mul_mem (hV N.one_mem) hwV⟩ = z at h3 h6
  have hxN : x ∈ N := hx ▸ N.mul_mem (N.mul_mem hy hc) (N.inv_mem hy)
  have hcj : ∀ τ : N →* cyclicPrimePowerGroup p (c + K), τ ⟨x, hxN⟩ = τ ⟨_, hc⟩ := fun τ => by
    have : (⟨x, hxN⟩ : N) = ⟨y, hy⟩ * ⟨_, hc⟩ * (⟨y, hy⟩ : N)⁻¹ := Subtype.ext hx
    rw [this, map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨h0, h4⟩ := (mem_characterKernel_iff _ _).1 ((mem_kernel_allCharactersHom_iff N _ _).1 h χ)
    have h5 : χ.1 ⟨x, hxN⟩ ^ p ^ b = 1 := by rw [← map_pow]; exact h4
    rw [hcj, ← h6, ← pow_mul, ← pow_add] at h5
    have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 (h3 _ h5)
    omega
  · have h4 : ∀ τ : N →* cyclicPrimePowerGroup p (c + K), IsLocallyConstant τ → τ (restrictPreservingAut hk ⟨_, hc⟩) = τ ⟨_, hc⟩ ^ 1 := fun τ hτ => by
      obtain ⟨h0, h5⟩ := (mem_characterKernel_iff _ _).1 ((mem_kernel_allCharactersHom_iff N _ _).1 h ⟨τ, hτ⟩)
      have : (⟨_, h0⟩ : N) = restrictPreservingAut hk ⟨x, hxN⟩ * (⟨x, hxN⟩ : N)⁻¹ := rfl
      rw [this, map_mul, map_inv, mul_inv_eq_one] at h5
      rw [pow_one, ← hcj τ]
      exact (hcj (τ.comp (restrictPreservingAut hk))).symm.trans h5
    have h7 := character_aut_pow_apply_eq_pow_pow (continuous_mulAut_pow₃ hφ n) hk ⟨_, hc⟩ 1 h4 i χ.1 χ.2 (restrictPreservingAut (preserves_aut_pow hk i) ⟨_, hc⟩) rfl
    have h8 := character_aut_pow_apply_eq_pow_pow (continuous_mulAut_pow₃ hφ i) hki ⟨_, hc⟩ (PadicInt.toZModPow (c + K) u).val
      (fun τ hτ => hS (c + K) τ hτ _ _ rfl rfl) n χ.1 χ.2 (restrictPreservingAut (preserves_aut_pow hk i) ⟨_, hc⟩)
      (congrArg (fun θ : MulAut F => θ (w ^ p ^ c)) (pow_right_comm φ n i))
    rw [h7, ← h6, ← pow_mul, ← pow_mul, pow_eq_pow_iff_modEq, one_pow] at h8
    have h9 := h8.of_dvd ((pow_add p c K).symm.dvd.trans (h3 _ (pow_orderOf_eq_one z)))
    exact hK0 (toZModPow_pow_eq_one_of_modEq (k := c + K) (by omega)
      ((Nat.ModEq.mul_left_cancel' (pow_pos hp.pos c).ne' h9).symm.of_dvd (pow_dvd_pow p hK)))

end
end AbsoluteGrothendieck.LeglessGraphSystems.SurfaceGroupCharacters
