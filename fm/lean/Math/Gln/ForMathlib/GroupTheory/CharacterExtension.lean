import Mathlib

noncomputable section
namespace GroupIndex
open scoped Classical IsMulCommutative

theorem exists_character_extend_of_isCyclic {G H Q : Type} [Group G] [Group H] [Group Q] [Finite Q] [IsCyclic Q]
    (f : H →* G) (hf : Function.Injective f) (r : G →* Q) (hr : Function.Surjective r) (hfr : f.range = r.ker)
    (ψ : H →* ℂˣ) (hψ : ∀ g h h', g * f h * g⁻¹ = f h' → ψ h' = ψ h) :
    ∃ φ : G →* ℂˣ, ∀ h, φ (f h) = ψ h := by
  obtain ⟨q, hq⟩ := IsCyclic.exists_generator (α := Q)
  obtain ⟨g, rfl⟩ := hr q
  have hn : 0 < orderOf (r g) := orderOf_pos _
  have hk : ∀ x, r x = 1 → ∃ h, f h = x := fun x hx => by
    have : x ∈ f.range := by rw [hfr]; exact hx
    exact this
  have hrf : ∀ h, r (f h) = 1 := fun h => by
    have : f h ∈ r.ker := by rw [← hfr]; exact ⟨h, rfl⟩
    exact this
  obtain ⟨h₀, hh₀⟩ := hk (g ^ orderOf (r g)) (by rw [map_pow, pow_orderOf_eq_one])
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((ψ h₀ : ℂˣ) : ℂ) hn
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hz
    exact (ψ h₀).ne_zero hz.symm
  set c : ℂˣ := Units.mk0 z hz0
  have hc : c ^ orderOf (r g) = ψ h₀ := Units.ext (by simpa [c] using hz)
  have hwd : ∀ h h' (i j : ℤ), f h * g ^ i = f h' * g ^ j → ψ h * c ^ i = ψ h' * c ^ j := by
    intro h h' i j e
    have e' : (r g) ^ i = (r g) ^ j := by
      simpa [map_mul, hrf, map_zpow] using congrArg r e
    obtain ⟨k, hk'⟩ := (orderOf_dvd_iff_zpow_eq_one (x := r g) (i := i - j)).2 (by rw [zpow_sub, e', mul_inv_cancel])
    obtain rfl : i = (orderOf (r g) : ℤ) * k + j := by omega
    rw [zpow_add, zpow_mul, zpow_natCast, ← hh₀, ← map_zpow, ← mul_assoc, ← map_mul, mul_left_inj] at e
    rw [← hf e, map_mul, map_zpow, ← hc, zpow_add, zpow_mul, zpow_natCast, mul_assoc]
  have hs : ∀ x, ∃ p : H × ℤ, f p.1 * g ^ p.2 = x := fun x => by
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (hq (r x))
    obtain ⟨h, hh⟩ := hk (x * (g ^ i)⁻¹) (by rw [map_mul, map_inv, map_zpow, hi, mul_inv_cancel])
    exact ⟨(h, i), by simp [hh]⟩
  choose p hp using hs
  refine ⟨MonoidHom.mk' (fun x => ψ (p x).1 * c ^ (p x).2) fun x y => ?_, fun h => ?_⟩
  · obtain ⟨h'', hh''⟩ := hk (g ^ (p x).2 * f (p y).1 * (g ^ (p x).2)⁻¹) (by simp [hrf])
    have hxy : f ((p x).1 * h'') * g ^ ((p x).2 + (p y).2) = x * y := by
      rw [map_mul, hh'', zpow_add]
      conv_rhs => rw [← hp x, ← hp y]
      group
    have := hwd _ _ _ _ ((hp (x * y)).trans hxy.symm)
    rw [this, map_mul, hψ _ _ _ hh''.symm, zpow_add]
    exact mul_mul_mul_comm _ _ _ _
  · simpa using hwd (p (f h)).1 h (p (f h)).2 0 (by simpa using hp (f h))

theorem exists_character_extend_of_commGroup {H G : Type} [CommGroup H] [CommGroup G] (i : H →* G)
    (hi : Function.Injective i) (g : H →* ℂˣ) : ∃ φ : G →* ℂˣ, φ.comp i = g := by
  have hsurj : ∀ {n : ℤ}, n ≠ 0 → Function.Surjective fun a : Additive ℂˣ => n • a := by
    intro n hn a
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((a.toMul : ℂˣ) : ℂ) (Int.natAbs_pos.mpr hn)
    have hz0 : z ≠ 0 := fun h => (a.toMul : ℂˣ).ne_zero (by rw [← hz, h, zero_pow (Int.natAbs_pos.mpr hn).ne'])
    have hp : Units.mk0 z hz0 ^ n.natAbs = a.toMul := Units.ext (by simpa using hz)
    rcases Int.natAbs_eq n with h | h
    · exact ⟨Additive.ofMul (Units.mk0 z hz0), by
        show Additive.ofMul (Units.mk0 z hz0 ^ n) = a
        rw [h, zpow_natCast, hp]; rfl⟩
    · exact ⟨Additive.ofMul (Units.mk0 z hz0)⁻¹, by
        show Additive.ofMul ((Units.mk0 z hz0)⁻¹ ^ n) = a
        rw [h, zpow_neg, zpow_natCast, inv_pow, inv_inv, hp]; rfl⟩
  let _ : DivisibleBy (Additive ℂˣ) ℤ := divisibleByOfSMulRightSurj _ _ hsurj
  obtain ⟨φ, hφ⟩ := (Module.Baer.of_divisible (Additive ℂˣ)).extension_property_addMonoidHom
    i.toAdditive hi g.toAdditive
  exact ⟨MonoidHom.toAdditive.symm φ,
    MonoidHom.toAdditive.injective (hφ ▸ rfl)⟩

end GroupIndex
