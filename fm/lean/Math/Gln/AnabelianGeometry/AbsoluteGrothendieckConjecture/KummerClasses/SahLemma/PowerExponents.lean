import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.SahLemma.CyclotomicExponent
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.SahLemma
open AbsoluteGrothendieck.DegreeOnePrimeRigidity
noncomputable section

def sa_I {k : Type} [Field k] (u : kˣ) (M : ℕ) : Ideal ℤ where
  carrier := {a | ∃ z : kˣ, u ^ a = z ^ M}
  add_mem' := by
    rintro a b ⟨z1, h1⟩ ⟨z2, h2⟩
    exact ⟨z1 * z2, by rw [zpow_add, h1, h2, mul_pow]⟩
  zero_mem' := ⟨1, by simp⟩
  smul_mem' := by
    rintro c a ⟨z, h⟩
    refine ⟨z ^ c, ?_⟩
    rw [smul_eq_mul, mul_comm, zpow_mul, h, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
      ← zpow_mul, mul_comm]

theorem sa_pow_eq {F : Type} [Field F] {ξ : F} {d c : ℕ} (hd : d ≠ 0) (hξ : ξ ^ d = 1)
    (h : (d : ℤ) ∣ (c : ℤ) - 1) : ξ ^ c = ξ := by
  obtain ⟨m, hm⟩ := h
  have hξ0 : ξ ≠ 0 := by
    intro h0; rw [h0, zero_pow hd] at hξ; exact zero_ne_one hξ
  have hc : (c : ℤ) = 1 + d * m := by omega
  have : ξ ^ (c : ℤ) = ξ := by
    rw [hc, zpow_add₀ hξ0, zpow_one, zpow_mul, zpow_natCast, hξ, one_zpow, mul_one]
  rwa [zpow_natCast] at this

theorem cyclotomicPowerDescent_holds : SahCyclotomicPowerDescent := by
  intro k _ _
  refine ⟨NumberField.Units.torsionOrder k,
    Nat.pos_of_ne_zero (NumberField.Units.torsionOrder_ne_zero k), ?_⟩
  intro M F _ _ _ u β hM hβ
  have : NeZero M := ⟨hM.ne'⟩
  have hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta M k F) M :=
    IsCyclotomicExtension.zeta_spec M k F
  set ζ := IsCyclotomicExtension.zeta M k F
  set g := Submodule.IsPrincipal.generator (sa_I u M)
  have hmem : ∀ a : ℤ, a ∈ sa_I u M ↔ g ∣ a := fun a =>
    Submodule.IsPrincipal.mem_iff_generator_dvd _
  have hgM : g ∣ (M : ℤ) := (hmem _).mp ⟨u, by rw [zpow_natCast]⟩
  have hgc : ∀ τ : F ≃ₐ[k] F, g ∣ (sa_c hζ τ : ℤ) - 1 := fun τ => by
    obtain ⟨t, ht⟩ := sa_desc_root hζ u hβ τ
    exact (hmem _).mp ⟨t, by rw [zpow_sub_one, zpow_natCast, ht]⟩
  set d := g.natAbs
  have hdM : d ∣ M := by simpa using Int.natAbs_dvd_natAbs.mpr hgM
  have hd0 : d ≠ 0 := fun h => hM.ne' (Nat.eq_zero_of_zero_dvd (h ▸ hdM))
  have hq0 : M / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd hM hdM) (Nat.pos_of_ne_zero hd0)).ne'
  have hξ : IsPrimitiveRoot (ζ ^ (M / d)) d := by
    have := hζ.pow_of_dvd hq0 (Nat.div_dvd_of_dvd hdM)
    rwa [Nat.div_div_self hdM hM.ne'] at this
  have hξM : (ζ ^ (M / d)) ^ M = 1 := by rw [pow_right_comm, hζ.pow_eq_one, one_pow]
  have hfix : ∀ τ : F ≃ₐ[k] F, τ (ζ ^ (M / d)) = ζ ^ (M / d) := fun τ => by
    rw [sa_act hζ τ hξM]
    exact sa_pow_eq hd0 hξ.pow_eq_one (Int.natAbs_dvd.mpr (hgc τ))
  have := IsCyclotomicExtension.isGalois {M} k F
  have := IsCyclotomicExtension.finiteDimensional {M} k F
  obtain ⟨ε, hε⟩ := (IsGalois.mem_range_algebraMap_iff_fixed _).mpr hfix
  have hεp : IsPrimitiveRoot ε d :=
    IsPrimitiveRoot.of_map_of_injective (hε ▸ hξ) (algebraMap k F).injective
  have : NeZero d := ⟨hd0⟩
  have hdW := NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot hεp
  obtain ⟨z, hz⟩ := (hmem _).mpr (Int.natAbs_dvd.mp (Int.natCast_dvd_natCast.mpr hdW))
  exact ⟨z, by rwa [zpow_natCast] at hz⟩

end
end AbsoluteGrothendieck.DegreeOnePrimeRigidity.SahLemma
