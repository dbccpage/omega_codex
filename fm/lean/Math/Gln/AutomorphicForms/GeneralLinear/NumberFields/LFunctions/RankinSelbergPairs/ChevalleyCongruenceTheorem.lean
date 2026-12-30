import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.InjectivityStatement

open NumberField RamanujanSelberg
open scoped Classical

namespace GeneralLinearForms.Pairs
open GeneralLinearForms.Main.Top GeneralLinearForms.ConverseTheoremPreliminaries
variable {K : Type} [Field K] [NumberField K]

theorem Chevalley.torsion {r : K} {N : ℕ} (hN : 0 < N) (h : r ^ N = 1) : r ^ Units.torsionOrder K = 1 := by
  have i : IsIntegral ℤ r := IsIntegral.of_pow hN (h ▸ isIntegral_one)
  have e : (⟨r, i⟩ : 𝓞 K) ^ N = 1 := Subtype.ext h
  have m : Units.ofPowEqOne _ N e hN.ne' ∈ Units.torsion K := isOfFinOrder_iff_pow_eq_one.2 ⟨N, hN, Units.pow_ofPowEqOne ..⟩
  have := congrArg (fun x : Units.torsion K => ((x.1.val : 𝓞 K) : K)) (pow_card_eq_one' (x := (⟨_, m⟩ : Units.torsion K)))
  simp only [SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val, map_pow] at this
  exact this

theorem Chevalley.descend {N : ℕ} (hN : 0 < N) {x : K} (x0 : x ≠ 0) {y : CyclotomicField N K} (hy : y ^ N = algebraMap K _ x) : ∃ z : K, z ^ N = x ^ Units.torsionOrder K := by
  have : NeZero N := ⟨hN.ne'⟩
  have : NeZero (N : K) := ⟨by exact_mod_cast hN.ne'⟩
  have := IsCyclotomicExtension.isGalois {N} K (CyclotomicField N K)
  have := IsCyclotomicExtension.isMulCommutative {N} K (CyclotomicField N K)
  obtain ⟨ζ, hζ⟩ : ∃ ζ : CyclotomicField N K, IsPrimitiveRoot ζ N := ⟨_, IsCyclotomicExtension.zeta_spec N K _⟩
  have z0 := hζ.ne_zero hN.ne'
  have y0 : y ≠ 0 := fun e => x0 (by simpa [e, hN.ne'] using hy.symm)
  have fix (w : CyclotomicField N K) (h : ∀ σ : Gal(CyclotomicField N K/K), σ w = w) : ∃ z, algebraMap K _ z = w := (IsGalois.mem_range_algebraMap_iff_fixed w).2 h
  let I : AddSubgroup ℤ := {
    carrier := {d | ∃ z : K, z ^ N = x ^ d}
    add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a * b, by rw [mul_pow, ha, hb, zpow_add₀ x0]⟩
    zero_mem' := ⟨1, by simp⟩
    neg_mem' := fun ⟨a, ha⟩ => ⟨a⁻¹, by rw [inv_pow, ha, zpow_neg]⟩ }
  obtain ⟨g, hg⟩ := Int.subgroup_cyclic I
  have mem (d : ℤ) : d ∈ I ↔ g ∣ d := by rw [hg, ← AddSubgroup.zmultiples_eq_closure, Int.mem_zmultiples_iff]
  obtain ⟨h, e⟩ := (mem N).1 ⟨x, by simp⟩
  obtain ⟨r, hr⟩ := fix (ζ ^ h) fun σ => by
    obtain ⟨a, -, ha⟩ := hζ.eq_pow_of_pow_eq_one (ξ := σ ζ) (by rw [← map_pow, hζ.pow_eq_one, map_one])
    obtain ⟨z, hz⟩ := fix (y ^ a / σ y) fun τ => by
      obtain ⟨b, -, hb⟩ := hζ.eq_pow_of_pow_eq_one (ξ := τ y / y) (by rw [div_pow, ← map_pow, hy, τ.commutes, div_self (by simpa using x0)])
      rw [eq_div_iff y0] at hb
      rw [map_div₀, map_pow, ← AlgEquiv.mul_apply, mul_comm' τ σ, AlgEquiv.mul_apply, ← hb, map_mul, map_pow, ← ha, mul_pow, pow_right_comm, mul_div_mul_left _ _ (by positivity)]
    obtain ⟨c, hc⟩ := (mem (a - 1)).1 ⟨z, (algebraMap K (CyclotomicField N K)).injective (by
      rw [map_pow, hz, div_pow, ← map_pow, pow_right_comm, hy, σ.commutes, zpow_sub₀ x0]; simp)⟩
    rw [map_zpow₀, ← ha, ← zpow_natCast, ← zpow_mul, show a * h = h + N * c by rw [e]; linear_combination h * hc, zpow_add₀ z0, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow, mul_one]
  have r1 : r ^ N = 1 := (algebraMap K (CyclotomicField N K)).injective (by rw [map_pow, hr, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow, map_one])
  have r2 := congrArg (algebraMap K (CyclotomicField N K)) (torsion hN r1)
  rw [map_pow, hr, map_one, ← zpow_natCast, ← zpow_mul, hζ.zpow_eq_one_iff_dvd, e, mul_comm g, mul_dvd_mul_iff_left (by rintro rfl; omega)] at r2
  exact ((mem _).2 r2).imp fun z hz => hz.trans (zpow_natCast ..)

theorem s_chevalley (K : Type) [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] : St_chevalley K := by
  refine ⟨_, Units.torsionOrder_pos K, fun v N hN => ?_⟩
  obtain ⟨R, hR, hRx⟩ := sUnitsModPowersFinite_holds K {v} N hN
  have : NeZero N := ⟨hN.ne'⟩
  have : NeZero (N : K) := ⟨by exact_mod_cast hN.ne'⟩
  choose T hd hT using Proofs₂.ChevalleyUnitCongruence.one_rho powerOfLocallyAlmostEverywherePower_holds {v} (CyclotomicField N K) N hN _ (IsCyclotomicExtension.zeta_spec N K _)
  refine ⟨R.biUnion T, Finset.disjoint_singleton_right.1 ((Finset.disjoint_biUnion_left _ _ _).2 fun ρ _ => hd ρ), fun x hx h => ?_⟩
  obtain ⟨ρ, hρ, y, hy, rfl⟩ := hRx x ⟨hx.1, fun u _ => hx.2 u (by simp)⟩
  obtain ⟨w, hw⟩ := hT ρ y hy 1 fun u hu => by simpa using h u (Finset.mem_biUnion.2 ⟨ρ, hρ, hu⟩)
  obtain ⟨z, hz⟩ := Chevalley.descend hN (hR ρ hρ).1 hw
  exact ⟨z * y ^ Units.torsionOrder K, by rw [mul_pow, hz, mul_pow, pow_right_comm]⟩

end GeneralLinearForms.Pairs
