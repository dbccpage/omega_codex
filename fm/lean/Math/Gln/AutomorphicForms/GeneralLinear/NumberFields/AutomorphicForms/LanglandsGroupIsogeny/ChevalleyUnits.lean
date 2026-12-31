import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.Steps
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField IsDedekindDomain NumberField.Units
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Unique.ChevalleyUnitsSchinzel
variable {k : Type} [Field k] [NumberField k]

theorem root_unit {m : ℕ} (hm : 0 < m) (u : (𝓞 k)ˣ) (z : k) (h : z ^ m = (u.1 : k)) : ∃ v : (𝓞 k)ˣ, (v.1 : k) = z ∧ v ^ m = u := by
  have hi : IsIntegral ℤ z := IsIntegral.of_pow hm (h ▸ u.1.2)
  obtain ⟨z, rfl⟩ : ∃ t : 𝓞 k, (t : k) = z := ⟨⟨z, hi⟩, rfl⟩
  have e : z ^ m = u.1 := RingOfIntegers.ext (by simpa using h)
  obtain ⟨v, hv⟩ := (isUnit_pow_iff hm.ne').1 (e ▸ u.isUnit)
  exact ⟨v, by rw [hv], Units.ext (by rw [Units.val_pow_eq_pow_val, hv, e])⟩

theorem root_pow {m : ℕ} (hm : 0 < m) (z : k) (h : z ^ m = 1) : z ^ torsionOrder k = 1 := by
  obtain ⟨v, rfl, hv⟩ := root_unit hm 1 z (by simpa using h)
  have := pow_torsionOrder_eq_one k (ζ := v) (isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, hv⟩)
  have := congrArg (fun t : (𝓞 k)ˣ => (t.1 : k)) this
  simpa using this

theorem schinzel {M : ℕ} (hM : 0 < M) {L : Type} [Field L] [Algebra k L] [IsCyclotomicExtension {M} k L] (x : kˣ) (y : L) (hy : y ^ M = algebraMap k _ x) :
    ∃ z : k, z ^ M = x ^ torsionOrder k := by
  have : NeZero M := ⟨hM.ne'⟩
  have : NeZero (M : k) := ⟨by exact_mod_cast hM.ne'⟩
  have := IsCyclotomicExtension.finiteDimensional {M} k L
  have hζ := IsCyclotomicExtension.zeta_spec M k L
  set ζ := IsCyclotomicExtension.zeta M k L
  have := IsCyclotomicExtension.isGalois {M} k L
  have hc := (IsCyclotomicExtension.isMulCommutative {M} k L).1.1
  have y0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hM.ne', eq_comm, map_eq_zero] at hy; exact x.ne_zero hy
  let H : Subgroup kˣ := (powMonoidHom M).range
  let d := orderOf (x : kˣ ⧸ H)
  have key (e : ℕ) : d ∣ e ↔ ∃ z : k, z ^ M = x ^ e := by
    rw [orderOf_dvd_iff_pow_eq_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    constructor
    · rintro ⟨z, hz⟩; exact ⟨z, by simpa using congrArg Units.val hz⟩
    · rintro ⟨z, hz⟩
      have z0 : z ≠ 0 := by
        rintro rfl
        rw [zero_pow hM.ne'] at hz; exact pow_ne_zero _ x.ne_zero hz.symm
      exact ⟨.mk0 z z0, Units.ext (by simpa using hz)⟩
  obtain ⟨c, hd⟩ : d ∣ M := (key M).2 ⟨x, rfl⟩
  have fx (σ : Gal(L/k)) : σ (ζ ^ c) = ζ ^ c := by
    obtain ⟨a, ha⟩ : ∃ a, σ ζ = ζ ^ (a + 1) := by
      obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one (ξ := σ ζ) (by rw [← map_pow, hζ.pow_eq_one, map_one])
      exact ⟨i + (M - 1), by rw [add_assoc, Nat.sub_add_cancel hM, pow_add, hζ.pow_eq_one, mul_one, hi]⟩
    have s0 : σ y ≠ 0 := by simpa using y0
    obtain ⟨t, ht⟩ : y ^ (a + 1) / σ y ∈ Set.range (algebraMap k L) := by
      refine (IsGalois.mem_range_algebraMap_iff_fixed _).2 fun τ => ?_
      obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one (ξ := τ y / y) (by
        rw [div_pow, ← map_pow, hy, AlgEquiv.commutes, div_self]; simp)
      have e : τ y = ζ ^ i * y := by rw [hi]; field_simp
      have e2 : τ (σ y) = σ (τ y) := by rw [← AlgEquiv.mul_apply, hc, AlgEquiv.mul_apply]
      have z0 : ζ ≠ 0 := hζ.ne_zero hM.ne'
      rw [map_div₀, map_pow, e2, e, map_mul, map_pow, ha, mul_pow, ← pow_mul, ← pow_mul, mul_comm i]
      field_simp
    obtain ⟨b, rfl⟩ : d ∣ a := (key a).2 ⟨t, (algebraMap k L).injective (by
      rw [map_pow, ht, div_pow, ← map_pow, ← pow_mul, mul_comm, pow_mul, hy, AlgEquiv.commutes, pow_succ, map_pow, mul_div_cancel_right₀]
      simp)⟩
    rw [map_pow, ha, ← pow_mul, add_mul, one_mul, pow_add, mul_right_comm, ← hd, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  obtain ⟨η, hη⟩ := (IsGalois.mem_range_algebraMap_iff_fixed _).2 fx
  have hp : IsPrimitiveRoot η d := by
    have := hζ.pow hM (a := c) (b := d) (by rw [hd, mul_comm])
    rw [← hη] at this
    exact this.of_map_of_injective (algebraMap k L).injective
  refine (key _).1 (hp.dvd_of_pow_eq_one _ (root_pow (Nat.pos_of_mul_pos_right (hd ▸ hM)) η hp.pow_eq_one))

theorem sep : ∃ N : ℕ, 0 < N ∧ ∀ ε ∈ torsion k, (N : 𝓞 k) ∣ ε.1 - 1 → ε = 1 := by
  have := Fintype.ofFinite (torsion k)
  let P : 𝓞 k := ∏ ε : torsion k with ε.1 ≠ 1, (ε.1.1 - 1)
  have P0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun ε h => sub_ne_zero.2 (by simpa using h)
  have n0 : Algebra.norm ℤ P ≠ 0 := by rwa [Algebra.norm_ne_zero_iff]
  refine ⟨(Algebra.norm ℤ P).natAbs + 1, by omega, fun ε h hd => by_contra fun n => ?_⟩
  have : ε.1 - 1 ∣ P := Finset.dvd_prod_of_mem (a := (⟨ε, h⟩ : torsion k)) (fun ε : torsion k => ε.1.1 - 1) (by simpa using n)
  have := map_dvd (Algebra.norm ℤ) (hd.trans this)
  rw [← map_natCast (algebraMap ℤ (𝓞 k)), Algebra.norm_algebraMap] at this
  have := (dvd_pow_self _ (Module.finrank_pos (R := ℤ) (M := 𝓞 k)).ne').trans this
  have := Nat.le_of_dvd (Int.natAbs_pos.2 n0) (Int.natCast_dvd.1 this)
  omega

theorem exponent {N : ℕ} (hN : 0 < N) : ∃ e : ℕ, 0 < e ∧ ∀ u : (𝓞 k)ˣ, (N : 𝓞 k) ∣ (u ^ e).1 - 1 := by
  let I : Ideal (𝓞 k) := Ideal.span {(N : 𝓞 k)}
  have : Finite (𝓞 k ⧸ I) := Ideal.finiteQuotientOfFreeOfNeBot I (by simpa [I] using hN.ne')
  refine ⟨Nat.card (𝓞 k ⧸ I)ˣ, Nat.card_pos, fun u => ?_⟩
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  have := congrArg Units.val (pow_card_eq_one' (x := Units.map (Ideal.Quotient.mk I).toMonoidHom u))
  rw [← map_pow] at this
  rw [map_one]; exact this

end GeneralLinearForms.Unique.ChevalleyUnitsSchinzel

open GeneralLinearForms.Unique.ChevalleyUnitsSchinzel GeneralLinearForms.ConverseTheoremPreliminaries in
theorem GeneralLinearForms.Unique.chevalleySUnitCongruence_holds_schinzel : GeneralLinearForms.Unique.ChevalleySUnitCongruence := by
  intro k _ _ n hn
  obtain ⟨N, hN, h1⟩ := sep (k := k)
  obtain ⟨e, he, h2⟩ := exponent (k := k) hN
  have w0 := torsionOrder_pos k
  set M := n * e * torsionOrder k with hMd
  have hM : 0 < M := by positivity
  obtain ⟨R, -, hR⟩ := GeneralLinearForms.Main.Top.sUnitsModPowersFinite_holds k ∅ M hM
  have : NeZero M := ⟨hM.ne'⟩
  have : NeZero (M : k) := ⟨by exact_mod_cast hM.ne'⟩
  choose T _ hT using fun ρ : k => GeneralLinearForms.Proofs₂.ChevalleyUnitCongruence.one_rho GeneralLinearForms.Main.Top.powerOfLocallyAlmostEverywherePower_holds ∅
    (CyclotomicField M k) M hM _ (IsCyclotomicExtension.zeta_spec M k (CyclotomicField M k)) ρ
  refine ⟨N * ∏ v ∈ R.biUnion T, v.asIdeal.absNorm, Nat.mul_pos hN (Finset.prod_pos fun v _ =>
    zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v)), fun u hu => ?_⟩
  have u0 : (u.1 : k) ≠ 0 := by simp
  obtain ⟨ρ, hρ, y, hy, e1⟩ := hR (u.1 : k) ⟨u0, fun v _ => v.valuation_eq_one_iff_notMem.2 fun h =>
    v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h u.isUnit)⟩
  obtain ⟨s, hs⟩ := hT ρ y hy 1 fun v hv => by
    rw [pow_one, ← e1]
    have : u.1 - 1 ∈ v.asIdeal := by
      refine Ideal.mem_of_dvd _ (dvd_trans ?_ hu) (Ideal.absNorm_mem _)
      exact Nat.cast_dvd_cast ((Finset.dvd_prod_of_mem _ (Finset.mem_biUnion.2 ⟨ρ, hρ, hv⟩)).mul_left _)
    simpa using (v.valuation_lt_one_iff_mem (K := k) _).2 this
  obtain ⟨z, hz⟩ := schinzel hM (.mk0 _ u0) (s * algebraMap k _ y) (by
    rw [mul_pow, hs, ← map_pow, ← map_mul, ← e1]; rfl)
  obtain ⟨v, -, hv⟩ := root_unit hM (u ^ torsionOrder k) z (by simpa using hz)
  refine ⟨v ^ e, ?_⟩
  have ht : u * ((v⁻¹ ^ n) ^ e) ∈ torsion k := isOfFinOrder_iff_pow_eq_one.2 ⟨_, w0, by
    rw [mul_pow, ← hv, ← pow_mul, ← pow_mul, ← mul_assoc, ← hMd, ← mul_pow, mul_inv_cancel, one_pow]⟩
  have := h1 _ ht (by
    have a : (N : 𝓞 k) ∣ u.1 - 1 := dvd_trans (Nat.cast_dvd_cast (dvd_mul_right _ _)) hu
    have b := h2 (v⁻¹ ^ n)
    convert (a.mul_right ((v⁻¹ ^ n) ^ e).1).add b using 1
    rw [Units.val_mul]; ring)
  rw [inv_pow, inv_pow, mul_inv_eq_one] at this
  rw [this, ← pow_mul, ← pow_mul, mul_comm]
