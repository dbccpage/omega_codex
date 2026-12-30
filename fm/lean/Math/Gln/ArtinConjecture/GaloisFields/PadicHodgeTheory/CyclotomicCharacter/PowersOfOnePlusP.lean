import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.AxSenTate
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Polynomial ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent
namespace ArtinGaloisProofs.eps178
variable {p : ℕ} [Fact p.Prime]

theorem irred_cyc (n : ℕ) : Irreducible (cyclotomic (p ^ (n + 1)) ℚ_[p]) := by
  have hp : p.Prime := Fact.out
  have hm : (cyclotomic (p ^ (n + 1)) ℤ_[p]).Monic := cyclotomic.monic _ _
  have key : Irreducible (cyclotomic (p ^ (n + 1)) ℤ_[p]) := by
    set P : ℤ_[p][X] := (cyclotomic (p ^ (n + 1)) ℤ_[p]).comp (X + 1) with hP
    have hPm : P.Monic := by
      rw [hP, show (X + 1 : ℤ_[p][X]) = X + C 1 by simp]
      exact hm.comp_X_add_C 1
    have hE : P.IsEisensteinAt (Ideal.span {(p : ℤ_[p])}) := by
      have hZ := cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt (p := p) n
      have e : P = ((cyclotomic (p ^ (n + 1)) ℤ).comp (X + 1)).map (Int.castRingHom ℤ_[p]) := by
        rw [hP, Polynomial.map_comp, map_cyclotomic]; simp
      have hd : (((cyclotomic (p ^ (n + 1)) ℤ).comp (X + 1)).map (Int.castRingHom ℤ_[p])).natDegree =
          ((cyclotomic (p ^ (n + 1)) ℤ).comp (X + 1)).natDegree :=
        Polynomial.natDegree_map_eq_of_injective Int.cast_injective _
      refine hPm.isEisensteinAt_of_mem_of_notMem ?_ ?_ ?_
      · rw [Ne, Ideal.span_singleton_eq_top]
        exact PadicInt.prime_p.not_isUnit
      · intro i hi
        rw [e, hd] at hi
        have h := hZ.mem hi
        rw [Ideal.submodule_span_eq, Ideal.mem_span_singleton] at h
        rw [e, coeff_map, Ideal.mem_span_singleton]
        simpa using map_dvd (Int.castRingHom ℤ_[p]) h
      · intro h
        apply hZ.notMem
        rw [e, coeff_map, Ideal.span_singleton_pow, ← PadicInt.norm_le_pow_iff_mem_span_pow _ 2] at h
        rw [Ideal.submodule_span_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        simpa using (PadicInt.norm_int_le_pow_iff_dvd).1 h
    have hI : (Ideal.span {(p : ℤ_[p])}).IsPrime :=
      (Ideal.span_singleton_prime PadicInt.prime_p.ne_zero).2 PadicInt.prime_p
    have hpos : 0 < P.natDegree := by
      rw [hP, natDegree_comp, show (X + 1 : ℤ_[p][X]) = X + C 1 by simp, natDegree_X_add_C, mul_one,
        natDegree_cyclotomic]
      exact Nat.totient_pos.2 (pow_pos hp.pos _)
    have hirr : Irreducible P := hE.irreducible hI hPm.isPrimitive hpos
    have hh := hirr.map (algEquivAevalXAddC (-1 : ℤ_[p]))
    convert hh using 1
    simp [hP, comp_assoc, algEquivAevalXAddC, ← comp_eq_aeval]
  have h := (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ_[p])).1 key
  rwa [map_cyclotomic] at h

theorem exists_eps (n a : ℕ) (ha : a.Coprime p) :
    ∃ g : Γ p, ((padicCyclotomicCharacter₄ g : ℤ_[p]ˣ) : ℤ_[p]).toZModPow (n + 1) = (a : ZMod (p ^ (n + 1))) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qp p) (p ^ (n + 1))
  have hz' : IsPrimitiveRoot (z ^ a) (p ^ (n + 1)) := hz.pow_of_coprime a (ha.pow_right _)
  have hm : ∀ y : Qp p, IsPrimitiveRoot y (p ^ (n + 1)) →
      minpoly ℚ_[p] y = cyclotomic (p ^ (n + 1)) ℚ_[p] := fun y hy ↦
    (hy.minpoly_eq_cyclotomic_of_irreducible (irred_cyc n)).symm
  obtain ⟨g, hg⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := ℚ_[p]) (E := Qp p)).1
    ((hm _ hz').trans (hm _ hz).symm)
  refine ⟨g, ?_⟩
  have hs := cyclotomicCharacter.spec p g.toRingEquiv z hz.pow_eq_one
  change g z = z ^ (((padicCyclotomicCharacter₄ g : ℤ_[p]ˣ) : ℤ_[p]).toZModPow (n + 1)).val at hs
  have hg' : g z = z ^ a := hg
  rw [hg'] at hs
  rw [pow_eq_pow_mod a hz.pow_eq_one] at hs
  have hmod := hz.pow_inj (Nat.mod_lt _ (NeZero.pos _)) (ZMod.val_lt _) hs
  rw [← ZMod.natCast_zmod_val (((padicCyclotomicCharacter₄ g : ℤ_[p]ˣ) : ℤ_[p]).toZModPow (n + 1)), ← hmod, ZMod.natCast_mod]

omit [Fact p.Prime] in
theorem pow_sub_one_dvd (k j : ℕ) : p ^ (k + 1) ∣ (1 + p) ^ (j * p ^ k) - 1 := by
  have hone : (1 : ℕ) ≤ (1 + p) ^ (j * p ^ k) := Nat.one_le_pow _ _ (by omega)
  rw [← Int.natCast_dvd_natCast, Nat.cast_sub hone]
  push_cast
  have h := dvd_sub_pow_of_dvd_sub (R := ℤ) (p := p) (a := 1 + p) (b := 1) (by simp) k
  rw [one_pow] at h
  refine h.trans ?_
  rw [mul_comm j, pow_mul]
  simpa using sub_dvd_pow_sub_pow ((1 + (p : ℤ)) ^ p ^ k) 1 j

theorem eps178_main : Eps178 (p := p) := by
  intro G' hN hO m₀
  have hp : p.Prime := Fact.out
  have : Finite (Γ p ⧸ G') := G'.quotient_finite_of_isOpen hO
  have hi : 0 < G'.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  set N := G'.index * p ^ (m₀ + 1) with hNdef
  have hN0 : N ≠ 0 := mul_ne_zero hi.ne' (pow_ne_zero _ hp.ne_zero)
  set b := (1 + p) ^ N - 1 with hb
  have hone : 1 < (1 + p) ^ N := Nat.one_lt_pow hN0 (by have := hp.one_lt; omega)
  have hb0 : b ≠ 0 := by omega
  set m := padicValNat p b with hm
  have hge : m₀ + 2 ≤ m := (padicValNat_dvd_iff_le hb0).1 (pow_sub_one_dvd (m₀ + 1) _)
  obtain ⟨g, hg⟩ := exists_eps (p := p) m (1 + p) (Nat.coprime_add_self_left.2 (Nat.coprime_one_left p))
  have hmap : ((padicCyclotomicCharacter₄ (g ^ N) : ℤ_[p]ˣ) : ℤ_[p]) = ((padicCyclotomicCharacter₄ g : ℤ_[p]ˣ) : ℤ_[p]) ^ N := by
    have h : padicCyclotomicCharacter₄ (g ^ N) = padicCyclotomicCharacter₄ g ^ N :=
      map_pow ((cyclotomicCharacter (Qp p) p).comp (MulSemiringAction.toRingAut (Γ p) (Qp p))) g N
    rw [h]; rfl
  have hB : (((padicCyclotomicCharacter₄ (g ^ N) : ℤ_[p]ˣ) : ℤ_[p]) - 1).toZModPow (m + 1) = (b : ZMod (p ^ (m + 1))) := by
    rw [map_sub, map_one, hmap, map_pow, hg, hb, Nat.cast_sub hone.le]
    push_cast; rfl
  refine ⟨m, g ^ N, by omega, by omega, ?_, ?_, ?_⟩
  · rw [hNdef, pow_mul]
    exact pow_mem (G'.pow_index_mem g) _
  · unfold EpsNear
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, ← PadicInt.zmod_cast_comp_toZModPow m (m + 1) (by omega),
      RingHom.comp_apply, hB, map_natCast, ZMod.natCast_eq_zero_iff]
    exact pow_padicValNat_dvd
  · unfold EpsNear
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, hB, ZMod.natCast_eq_zero_iff]
    exact pow_succ_padicValNat_not_dvd hb0

end ArtinGaloisProofs.eps178
