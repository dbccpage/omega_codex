import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.LocalError
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace ArtinAllFieldsProofs.DualNumberNormalField
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing

theorem padic_pow_ne_one {p : ℕ} [hp : Fact p.Prime] (hodd : p ≠ 2) {x : ℤ_[p]} (hu : IsUnit x) (hx : (p : ℤ_[p]) ∣ x - 1)
    (h1 : x ≠ 1) {n : ℕ} (hn : n ≠ 0) : x ^ n ≠ 1 := by
  intro e
  have pr : Prime (p : ℤ_[p]) := PadicInt.prime_p
  have odd : Odd p := hp.out.odd_of_ne_two hodd
  have nd : ¬ (p : ℤ_[p]) ∣ x := fun d => pr.not_isUnit (isUnit_of_dvd_unit d hu)
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.out.one_lt.ne'
  have A := emultiplicity_pow_prime_pow_sub_pow_prime_pow (y := (1 : ℤ_[p])) pr odd (by simpa using hx) nd a
  rw [one_pow] at A
  set z := x ^ p ^ a
  have hz : (p : ℤ_[p]) ∣ z - 1 := hx.trans (by simpa using sub_dvd_pow_sub_pow x 1 (p ^ a))
  have nz : ¬ (p : ℤ_[p]) ∣ z := fun d => pr.not_isUnit (isUnit_of_dvd_unit d (hu.pow _))
  have nm : ¬ (p : ℤ_[p]) ∣ (m : ℤ_[p]) := by
    intro d
    have u : IsUnit (m : ℤ_[p]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2
      ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hm))
    exact pr.not_isUnit (isUnit_of_dvd_unit d u)
  have B := emultiplicity_pow_sub_pow_of_prime pr (y := (1 : ℤ_[p])) (by simpa using hz) nz nm
  rw [one_pow, ← pow_mul, e, sub_self, emultiplicity_zero, A] at B
  have fin : FiniteMultiplicity (p : ℤ_[p]) (x - 1) := FiniteMultiplicity.of_not_isUnit pr.not_isUnit (sub_ne_zero.2 h1)
  have : emultiplicity (p : ℤ_[p]) (x - 1) ≠ ⊤ := by rw [Ne, emultiplicity_eq_top]; exact not_not.2 fin
  exact (WithTop.add_ne_top.2 ⟨this, WithTop.natCast_ne_top a⟩) B.symm

theorem eps_zpow_ne_one {p : ℕ} [Fact p.Prime] {D : Setting p} (g : D.K.G) (h : D.K.ε g ≠ 1) {j : ℤ} (hj : j ≠ 0) :
    D.K.ε g ^ j ≠ 1 := by
  intro e
  have mu : (p : ℤ_[p]) ∣ ((D.K.ε g : ℤ_[p]ˣ) : ℤ_[p]) - 1 := D.K.mu g.1 g.2
  have e' : D.K.ε g ^ j.natAbs = 1 := by
    rcases Int.natAbs_eq j with hj' | hj'
    · rw [hj', zpow_natCast] at e; exact e
    · rw [hj', zpow_neg, inv_eq_one, zpow_natCast] at e; exact e
  have h1 : ((D.K.ε g : ℤ_[p]ˣ) : ℤ_[p]) ≠ 1 := fun k => h (Units.ext k)
  exact padic_pow_ne_one D.K.odd (Units.isUnit _) mu h1 (Int.natAbs_ne_zero.2 hj) (by rw [← Units.val_pow_eq_pow_val, e', Units.val_one])

theorem padicInt_ringHom_injective {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [CharZero O] (f : ℤ_[p] →+* O) :
    Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  by_contra ne
  have e := PadicInt.unitCoeff_spec ne
  rw [e, map_mul, map_pow, map_natCast] at hz
  rcases mul_eq_zero.1 hz with h | h
  · exact ((PadicInt.unitCoeff ne).isUnit.map f).ne_zero h
  · exact pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) h

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p}

theorem epow_sub_ne_zero (v : DistinguishedWildPrimes D) (g : Dec v.1.1) (hg : D.K.ε g.1 ≠ 1) {i k : Fin D.N} (hik : i ≠ k) {h h' : ℤ}
    (hi : (blk D 0).wt v.1 i.1 = some h) (hk : (blk D 0).wt v.1 k.1 = some h') : (epow O g.1 h : O) - epow O g.1 h' ≠ 0 := by
  rw [FlaggedLoci.blk_wt] at hi hk
  have hh : h - h' ≠ 0 := by
    rw [← hi.2, ← hk.2]
    have : (i : ℤ) ≠ k := fun e => hik (Fin.ext (by exact_mod_cast e))
    have κ0 : (D.κ : ℤ) ≠ 0 := by exact_mod_cast D.κ_pos.ne'
    have s0 : (if up v.1.1 = true then (1 : ℤ) else -1) ≠ 0 := by split_ifs <;> norm_num
    intro e
    have : (if up v.1.1 = true then (1 : ℤ) else -1) * D.κ * ((k : ℤ) - i) = 0 := by
      simp only [Nat.cast_zero, add_zero] at e; linear_combination e
    rcases mul_eq_zero.1 this with h0 | h0
    · exact (mul_ne_zero s0 κ0) h0
    · exact ‹(i : ℤ) ≠ k› (by linarith)
  simp only [epow, Algebra.algebraMap_self, RingHom.id_apply]
  rw [sub_ne_zero, Ne, (padicInt_ringHom_injective (padicIntHom p O)).eq_iff, Units.val_inj]
  intro e
  apply eps_zpow_ne_one g.1 hg hh
  rw [zpow_sub, e, mul_inv_cancel]

theorem algebraMap_ne_zero {R : Type} [CommRing R] [IsDomain R] [Algebra O R] (hp : (p : R) ≠ 0) {o : O} (ho : o ≠ 0) :
    algebraMap O R o ≠ 0 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hp0 : (p : O) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨e, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hp0 hϖ
  have hϖ0 : algebraMap O R ϖ ≠ 0 := by
    intro z
    rcases e with _ | e
    · have pu : IsUnit (p : O) := by rw [hu, pow_zero, mul_one]; exact u.isUnit
      exact (IsLocalRing.mem_maximalIdeal _).1 (IsScal.p_mem : (p : O) ∈ maximalIdeal O) pu
    · apply hp
      rw [← map_natCast (algebraMap O R), hu, map_mul, map_pow, z]
      simp
  obtain ⟨n, w, hw⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ho hϖ
  rw [hw, map_mul, map_pow]
  exact mul_ne_zero ((w.isUnit.map _).ne_zero) (pow_ne_zero _ hϖ0)

end ArtinAllFieldsProofs.DualNumberNormalField
