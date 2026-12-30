import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.OpenSubgroups
noncomputable section
open scoped NumberField
namespace ArtinSoluble.Cheb
open Filter Topology
variable {p : ℕ} [hp : Fact p.Prime] {v : QPlace} {g φ : GQ}

def padicCyclotomicCharacter₂ (p : ℕ) [Fact p.Prime] : GQ →ₜ* ℤ_[p]ˣ :=
  ⟨(cyclotomicCharacter Qb p).comp (MulSemiringAction.toRingAut GQ Qb),
    cyclotomicCharacter.continuous p ℚ Qb⟩

theorem cast_eq_of_pow {n a b : ℕ} [NeZero n] {z : Qb} (hz : IsPrimitiveRoot z n)
    (h : z ^ a = z ^ b) : (a : ZMod n) = b := by
  rw [ZMod.natCast_eq_natCast_iff]
  have := (hz.isOfFinOrder (NeZero.ne n)).pow_eq_pow_iff_modEq.1 h
  rwa [← hz.eq_orderOf] at this

theorem toZModPow_padicCyclotomicCharacter {n a : ℕ} {z : Qb} (hz : IsPrimitiveRoot z (p ^ n)) (h : g z = z ^ a) :
    PadicInt.toZModPow n (padicCyclotomicCharacter₂ p g : ℤ_[p]) = a := by
  have := cyclotomicCharacter.spec p (MulSemiringAction.toRingAut GQ Qb g) z hz.pow_eq_one
  rw [← cast_eq_of_pow hz (this.symm.trans h), ZMod.natCast_zmod_val]; rfl

theorem padicCyclotomicCharacter_eq_natCast {a : ℕ} (h : ∀ (n : ℕ) (z : Qb), z ^ p ^ n = 1 → g z = z ^ a) :
    (padicCyclotomicCharacter₂ p g : ℤ_[p]) = a := PadicInt.ext_of_toZModPow.1 fun n => by
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (p ^ n)
  rw [toZModPow_padicCyclotomicCharacter hz (h n z hz.pow_eq_one), map_natCast]

theorem coprime_char (hv : v.char ≠ p) (n : ℕ) : (p ^ n).Coprime v.char :=
  ((Nat.coprime_primes hp.out v.char_prime).2 hv.symm).pow_left n

theorem padicCyclotomicCharacter_inertia (hv : v.char ≠ p) (hg : g ∈ v.I) : padicCyclotomicCharacter₂ p g = 1 := Units.ext <| by
  simpa using padicCyclotomicCharacter_eq_natCast (p := p) (g := g) (a := 1) fun n z hz => by
    rw [pow_one]; exact QPlace.apply_root_of_mem_I hg (coprime_char hv n) hz

theorem padicCyclotomicCharacter_frobenius (hv : v.char ≠ p) (h : v.IsFrob φ) : (padicCyclotomicCharacter₂ p φ : ℤ_[p]) * v.char = 1 := by
  rw [← padicCyclotomicCharacter_eq_natCast fun n z hz => h.inv_apply_root (coprime_char hv n) hz]; simp

theorem padicCyclotomicCharacter_surjective : Function.Surjective (padicCyclotomicCharacter₂ p) := fun a => by
  suffices (a : ℤ_[p]) ∈ Set.range fun g => (padicCyclotomicCharacter₂ p g : ℤ_[p]) from this.imp fun _ => Units.ext
  rw [← (isCompact_range (f := fun g => (padicCyclotomicCharacter₂ p g : ℤ_[p]))
    (Units.continuous_val.comp (padicCyclotomicCharacter₂ p).continuous)).isClosed.closure_eq, Metric.mem_closure_range_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (p ^ n)
  have hz' := hz.pow_of_coprime _ (ZMod.val_coe_unit_coprime (Units.map (PadicInt.toZModPow n).toMonoidHom a))
  have h0 := pow_pos hp.out.pos n
  obtain ⟨g, hg⟩ := IsConjRoot.exists_algEquiv (K := ℚ) (L := Qb)
    ((Polynomial.cyclotomic_eq_minpoly_rat hz' h0).symm.trans (Polynomial.cyclotomic_eq_minpoly_rat hz h0))
  refine ⟨g, lt_of_le_of_lt ?_ hn⟩
  rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
    map_sub, toZModPow_padicCyclotomicCharacter hz hg]
  simp

theorem minkowski {C : Subgroup GQ} (hC : IsClosed (C : Set GQ)) (h : ∀ v : QPlace, v.I ≤ C) :
    C = ⊤ := by
  refine (ProfiniteGrp.closedSubgroup_eq_sInf_open ⟨C, hC⟩).trans (sInf_eq_top.2 ?_)
  rintro U ⟨hU, hle⟩
  obtain ⟨N, hN, rfl⟩ := GQ.exists_field hU
  have := FrobeniusInertiaGalois₂.nf N
  rw [← Subgroup.index_eq_one, FrobeniusInertiaGalois₂.Gal, ← IntermediateField.finrank_eq_fixingSubgroup_index]
  by_contra hne
  obtain ⟨Q, hQ, hr⟩ := NumberField.exists_not_isUnramifiedAt_int (K := N) (𝒪 := 𝓞 N) hne
  obtain ⟨P, hP, rfl⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := AlgebraicIntegers₃) Q (by
    rw [(RingHom.injective_iff_ker_eq_bot (algebraMap (𝓞 N) AlgebraicIntegers₃)).1
      (FaithfulSMul.algebraMap_injective _ _)]
    exact bot_le)
  exact hr (FrobeniusInertiaGalois₂.unram_int N P ((h ⟨P, hP⟩).trans hle))

theorem padicCyclotomicCharacter_surjOn_inertia (hv : v.char = p) (a : ℤ_[p]ˣ) : ∃ g ∈ v.I, padicCyclotomicCharacter₂ p g = a := by
  obtain ⟨g, rfl⟩ := padicCyclotomicCharacter_surjective a
  refine (minkowski (C := (v.I.map (padicCyclotomicCharacter₂ p).toMonoidHom).comap (padicCyclotomicCharacter₂ p).toMonoidHom)
    ((v.isClosed_I.isCompact.image (padicCyclotomicCharacter₂ p).continuous).isClosed.preimage (padicCyclotomicCharacter₂ p).continuous)
    fun w x hx => ?_).ge (Subgroup.mem_top g)
  by_cases hw : w.char = p
  · obtain ⟨h, rfl⟩ := QPlace.exists_smul_eq (hv.trans hw.symm)
    exact ⟨_, QPlace.mem_I_smul.1 hx, by simp⟩
  · exact ⟨1, one_mem _, (map_one _).trans (padicCyclotomicCharacter_inertia hw hx).symm⟩

theorem exists_cyc (q : ℕ) [NeZero q] : ∃ χ : GQ →* (ZMod q)ˣ, IsOpen (χ.ker : Set GQ) ∧
    ∀ v : QPlace, q.Coprime v.char → v.I ≤ χ.ker ∧ ∀ φ, v.IsFrob φ → (χ φ⁻¹ : ZMod q) = v.char := by
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb q
  have key : ∀ (g : GQ) (a : ℕ), g z = z ^ a → (hz.autToPow ℚ g : ZMod q) = a := fun g a h => by
    rw [← cast_eq_of_pow hz ((hz.autToPow_spec ℚ g).trans h), ZMod.natCast_zmod_val]
  have hle : MulAction.stabilizer GQ z ≤ (hz.autToPow ℚ).ker := fun g hg =>
    Units.ext (by simpa using key g 1 (by simpa using hg))
  exact ⟨hz.autToPow ℚ, Subgroup.isOpen_mono hle (stabilizer_isOpen_of_isIntegral z), fun v hv =>
    ⟨fun g hg => hle (QPlace.apply_root_of_mem_I hg hv hz.pow_eq_one),
      fun φ h => key _ _ (h.inv_apply_root hv hz.pow_eq_one)⟩⟩

theorem exists_unram_fixed (v : QPlace) {n : ℕ} (hn : n ≠ 0) : ∃ U : Subgroup GQ, U.Normal ∧
    IsOpen (U : Set GQ) ∧ v.I ≤ U ∧ ∀ φ, v.IsFrob φ → ∀ k : ℕ, φ ^ k ∈ U → n ∣ k := by
  have h1 := Nat.one_lt_pow hn v.char_prime.one_lt
  have h2 := fun k => Nat.one_le_pow k _ v.char_prime.pos
  have : NeZero (v.char ^ n - 1) := ⟨by omega⟩
  obtain ⟨χ, ho, H⟩ := exists_cyc (v.char ^ n - 1)
  obtain ⟨hI, hF⟩ := H v (Nat.Coprime.coprime_dvd_right (dvd_pow_self _ hn)
    ((Nat.coprime_self_sub_left h1.le).2 (Nat.coprime_one_left _)))
  refine ⟨χ.ker, inferInstance, ho, hI, fun φ hφ k hk => ?_⟩
  have h3 : v.char ^ n - 1 ∣ v.char ^ k - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (h2 k), Nat.cast_pow, ← hF φ hφ,
      ← Units.val_pow_eq_pow_val, ← map_pow, inv_pow, MonoidHom.mem_ker.1 (inv_mem hk)]
    simp
  rw [Nat.dvd_iff_mod_eq_zero] at h3 ⊢
  rw [Nat.pow_sub_one_mod_pow_sub_one] at h3
  by_contra h
  have := Nat.one_lt_pow h v.char_prime.one_lt
  omega

theorem exists_aux_prime (hv : v.char ≠ p) (n : ℕ) : ∃ q d : ℕ, q.Prime ∧ v.char < q ∧
    q = d * p ^ (n + 1) + 1 ∧ (v.char : ZMod q) ^ (d * p ^ n) ≠ 1 := by
  obtain ⟨τ, hτ⟩ := v.exists_isTameGen
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (p ^ (n + 1))
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (v.char : Qb) hp.out.pos
  obtain ⟨w, hw, -, H⟩ := GQ.chebotarev (U := MulAction.stabilizer GQ z ⊓ MulAction.stabilizer GQ y)
    ((stabilizer_isOpen_of_isIntegral z).inter (stabilizer_isOpen_of_isIntegral y)) τ (v.char + p)
  obtain ⟨φ, hφ⟩ := w.exists_isFrob
  have e1 : φ⁻¹ (τ z) = z := (H φ hφ).1
  have e2 : φ⁻¹ (τ y) = y := (H φ hφ).2
  rw [QPlace.apply_root_of_mem_I hτ.1 (coprime_char hv _) hz.pow_eq_one,
    hφ.inv_apply_root (coprime_char (by omega) _) hz.pow_eq_one] at e1
  obtain ⟨d, hd⟩ := (Nat.modEq_iff_dvd' w.char_prime.one_le).1
    ((ZMod.natCast_eq_natCast_iff _ _ _).1 (cast_eq_of_pow hz ((pow_one z).trans e1.symm)))
  have hq : w.char = d * p ^ (n + 1) + 1 := by rw [mul_comm]; omega
  refine ⟨w.char, d, w.char_prime, by omega, hq, fun h => ?_⟩
  have hnot : ∀ k : ℕ, 0 < k → k < w.char → (k : AlgebraicIntegers₃) ∉ w.ideal := fun k h1 h2 h3 =>
    Nat.not_dvd_of_pos_of_lt h1 h2 ((w.natCast_mem_iff k).1 h3)
  obtain ⟨Y, rfl⟩ : ∃ Y : AlgebraicIntegers₃, (Y : Qb) = y :=
    ⟨⟨y, IsIntegral.of_pow hp.out.pos (hy ▸ (v.char : AlgebraicIntegers₃).2)⟩, rfl⟩
  have hY : Y ^ p = v.char := NumberField.RingOfIntegers.ext hy
  have e3 : φ⁻¹ • Y = Y := by
    refine FrobeniusInertiaGalois₂.kummer_eq (hnot p hp.out.pos (by omega)) (fun h => hnot _ v.char_prime.pos (by omega)
      (hY ▸ w.ideal.pow_mem_of_mem h _ hp.out.pos)) ?_ ?_
    · rw [← smul_pow', hY]; exact map_natCast (MulSemiringAction.toRingHom GQ AlgebraicIntegers₃ φ⁻¹) _
    · have : CharP (AlgebraicIntegers₃ ⧸ w.ideal) w.char := ringChar.charP _
      have h' := congrArg (ZMod.castHom (dvd_refl w.char) (AlgebraicIntegers₃ ⧸ w.ideal)) h
      rw [map_pow, map_natCast, map_one] at h'
      rw [← Ideal.Quotient.eq, Ideal.Quotient.eq.2 (hφ Y),
        show Y ^ w.char = (Y ^ p) ^ (d * p ^ n) * Y by rw [hq]; ring, hY, map_mul, map_pow,
        map_natCast, h', one_mul]
  have e4 : τ Y = Y := φ⁻¹.injective (e2.trans (congrArg (fun x : AlgebraicIntegers₃ => (x : Qb)) e3).symm)
  refine (hτ.2 p (by simpa using coprime_char hv 1) _ hy).ne_one hp.out.one_lt ?_
  rw [e4, div_self (FrobeniusInertiaGalois₂.root_ne v.char_prime hp.out.pos hy)]

theorem exists_inert (v : QPlace) (n : ℕ) : ∃ U : Subgroup GQ, U.Normal ∧ IsOpen (U : Set GQ) ∧
    U.index ≤ p ^ (n + 1) ∧ (∀ g, g ^ p ^ (n + 1) ∈ U) ∧ (∃ q, ∀ w : QPlace, w.char ≠ q → w.I ≤ U) ∧
    v.I ≤ U ∧ (v.char ≠ p → ∀ φ, v.IsFrob φ → ∀ k : ℕ, φ ^ k ∈ U → p ^ (n + 1) ∣ k) := by
  by_cases hv : v.char = p
  · exact ⟨⊤, inferInstance, by simp [hv, Nat.one_le_pow _ _ hp.out.pos]⟩
  obtain ⟨q, d, hq, hlt, e, hne⟩ := exists_aux_prime hv n
  have := Fact.mk hq
  obtain ⟨χ, ho, H⟩ := exists_cyc q
  replace H := fun (w : QPlace) (h : w.char ≠ q) => H w ((Nat.coprime_primes hq w.char_prime).2 h.symm)
  have hle : χ.ker ≤ (χ ^ d).ker := fun g hg => by simp [MonoidHom.mem_ker.1 hg]
  have hpow : ∀ g, (χ ^ d) g ^ p ^ (n + 1) = 1 := fun g => by
    rw [MonoidHom.pow_apply, ← pow_mul, show d * p ^ (n + 1) = q - 1 by omega,
      ZMod.units_pow_card_sub_one_eq_one]
  refine ⟨(χ ^ d).ker, inferInstance, Subgroup.isOpen_mono hle ho, ?_,
    fun g => (map_pow _ _ _).trans (hpow g), ⟨q, fun w hw => (H w hw).1.trans hle⟩,
    (H v hlt.ne).1.trans hle, fun _ φ hφ k hk => ?_⟩
  · rw [Subgroup.index_ker]
    refine (Subgroup.card_le_of_le (K := rootsOfUnity (p ^ (n + 1)) (ZMod q)) ?_).trans
      (card_rootsOfUnity _ _)
    rintro _ ⟨g, rfl⟩; exact hpow g
  · rw [← orderOf_eq_prime_pow (fun h => hne ?_) (hpow φ⁻¹)]
    · exact orderOf_dvd_of_pow_eq_one (by rw [← map_pow, inv_pow]; exact inv_mem hk)
    · rw [← (H v hlt.ne).2 φ hφ, ← Units.val_pow_eq_pow_val, pow_mul]; exact congrArg Units.val h

end ArtinSoluble.Cheb
