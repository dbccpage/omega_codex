import Gln.Functoriality.SmallRank.ModuliSpaces.PELDatum.CentralElements
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.PELDatumLattice
open UnitaryShimuraModels.PELDatumExistence UnitaryShimuraModels UnitarySimilitudeShimura.AdelicSimilitudeGroup
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {φ₀ : Qb →+* ℂ} {D : Dat k}

theorem approx1 (x : Ad k) : ∃ a : k, ∃ z ∈ finiteIntegralAdeles k, x = algebraMap k _ a + z := by
  obtain ⟨c, hc⟩ := (AutomorphicRepresentationsGL.strongApproximation_finiteAdeles (K := k)).exists_mem_open
    (isOpen_finiteIntegralAdeles.preimage (continuous_sub_left x)) ⟨x, by simp⟩
  exact ⟨c, _, hc, by simp⟩

def IsProfiniteInteger (t : Ad k) : Prop := ∀ D : ℕ, 0 < D → ∃ m : ℤ, ∃ f ∈ finiteIntegralAdeles k, t = (m : Ad k) + D • f

theorem character_mul_eq_zero_of_isProfiniteInteger {χ : Ad k →+ RatModInt} (hint : ∀ z ∈ finiteIntegralAdeles k, χ z = 0) {t : Ad k} (ht : IsProfiniteInteger t) {x : Ad k}
    (hx : χ x = 0) : χ (t * x) = 0 := by
  obtain ⟨a, z, hz, rfl⟩ := approx1 x
  obtain ⟨D, hD, hi⟩ := den_E a
  obtain ⟨m, f, hf, e⟩ := ht D hD
  have h1 : algebraMap k (Ad k) (D • a) ∈ finiteIntegralAdeles k := (algebraMap_mem_finiteIntegralAdeles_iff _).2 hi
  have tf : t ∈ finiteIntegralAdeles k := e ▸ add_mem (intCast_mem _ m) (nsmul_mem hf D)
  have h2 : χ (algebraMap k (Ad k) a) = 0 := by
    rw [map_add, hint z hz, add_zero] at hx; exact hx
  have e2 : t * (algebraMap k (Ad k) a + z) = m • algebraMap k (Ad k) a + f * algebraMap k (Ad k) (D • a) + t * z := by
    rw [mul_add]
    congr 1
    conv_lhs => rw [e]
    rw [map_nsmul, zsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [e2, map_add, map_add, map_zsmul, h2, smul_zero, zero_add, hint _ (mul_mem hf h1), hint _ (mul_mem tf hz), add_zero]

theorem chi_act {χ : Ad k →+ RatModInt} (hint : ∀ z ∈ finiteIntegralAdeles k, χ z = 0) (hs : Function.Surjective χ) {t t' : Ad k}
    (ht : IsProfiniteInteger t) (ht' : IsProfiniteInteger t') (h1 : t * t' = 1) : ∃ u : RatModInt ≃+ RatModInt, ∀ x, χ (t * x) = u (χ x) := by
  choose g hg using hs
  have spec : ∀ t : Ad k, IsProfiniteInteger t → ∀ x, χ (t * g (χ x)) = χ (t * x) := fun t ht x => by
    rw [← sub_eq_zero, ← map_sub, ← mul_sub]
    exact character_mul_eq_zero_of_isProfiniteInteger hint ht (by rw [map_sub, hg, sub_self])
  let F : ∀ t : Ad k, IsProfiniteInteger t → RatModInt →+ RatModInt := fun t ht => AddMonoidHom.mk' (fun q => χ (t * g q)) fun q q' => by
    rw [← map_add, ← mul_add, ← sub_eq_zero, ← map_sub, ← mul_sub]
    exact character_mul_eq_zero_of_isProfiniteInteger hint ht (by rw [map_sub, map_add, hg, hg, hg, sub_self])
  have hF : ∀ t ht x, F t ht (χ x) = χ (t * x) := spec
  have inv : ∀ (a c : Ad k) (ha : IsProfiniteInteger a) (hc : IsProfiniteInteger c), a * c = 1 → ∀ q, F a ha (F c hc q) = q := fun a c ha hc e q => by
    obtain ⟨x, rfl⟩ : ∃ x, χ x = q := ⟨_, hg q⟩
    rw [hF c hc x, hF a ha (c * x), ← mul_assoc, e, one_mul]
  refine ⟨{ toFun := F t ht, invFun := F t' ht', left_inv := inv t' t ht' ht (by rw [mul_comm]; exact h1),
            right_inv := inv t t' ht ht' h1, map_add' := map_add _ }, fun x => (hF t ht x).symm⟩

theorem chi_surj {χ : Ad k →+ RatModInt} (hr : ∀ a : k, χ (algebraMap k (Ad k) a) = (Algebra.trace ℚ k a : ℚ)) :
    Function.Surjective χ := fun q => by
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective q
  refine ⟨algebraMap k _ (algebraMap ℚ k (q / Module.finrank ℚ k)), ?_⟩
  rw [hr, Algebra.trace_algebraMap, nsmul_eq_mul, mul_div_cancel₀]
  exact_mod_cast Module.finrank_pos.ne'

def primePowerRatioAdele (p i j : ℕ) : Ad k := eP p + (1 - eP p) * algebraMap k (Ad k) ((p : k) ^ i / (p : k) ^ j)

theorem eP_isIdempotent (p : ℕ) : eP (k := k) p * eP p = eP p :=
  FiniteAdeleRing.ext _ fun u => by
    rw [ad_mul, primeIdempotent_apply]
    split_ifs <;> simp

theorem primePowerRatioAdele_mul {p : ℕ} (hp : p ≠ 0) (i j : ℕ) : primePowerRatioAdele (k := k) p i j * primePowerRatioAdele p j i = 1 := by
  have hp' : (p : k) ≠ 0 := by exact_mod_cast hp
  have h1 : algebraMap k (Ad k) ((p : k) ^ i / (p : k) ^ j) * algebraMap k (Ad k) ((p : k) ^ j / (p : k) ^ i) = 1 := by
    rw [← map_mul, div_mul_div_comm, mul_comm, div_self (by positivity), map_one]
  simp only [primePowerRatioAdele]
  linear_combination ((1 - eP (k := k) p) ^ 2) * h1 +
    (2 - (algebraMap k (Ad k) ((p : k) ^ i / (p : k) ^ j) + algebraMap k (Ad k) ((p : k) ^ j / (p : k) ^ i))) * eP_isIdempotent (k := k) p

theorem primePowerRatioAdele_of_pow_div_pow_mul_eq_one {p : ℕ} (i j : ℕ) (a : k) (ha : (p : k) ^ i / (p : k) ^ j * a = 1) :
    primePowerRatioAdele (k := k) p i j * algebraMap k (Ad k) a = 1 + algebraMap k (Ad k) (a - 1) * eP p := by
  have h1 := congrArg (algebraMap k (Ad k)) ha
  rw [map_mul, map_one] at h1
  simp only [primePowerRatioAdele, map_sub, map_one]
  linear_combination (1 - eP (k := k) p) * h1

theorem apx_primePowerRatioAdele {p : ℕ} (hp : p.Prime) (i j : ℕ) : IsProfiniteInteger (primePowerRatioAdele (k := k) p i j) := by
  intro D hD
  obtain ⟨I, d, hd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hD.ne' p hp.ne_one
  have cop : IsCoprime ((p : ℤ) ^ (I + j)) (d : ℤ) := by
    apply IsCoprime.pow_left
    exact (Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.1 hp).irreducible).2 (by exact_mod_cast hd)
  obtain ⟨x, y, hxy⟩ := cop
  set n : ℤ := ((p : ℤ) ^ i - (p : ℤ) ^ j) * x with hn
  set m : ℤ := 1 + (p : ℤ) ^ I * n with hm
  set Z : ℤ := ((p : ℤ) ^ j - (p : ℤ) ^ i) * y with hZ
  have e0 : m * (p : ℤ) ^ j - (p : ℤ) ^ i = Z * d := by
    rw [hm, hn, hZ]
    linear_combination (-((p : ℤ) ^ j - (p : ℤ) ^ i)) * hxy
  have hDpos : 0 < p ^ I * d := hD
  have hinv := N_mul_inv (E := k) (A := Ad k) hDpos
  refine ⟨m, algebraMap k (Ad k) (((p ^ I * d : ℕ) : k))⁻¹ * (primePowerRatioAdele (k := k) p i j - (m : Ad k)), fun u => ?_, ?_⟩
  · rw [ad_mul]
    have hu : ((p ^ I * d : ℕ) : Ew k u) * (algebraMap k (Ad k) (((p ^ I * d : ℕ) : k))⁻¹) u = 1 := by
      have := congrArg (ev u) hinv
      rwa [map_mul, map_natCast, map_one, ev_apply] at this
    set q := (algebraMap k (Ad k) (((p ^ I * d : ℕ) : k))⁻¹) u
    suffices h : Valued.v ((primePowerRatioAdele (k := k) p i j - (m : Ad k)) u) ≤ Valued.v ((p ^ I * d : ℕ) : Ew k u) by
      have h2 := congrArg Valued.v hu
      rw [map_mul, map_one] at h2
      rw [map_mul, mul_comm]
      calc _ ≤ Valued.v ((p ^ I * d : ℕ) : Ew k u) * Valued.v q := mul_le_mul_left h _
        _ = 1 := h2
    have em : (m : Ad k) u = (m : Ew k u) := map_intCast (ev u) m
    rw [ad_sub, em]
    by_cases hpu : (p : 𝓞 k) ∈ u.asIdeal
    · have et : primePowerRatioAdele (k := k) p i j u = 1 := by
        have e1 : (1 : Ad k) u = 1 := rfl
        rw [primePowerRatioAdele, ad_add, ad_mul, ad_sub, primeIdempotent_apply, if_pos hpu, e1]; simp
      have hdu : (d : 𝓞 k) ∉ u.asIdeal := fun e => by
        have := (int_mem_iff hp hpu (d : ℤ)).1 (by exact_mod_cast e)
        exact hd (by exact_mod_cast this)
      have e2 : (1 : Ew k u) - (m : Ew k u) = (p : Ew k u) ^ I * ((-n : ℤ) : Ew k u) := by
        rw [hm]; push_cast; ring
      rw [et, e2, Nat.cast_mul, Nat.cast_pow, map_mul, map_mul, nat_ne hdu, mul_one, map_pow]
      exact mul_le_of_le_one_right' (valuation_intCast_le_one₂ u _)
    · have et : primePowerRatioAdele (k := k) p i j u = (p : Ew k u) ^ i / (p : Ew k u) ^ j := by
        have e1 : (1 : Ad k) u = 1 := rfl
        rw [primePowerRatioAdele, ad_add, ad_mul, ad_sub, primeIdempotent_apply, if_neg hpu, e1, alg_apply]; simp
      have hv := nat_ne hpu
      have hP : (p : Ew k u) ≠ 0 := fun e => by rw [e, map_zero] at hv; exact zero_ne_one hv
      have e0' : (m : Ew k u) * (p : Ew k u) ^ j - (p : Ew k u) ^ i = (Z : Ew k u) * (d : Ew k u) := by
        exact_mod_cast congrArg (Int.cast : ℤ → Ew k u) e0
      have e2 : (p : Ew k u) ^ i / (p : Ew k u) ^ j - (m : Ew k u) = -((Z : Ew k u) * (d : Ew k u)) / (p : Ew k u) ^ j := by
        rw [← e0']; field_simp; ring
      rw [et, e2, Nat.cast_mul, Nat.cast_pow, map_div₀, map_pow, hv, one_pow, div_one, Valuation.map_neg, map_mul, map_mul,
        map_pow, hv, one_pow, one_mul]
      exact mul_le_of_le_one_left' (valuation_intCast_le_one₂ u _)
  · rw [nsmul_eq_mul, ← mul_assoc, hinv, one_mul]; ring

theorem sim_u (b : Br (B := B) D C E₀ φ₀) {p : ℕ} (hp : p.Prime) (i j : ℕ) :
    ∃ u : RatModInt ≃+ RatModInt, ∀ x, b.χ (primePowerRatioAdele p i j * x) = u (b.χ x) :=
  chi_act (fun z hz => b.χ_int z hz) (chi_surj b.χ_rat) (apx_primePowerRatioAdele hp i j) (apx_primePowerRatioAdele hp j i) (primePowerRatioAdele_mul hp.ne_zero i j)
end UnitaryShimuraModels.PELDatumLattice
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.PELDatumLattice
open UnitaryShimuraModels.PELDatumExistence UnitaryShimuraModels UnitarySimilitudeShimura.AdelicSimilitudeGroup
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {φ₀ : Qb →+* ℂ} {D : Dat k}
variable (b : Br (B := B) D C E₀ φ₀)

theorem tors_T {p : ℕ} (hp : p.Prime) (hsp : ∀ u : Pl k, (p : 𝓞 k) ∈ u.asIdeal → PELDatumExistence.Stab b u)
    (T : Set (Pl k)) (hT : ∀ u ∈ T, (p : 𝓞 k) ∈ u.asIdeal) (V : Ad k ⊗[k] B) (hV : ∀ u, u ∉ T → pr B u V = 0)
    (E : 𝓞 k) (hE : ∀ u ∈ T, E ∈ u.asIdeal) :
    ∃ n : ℕ, p ^ n • V ∈ DatumAdelicLattice b ∧ algebraMap k (Ad k) ((E : k) ^ n) • V ∈ DatumAdelicLattice b := by
  have Tfin : T.Finite := (finite_over (k := k) p hp).subset hT
  let f : Ad k := mkAd (fun u => if u ∈ T then 1 else 0) (Set.finite_empty.subset fun u hu => hu (by split_ifs <;> simp))
  have hfa : ∀ u, f u = if u ∈ T then 1 else 0 := fun u => rfl
  have hfV : f • V = V := ext_localComponent₂ fun u => by
    rw [local_projection_smul, hfa]
    by_cases h : u ∈ T
    · rw [if_pos h, one_smul]
    · rw [if_neg h, zero_smul, hV u h]
  have hPf : eP (k := k) p * f = f := FiniteAdeleRing.ext _ fun u => by
    rw [ad_mul, hfa, primeIdempotent_apply]
    by_cases h : u ∈ T
    · rw [if_pos h, if_pos (hT u h)]; simp
    · rw [if_neg h, mul_zero]
  have hPV : eP (k := k) p • V = V := by
    conv_lhs => rw [← hfV]
    rw [smul_smul, hPf, hfV]
  obtain ⟨m, hm0, hmV⟩ := torsion_exists_nsmul_mem_datumAdelicLattice b V
  obtain ⟨a, m', hm', e⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0.ne' p hp.ne_one
  have hm'0 : 0 < m' := Nat.pos_of_ne_zero fun e' => hm' (by simp [e'])
  set q : Ad k := algebraMap k (Ad k) ((m' : k)⁻¹)
  have hq : (m' : Ad k) * q = 1 := N_mul_inv hm'0
  have hzq : eP (k := k) p * q ∈ finiteIntegralAdeles k := fun u => by
    rw [ad_mul, primeIdempotent_apply]
    by_cases hpu : (p : 𝓞 k) ∈ u.asIdeal
    · have hdu : (m' : 𝓞 k) ∉ u.asIdeal := fun e => by
        have := (int_mem_iff hp hpu (m' : ℤ)).1 (by exact_mod_cast e)
        exact hm' (by exact_mod_cast this)
      have h1 : (m' : Ew k u) * q u = 1 := by
        have := congrArg (ev u) hq
        rwa [map_mul, map_natCast, map_one, ev_apply] at this
      have h2 := congrArg Valued.v h1
      rw [map_mul, nat_ne hdu, one_mul, map_one] at h2
      rw [if_pos hpu, one_mul, h2]
    · rw [if_neg hpu]; simp
  have s1 : p ^ a • V ∈ DatumAdelicLattice b := by
    have h1 := datumMap_of_mem_integralAdeles b hp hsp hzq _ hmV
    have e1 : (eP (k := k) p * (eP (k := k) p * q)) • (m • V) = p ^ a • V := by
      rw [← Nat.cast_smul_eq_nsmul (Ad k) m V, smul_smul, e, ← mul_assoc, eP_isIdempotent]
      have : eP (k := k) p * q * ((p ^ a * m' : ℕ) : Ad k) = ((p ^ a : ℕ) : Ad k) * eP (k := k) p := by
        push_cast
        linear_combination ((p : Ad k) ^ a * eP (k := k) p) * hq
      rw [this, mul_smul, hPV, Nat.cast_smul_eq_nsmul]
    rwa [e1] at h1
  have hev : ∀ᶠ n : ℕ in atTop, ∀ u ∈ T, Valued.v (algebraMap k (Ew k u) (E : k)) ^ n ≤ Valued.v (p : Ew k u) ^ a := by
    refine (Filter.eventually_all_finite Tfin).2 fun u hu => ?_
    have hp0 : Valued.v (p : Ew k u) ^ a ≠ 0 := by
      have : (p : Ew k u) ≠ 0 := by exact_mod_cast hp.ne_zero
      exact pow_ne_zero _ ((Valuation.ne_zero_iff _).2 this)
    refine (eventually_ge_atTop (-WithZero.log (Valued.v (p : Ew k u) ^ a)).toNat).mono fun n hn => ?_
    have h1 : Valued.v (algebraMap k (Ew k u) (E : k)) ≤ WithZero.exp (-1 : ℤ) := by
      have := v_pow (u := u) (n := 1) (x := E) (by simpa using hE u hu)
      simpa using this
    calc _ ≤ (WithZero.exp (-1 : ℤ)) ^ n := pow_le_pow_left' h1 n
      _ = WithZero.exp (-(n : ℤ)) := exp_pow n
      _ ≤ WithZero.exp (WithZero.log (Valued.v (p : Ew k u) ^ a)) := WithZero.exp_le_exp.2 (by omega)
      _ = _ := WithZero.exp_log hp0
  obtain ⟨n, hn, hna⟩ := (hev.and (eventually_ge_atTop a)).exists
  refine ⟨n, ?_, ?_⟩
  · have : p ^ n • V = p ^ (n - a) • p ^ a • V := by
      rw [smul_smul, ← pow_add, Nat.sub_add_cancel hna]
    rw [this]
    exact nsmul_mem s1 _
  · have hpa : 0 < p ^ a := pow_pos hp.pos a
    set qa : Ad k := algebraMap k (Ad k) ((p ^ a : ℕ) : k)⁻¹
    have hqa : ((p ^ a : ℕ) : Ad k) * qa = 1 := N_mul_inv hpa
    set z₃ : Ad k := algebraMap k (Ad k) ((E : k) ^ n) * f * qa
    have hz₃ : z₃ ∈ finiteIntegralAdeles k := fun u => by
      rw [ad_mul, ad_mul, hfa]
      by_cases h : u ∈ T
      · have h1 : ((p ^ a : ℕ) : Ew k u) * qa u = 1 := by
          have := congrArg (ev u) hqa
          rwa [map_mul, map_natCast, map_one, ev_apply] at this
        have h2 := congrArg Valued.v h1
        rw [map_mul, map_one, Nat.cast_pow, map_pow] at h2
        rw [if_pos h, mul_one, map_mul, alg_apply, map_pow, map_pow]
        calc _ ≤ Valued.v (p : Ew k u) ^ a * Valued.v (qa u) := mul_le_mul_left (hn u h) _
          _ = 1 := h2
      · rw [if_neg h]; simp
    have h1 := datumMap_of_mem_integralAdeles b hp hsp hz₃ _ s1
    have e1 : (eP (k := k) p * z₃) • (p ^ a • V) = algebraMap k (Ad k) ((E : k) ^ n) • V := by
      rw [← Nat.cast_smul_eq_nsmul (Ad k) (p ^ a) V, smul_smul]
      have : eP (k := k) p * z₃ * ((p ^ a : ℕ) : Ad k) = algebraMap k (Ad k) ((E : k) ^ n) * f := by
        simp only [z₃]
        linear_combination (eP (k := k) p * algebraMap k (Ad k) ((E : k) ^ n) * f) * hqa + algebraMap k (Ad k) ((E : k) ^ n) * hPf
      rw [this, mul_smul, hfV]
    rwa [e1] at h1

theorem eV_rat (c : ℚ) (y : D.V) : b.eV (c • y) = algebraMap k (Ad k) (c : k) • b.eV y := by
  have hd : 0 < c.den := c.den_pos
  have e1 : c.den • b.eV (c • y) = c.num • b.eV y := by
    rw [← map_nsmul, ← map_zsmul]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, mul_comm, Rat.mul_den_eq_num]
  have hinv := N_mul_inv (E := k) (A := Ad k) hd
  calc b.eV (c • y) = (algebraMap k (Ad k) ((c.den : k))⁻¹ * (c.den : Ad k)) • b.eV (c • y) := by
        rw [mul_comm, hinv, one_smul]
    _ = algebraMap k (Ad k) ((c.den : k))⁻¹ • (c.den • b.eV (c • y)) := by
        rw [mul_smul, Nat.cast_smul_eq_nsmul]
    _ = _ := by
        rw [e1, ← Int.cast_smul_eq_zsmul (Ad k), smul_smul]
        congr 1
        rw [← map_intCast (algebraMap k (Ad k)), ← map_mul]
        congr 1
        rw [Rat.cast_def]; field_simp

theorem trA_smul (a : Ad k) (W : Ad k ⊗[k] B) : trA (a • W) = a * trA W := by
  have : LinearMap.mulLeft (Ad k) (a • W) = a • LinearMap.mulLeft (Ad k) W := by
    ext x; simp
  rw [trA, this, map_smul, smul_eq_mul]; rfl

theorem adelic_involution_smul (a : Ad k) (W : Ad k ⊗[k] B) : dag B (adc C) (a • W) = C.c a • dag B (adc C) W := by
  induction W using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | tmul a' c =>
    rw [TensorProduct.smul_tmul', smul_eq_mul, dagger_tmul₂, dagger_tmul₂, TensorProduct.smul_tmul', smul_eq_mul]
    congr 1
    exact map_mul C.c a a'
end UnitaryShimuraModels.PELDatumLattice
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.PELDatumLattice
open UnitaryShimuraModels.PELDatumExistence UnitaryShimuraModels UnitarySimilitudeShimura.AdelicSimilitudeGroup
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {φ₀ : Qb →+* ℂ} {D : Dat k}
variable (b : Br (B := B) D C E₀ φ₀)

def toUnitarySimilitude (g : FiniteAdelicUnitaryGroup₄ B C) : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C := ⟨g.1, 1, by
  rw [UnitarySimilitudeShimura.Sim, ← Algebra.TensorProduct.one_def, mul_one]
  exact g.2.trans (by simp [Algebra.TensorProduct.one_def])⟩

theorem sim_of {p : ℕ} (hp : p.Prime) (e : ℤ) (δ : D.G) (z : Ad k)
    (hν : dag B (adc C) ((b.eG δ).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val * ((b.eG δ).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = z ⊗ₜ[k] (1 : B))
    (hz : z = 1 + algebraMap k (Ad k) ((((p : ℚ) ^ e - 1 : ℚ)) : k) * eP p) : D.Sim δ ((p : ℚ) ^ e) := by
  have hp' : (p : k) ≠ 0 := by exact_mod_cast hp.ne_zero
  set a : ℚ := (p : ℚ) ^ e with ha
  set i := (-e).toNat
  set j := e.toNat
  have hak : (p : k) ^ i / (p : k) ^ j * (a : k) = 1 := by
    have h1 : ((a : ℚ) : k) = (p : k) ^ e := by rw [ha]; push_cast; rfl
    have h2 : e = (j : ℤ) - (i : ℤ) := by simp only [i, j]; omega
    rw [h1, h2, zpow_sub₀ hp', zpow_natCast, zpow_natCast]
    field_simp
  have ht := primePowerRatioAdele_of_pow_div_pow_mul_eq_one (k := k) (p := p) i j (a : k) hak
  obtain ⟨u, hu⟩ := sim_u b hp i j
  refine ⟨u, fun y y' => ?_⟩
  have hz' : z = primePowerRatioAdele p i j * algebraMap k (Ad k) (a : k) := by
    rw [ht, hz]; push_cast; rfl
  rw [b.ψ_eq, b.ψ_eq, b.groupEquiv_smul, b.groupEquiv_smul, eV_rat, adelic_involution_smul, adjointInvolution_mul, smul_mul_assoc, trA_smul]
  have e1 : dag B (adc C) (b.eV y) * dag B (adc C) ((b.eG δ).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val *
      (((b.eG δ).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val * b.eV y') = z • (dag B (adc C) (b.eV y) * b.eV y') := by
    rw [mul_assoc, ← mul_assoc (dag B (adc C) ((b.eG δ).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val), hν, ← mul_assoc,
      ← UnitarySimilitudeShimura.cen, mul_assoc, Algebra.smul_def]
    rfl
  have hs : (IsCMField.complexConj k) (a : k) = (a : k) := map_ratCast _ a
  have e2 : C.c (algebraMap k (Ad k) (a : k)) = algebraMap k (Ad k) (a : k) := by rw [C.ext, hs]
  rw [e1, trA_smul, e2, ← hu, hz']
  congr 1
  ring

theorem sec_ex (h : UnitarySimilitudeShimura.Base k E₀) {w : Pl k} (hs : UnitarySimilitudeShimura.SplitE E₀ w) {p : ℕ} (hp : p.Prime)
    (hpw : (p : 𝓞 k) ∈ w.asIdeal) (hsp : ∀ u : Pl k, (p : 𝓞 k) ∈ u.asIdeal → PELDatumExistence.Stab b u)
    (ψ : Spl B D.N w) {b₀ π : D.Z} (hb : D.τ b₀ ∈ w.asIdeal) (hπ : ∀ u : Pl k, UnitarySimilitudeShimura.Opp E₀ w u → D.τ π ∈ u.asIdeal)
    (Y : GL (Fin D.N) (Kw w)) (e : ℤ) :
    ∃ δ : D.G, localMatrixHom b ψ δ = Y.val ∧ D.Sim δ ((p : ℚ) ^ e) ∧ ∀ y : D.V, ∃ n : ℕ,
      ((b₀ * π : D.Z) : D.O) ^ n • (δ • y - y) ∈ D.Λ ∧ p ^ n • (δ • y - y) ∈ D.Λ := by
  have hw : conjPlace k w ≠ w := split_ne hs
  let x : (LocalAlgebraAt B w)ˣ := Units.map (ψ.symm : Matrix (Fin D.N) (Fin D.N) (Ew k w) →* LocalAlgebraAt B w) Y
  have hx : (x : LocalAlgebraAt B w) = ψ.symm Y.val := rfl
  obtain ⟨g, hg⟩ := exists_unitary_eq_splitPlaceAdelicElement (B := B) C hw x
  have ha : ((p : ℚ) ^ e) ≠ 0 := zpow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  obtain ⟨-, cz, ⟨z, hzv, hzu⟩, -, -⟩ := existsUnique_isOppositeCentral (B := B) (C := C) h w ((p : ℚ) ^ e) hs ha
  have hzz : z = zO E₀ w hp hpw ((p : ℚ) ^ e) := FiniteAdeleRing.ext _ fun u => by rw [hzu, zO_apply_eq_ite]
  set Δ : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C := toUnitarySimilitude g * cz with hΔ
  have hΔv : (Δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = g.1.1 * z ⊗ₜ[k] (1 : B) := by
    rw [← hzv]; rfl
  refine ⟨b.eG.symm Δ, ?_, ?_, fun y => ?_⟩
  · have e1 : ¬ UnitarySimilitudeShimura.Opp E₀ w w := fun ⟨_, x, hxw, _, hxu⟩ => hxu hxw
    have e2 : pr B w (z ⊗ₜ[k] (1 : B)) = 1 := by
      rw [localComponent_tmul, hzu, if_neg e1]; rfl
    rw [localMatrixHom_apply, MulEquiv.apply_symm_apply, hΔv, map_mul, e2, mul_one, hg, localComponent_splitPlaceAdelicElement_self C hw, hx, AlgEquiv.apply_symm_apply]
  · refine sim_of b hp e _ (C.c z * z) ?_ ?_
    · rw [MulEquiv.apply_symm_apply, hΔv, adjointInvolution_mul, mul_assoc, ← mul_assoc (dag B (adc C) g.1.1), g.2]
      rw [dagger_tmul₂, one_mul, Algebra.TensorProduct.tmul_mul_tmul]
      simp
      rfl
    · rw [hzz]; exact nu_eq h hs hp hpw _
  · set δ := b.eG.symm Δ
    have hGv : ((b.eG δ).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = g.1.1 * z ⊗ₜ[k] (1 : B) := by
      rw [MulEquiv.apply_symm_apply]; exact hΔv
    set V := b.eV (δ • y - y) with hVd
    have hVe : V = (g.1.1 * z ⊗ₜ[k] (1 : B) - 1) * b.eV y := by
      rw [hVd, map_sub, b.groupEquiv_smul, hGv, sub_mul, one_mul]
    let T : Set (Pl k) := {u | u = w ∨ UnitarySimilitudeShimura.Opp E₀ w u}
    have hcw : UnitarySimilitudeShimura.Opp E₀ w (conjPlace k w) := by
      obtain ⟨x', hxw, hxE, hxc⟩ := hs
      exact ⟨⟨p, hp, hpw, mem_cPl.2 (by rw [cc_nat]; exact hpw)⟩, x', hxw, hxE, hxc⟩
    have hT : ∀ u ∈ T, (p : 𝓞 k) ∈ u.asIdeal := by
      rintro u (rfl | hu)
      · exact hpw
      · by_contra hc
        exact (opp_not (E₀ := E₀) hp hpw hc).1 hu
    have hV : ∀ u, u ∉ T → pr B u V = 0 := fun u hu => by
      have h1 : u ≠ w := fun e => hu (Or.inl e)
      have h2 : ¬ UnitarySimilitudeShimura.Opp E₀ w u := fun e => hu (Or.inr e)
      have h3 : u ≠ conjPlace k w := fun e => h2 (e ▸ hcw)
      have h4 : pr B u (z ⊗ₜ[k] (1 : B)) = 1 := by
        rw [localComponent_tmul, hzu, if_neg h2]; rfl
      rw [hVe, map_mul, map_sub, map_mul, hg, localComponent_splitPlaceAdelicElement_of_ne C h1 h3, h4, map_one, mul_one, sub_self, zero_mul]
    have hE : ∀ u ∈ T, D.τ (b₀ * π) ∈ u.asIdeal := by
      rintro u (rfl | hu)
      · rw [map_mul]; exact Ideal.mul_mem_right _ _ hb
      · rw [map_mul]; exact Ideal.mul_mem_left _ _ (hπ u hu)
    obtain ⟨n, h1, h2⟩ := tors_T b hp hsp T hT V hV _ hE
    refine ⟨n, ?_, ?_⟩
    · have c1 : ((b₀ * π : D.Z) : D.O) ^ n = (((b₀ * π) ^ n : D.Z) : D.O) := by simp
      rw [c1, ← eV_mem b, eV_cen]
      have e9 : ((D.τ ((b₀ * π) ^ n) : 𝓞 k) : k) = ((D.τ (b₀ * π) : 𝓞 k) : k) ^ n := by rw [map_pow]; simp
      rwa [e9]
    · rw [← eV_mem b, map_nsmul]; exact h1
end UnitaryShimuraModels.PELDatumLattice
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.PELDatumLattice
open UnitaryShimuraModels.PELDatumExistence UnitaryShimuraModels UnitarySimilitudeShimura.AdelicSimilitudeGroup
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {φ₀ : Qb →+* ℂ} {D : Dat k}
variable (b : Br (B := B) D C E₀ φ₀)

include b in
theorem tau_star : D.τ D.a' = cc (D.τ D.a) := by
  apply RingOfIntegers.ext
  have h1 : ((D.a' : D.Z) : D.O) = star (D.a : D.O) := by
    have := D.a_tr
    have e : ((D.a' : D.Z) : D.O) = (D.t₀ : D.O) - D.a := by simp [Dat.a']
    rw [e, ← this]; abel
  have h2 := b.orderEmbedding_center D.a'
  rw [h1, b.orderEquiv_star, b.orderEmbedding_center, ← algebraMap_star_comm] at h2
  exact ((algebraMap k B).injective h2).symm.trans (by
    rw [IsCMField.coe_ringOfIntegersComplexConj]; rfl)

theorem loc_ex {w : Pl k} (ψ : Spl B D.N w) {c : Ew k w} (hB : UnitarySimilitudeShimura.Base k E₀) (hS : Sat b)
    (hst : ∀ u, UnitarySimilitudeShimura.SplitE E₀ u → PELDatumExistence.Stab b u) (hs : UnitarySimilitudeShimura.SplitE E₀ w) (hc : c ≠ 0)
    (hl : ∀ y : LocalAlgebraAt B w, b.eV.symm (singleAdelicAlgebra w y) ∈ D.Λ ↔ IsIntegralMatrix₅ (c • ψ y)) : ∃ l : Loc D w, b.IsLoc l ψ := by
  obtain ⟨p, hp, hpw⟩ := ex_prime w
  have hsp : ∀ u : Pl k, (p : 𝓞 k) ∈ u.asIdeal → PELDatumExistence.Stab b u := fun u hu => hst u (split_of hB hs hp hpw hu)
  obtain ⟨M, hM0, hpM, hM⟩ := R_coprime b hp hsp
  have hMw : (M : 𝓞 k) ∉ w.asIdeal := fun e => by
    have := (int_mem_iff hp hpw (M : ℤ)).1 (by exact_mod_cast e)
    exact hpM (by exact_mod_cast this)
  obtain ⟨b₁, ⟨t, ht⟩, hv, H⟩ := arith w hpw hp.ne_zero hM0.ne' hMw
  obtain ⟨zt, hzt⟩ := exists_tau_eq_mul b hM hS t
  set b₀ : D.Z := 1 + zt with hb₀
  have hτ : D.τ b₀ = b₁ := by rw [hb₀, map_add, map_one, hzt, ht]
  have H' : ∀ n : ℕ, ∃ (h y : 𝓞 k) (x : k), h + p ^ n * y = 1 ∧ ((D.τ b₀ : 𝓞 k) : k) ^ n * x = h ∧
      ∀ f ∈ w.asIdeal ^ n, ∃ g : 𝓞 k, (f : k) * x = g := by rw [hτ]; exact H
  have hbv : Valued.v (integersToCompletion w (D.τ b₀)) = WithZero.exp (-1 : ℤ) := by
    rw [hτ]; exact (v_int w b₁).trans hv
  have hbw : D.τ b₀ ∈ w.asIdeal := by
    rw [hτ, ← HeightOneSpectrum.intValuation_lt_one_iff_mem, hv, ← WithZero.exp_zero]
    exact WithZero.exp_lt_exp.2 (by norm_num)
  obtain ⟨r, hr1, hr2⟩ := exists_r hB hs hp hpw (D.τ D.a) b.a_mem
  have hπ : ∀ u : Pl k, UnitarySimilitudeShimura.Opp E₀ w u → D.τ (D.a' - (r : D.Z)) ∈ u.asIdeal := fun u hu => by
    rw [map_sub, map_intCast, tau_star b]; exact hr2 u hu
  have hstw := hst w hs
  let l : Loc D w :=
    { p := p
      prime := hp
      p_mem := hpw
      r := r
      r_mem := hr1
      dis_notMem := b.disNotMemOfSplit w hs
      b₀ := b₀
      τ_pow := tau_pow b hM hS hp hpM hpw hbw H'
      τ_surj := tau_surj b hM hS hp hpM hpw
      b₀_val := hbv
      ρ := rho b ψ
      ρ_int := rho_int b hc hl
      ρ_cen := rho_cen b
      ρ_surj := rho_surj b hS hstw hl
      ρ_ker := rho_ker b hS hstw hc hl hM hp hpM hpw hbv hbw H'
      ι := iota b ψ c
      ι_lin := fun o Y => iota_lin b ψ c Y o
      ι_mem := iota_mem b ψ hc hl
      ι_range := iota_range b ψ hc hS hstw hM hp hpM H'
      cw := localMatrixHom b ψ
      smul_embedding_eq_localMatrix_mul := smul_embedding_eq_localMatrix_mul b ψ c hc
      sec := fun Y e => sec_ex b hB hs hp hpw hsp ψ hbw hπ Y e }
  refine ⟨l, fun δ => rfl, ⟨c⁻¹ • 1, c • 1, ?_, ?_⟩, fun Y => ⟨?_, fun u hu => ?_⟩⟩
  · simp [smul_smul, mul_inv_cancel₀ hc]
  · simp [smul_smul, inv_mul_cancel₀ hc]
  · change ψ (pr B w (b.eV (iota b ψ c Y))) = Y * (c⁻¹ • 1)
    rw [eV_iota, pr_singleAdelicAlgebra, AlgEquiv.apply_symm_apply]
    simp
  · change pr B u (b.eV (iota b ψ c Y)) = 0
    rw [eV_iota, pr_singleAdelicAlgebra_ne hu]
end UnitaryShimuraModels.PELDatumLattice
namespace UnitaryShimuraModels.PELDatumExistence
theorem localDatumProperty_holds : LocalDatumProperty := by
  intro k E₀ _ _ B _ _ _ _ _ C φ₀ D b w ψ c hB hS hst hs hc hl
  exact UnitaryShimuraModels.PELDatumLattice.loc_ex b ψ hB hS hst hs hc hl
end UnitaryShimuraModels.PELDatumExistence
end
end
