import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSeries.ThetaPairingDefs
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.SmallAlgebraicIntegers.FiniteFamilies
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionRepresentations.Restriction

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}


variable {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K] {H ε : ℝ} {x : ℂ}
theorem eq_zero_of_small_over (h : IsSmallAlgebraicInteger H x) (hH : 1 ≤ H) (k : ∀ γ : ℂ ≃ₐ[K] ℂ, ‖γ x‖ ≤ ε)
    (hε : ε * H ^ Module.finrank ℚ K < 1) : x = 0 := by
  by_contra hx0
  obtain ⟨hxK, h1⟩ := one_le_norm_minpoly_coeff_zero_mul_pow (K := K) h hH hx0
  obtain ⟨hc, hr, -, hyR⟩ := minpoly_roots_coeff_zero_eq_prod hxK
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (k 1)
  have he : 0 < (minpoly K x).natDegree := minpoly.natDegree_pos hxK
  have hy : ‖algebraMap K ℂ ((minpoly K x).coeff 0)‖ ≤ ε ^ (minpoly K x).natDegree := by
    rw [hyR, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, ← hc]
    have := norm_multiset_map_prod_le_pow_card hε0 (fun r => r)
      (R := ((minpoly K x).map (algebraMap K ℂ)).roots) (fun r hr' => by
        obtain ⟨γ, rfl⟩ := hr r hr'
        exact k γ)
    simpa using this
  have hHe : 0 ≤ (H ^ (minpoly K x).natDegree) ^ (Module.finrank ℚ K - 1) := by
    have : 0 ≤ H := by linarith
    positivity
  have h2 := h1.trans (mul_le_mul_of_nonneg_right hy hHe)
  have h3 : ε ^ (minpoly K x).natDegree * (H ^ (minpoly K x).natDegree) ^ (Module.finrank ℚ K - 1)
      = (ε * H ^ (Module.finrank ℚ K - 1)) ^ (minpoly K x).natDegree := by
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]
  have h4 : ε * H ^ (Module.finrank ℚ K - 1) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH (Nat.sub_le _ 1)) hε0) hε
  have h5 : (ε * H ^ (Module.finrank ℚ K - 1)) ^ (minpoly K x).natDegree < 1 :=
    pow_lt_one₀ (by positivity) h4 he.ne'
  linarith
theorem eq_zero_of_orbit (h : IsSmallAlgebraicInteger H x) (hH : 1 ≤ H) (S : Finset ℂ) (k : ∀ γ : ℂ ≃ₐ[K] ℂ, γ x ∈ S)
    (hε : ‖x‖ * H ^ (Module.finrank ℚ K * S.card) < 1) : x = 0 := by
  by_contra hx0
  have := countable_of_finiteDimensional_rat K
  obtain ⟨hxK, h1⟩ := one_le_norm_minpoly_coeff_zero_mul_pow (K := K) h hH hx0
  obtain ⟨hc, hr, hxR, hyR⟩ := minpoly_roots_coeff_zero_eq_prod hxK
  have hS := (orbit_deg (F := K) S k).2
  have he : 0 < (minpoly K x).natDegree := minpoly.natDegree_pos hxK
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hH0 : 0 ≤ H := by linarith
  have hy : ‖algebraMap K ℂ ((minpoly K x).coeff 0)‖ ≤
      ‖x‖ * H ^ ((minpoly K x).natDegree - 1) := by
    rw [hyR, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, ← Multiset.cons_erase hxR,
      Multiset.prod_cons, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have := norm_multiset_map_prod_le_pow_card hH0 (fun r => r)
      (R := (((minpoly K x).map (algebraMap K ℂ)).roots.erase x)) (fun r hr' => by
        obtain ⟨γ, rfl⟩ := hr r (Multiset.mem_of_mem_erase hr')
        exact h.2 γ.toRingEquiv)
    rw [Multiset.card_erase_of_mem hxR, hc] at this
    simpa using this
  have hexp : (minpoly K x).natDegree - 1 + (minpoly K x).natDegree * (Module.finrank ℚ K - 1)
      ≤ Module.finrank ℚ K * S.card := by
    have e1 : (minpoly K x).natDegree * (Module.finrank ℚ K - 1) + (minpoly K x).natDegree =
        (minpoly K x).natDegree * Module.finrank ℚ K := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hd]
    calc (minpoly K x).natDegree - 1 + (minpoly K x).natDegree * (Module.finrank ℚ K - 1)
        ≤ (minpoly K x).natDegree + (minpoly K x).natDegree * (Module.finrank ℚ K - 1) :=
          Nat.add_le_add_right (Nat.sub_le _ 1) _
      _ = (minpoly K x).natDegree * Module.finrank ℚ K := by rw [Nat.add_comm, e1]
      _ ≤ S.card * Module.finrank ℚ K := Nat.mul_le_mul_right _ hS
      _ = Module.finrank ℚ K * S.card := Nat.mul_comm _ _
  have h2 := h1.trans (mul_le_mul_of_nonneg_right hy (by positivity))
  rw [mul_assoc, ← pow_mul, ← pow_add] at h2
  have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH hexp) (norm_nonneg x)
  linarith
theorem sm_ee (t : ℚ) : IsSmallAlgebraicInteger 1 (ee t) := by
  have h1 : ((t : ℝ) : ℂ) * (t.den : ℂ) = (t.num : ℂ) := by
    have h' : ((t * t.den : ℚ) : ℂ) = ((t.num : ℚ) : ℂ) := by rw [Rat.mul_den_eq_num]
    push_cast at h'
    simpa using h'
  have hq : (ee t) ^ t.den = 1 := by
    rw [ee, ← Complex.exp_nat_mul,
      show (t.den : ℂ) * (2 * (Real.pi : ℂ) * I * ((t : ℝ) : ℂ)) = t.num * (2 * Real.pi * I) by
        rw [← h1]; ring]
    exact Complex.exp_int_mul_two_pi_mul_I _
  refine ⟨IsIntegral.of_pow t.pos (by rw [hq]; exact isIntegral_one), fun σ => ?_⟩
  have : (σ (ee t)) ^ t.den = 1 := by rw [← map_pow, hq, map_one]
  exact (norm_eq_one_of_pow_eq_one this t.den_nz).le
variable {σ : ℂ ≃+* ℂ} {N M : ℕ} {F F' : (Fin (g + g) → ℝ) → ℂ} {U : Mat ℤ (g + g)} {χ : ℤ}
theorem Conj.of_dvd (h : Conj σ N F F' U χ) (hN : N ≠ 0) (hM : M ∣ N) : Conj σ M F F' U χ := by
  obtain ⟨k, rfl⟩ := hM
  have hM0 : (M : ℝ) ≠ 0 := by
    rintro h0
    exact hN (by rw [Nat.cast_eq_zero.1 h0, zero_mul])
  have hk0 : (k : ℝ) ≠ 0 := by
    rintro h0
    exact hN (by rw [Nat.cast_eq_zero.1 h0, mul_zero])
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun m => ?_, ?_, fun i j => ?_⟩
  · have e1 : rr M m = rr (M * k) ((k : ℤ) • m) := by
      ext i
      simp only [rr, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
      field_simp
    have e2 : rr M (U *ᵥ m) = rr (M * k) (U *ᵥ ((k : ℤ) • m)) := by
      rw [Matrix.mulVec_smul]
      ext i
      simp only [rr, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
      field_simp
    rw [e1, e2]
    exact h1 _
  · have e1 : (1 : ℝ) / (2 * (M : ℝ) ^ 2) = ((k ^ 2 : ℕ) : ℝ) * (1 / (2 * ((M * k : ℕ) : ℝ) ^ 2)) := by
      push_cast
      field_simp
    have e2 : (χ : ℝ) / (2 * (M : ℝ) ^ 2) =
        ((k ^ 2 : ℕ) : ℝ) * (χ / (2 * ((M * k : ℕ) : ℝ) ^ 2)) := by
      push_cast
      field_simp
    rw [e1, e2, expTwoPiI_nat_mul, expTwoPiI_nat_mul, map_pow, h2]
  · exact dvd_trans (Dvd.intro ((k : ℤ) ^ 2) (by push_cast; ring)) (h3 i j)
theorem Conj.coprime (h : Conj σ N F F' U χ) (hN : N ≠ 0) :
    IsCoprime χ (2 * N) ∧ IsCoprime U.det (2 * N) := by
  obtain ⟨-, h2, h3⟩ := h
  have hm0 : (2 * N ^ 2 : ℕ) ≠ 0 := by positivity
  have : NeZero (2 * N ^ 2) := ⟨hm0⟩
  have hζ : IsPrimitiveRoot (ee (1 / (2 * (N : ℝ) ^ 2))) (2 * N ^ 2) := by
    convert Complex.isPrimitiveRoot_exp (2 * N ^ 2) hm0 using 1
    rw [ee]
    congr 1
    push_cast
    ring
  have hζχ : σ (ee (1 / (2 * (N : ℝ) ^ 2))) = ee (1 / (2 * (N : ℝ) ^ 2)) ^ χ := by
    rw [h2, ← expTwoPiI_int_mul]
    congr 1
    ring
  have hp : IsPrimitiveRoot (ee (1 / (2 * (N : ℝ) ^ 2)) ^ χ) (2 * N ^ 2) := by
    rw [← hζχ]
    exact hζ.map_of_injective σ.injective
  obtain ⟨i, -, hi⟩ := hp.eq_pow_of_pow_eq_one hζ.pow_eq_one
  have hz : ee (1 / (2 * (N : ℝ) ^ 2)) ≠ 0 := hζ.ne_zero hm0
  have hcop : IsCoprime χ ((2 * N ^ 2 : ℕ) : ℤ) := by
    rw [← zpow_natCast, ← _root_.zpow_mul] at hi
    have h1 : ee (1 / (2 * (N : ℝ) ^ 2)) ^ (χ * i - 1) = 1 := by
      rw [zpow_sub₀ hz, hi, zpow_one, div_self hz]
    obtain ⟨t, ht⟩ := (hζ.zpow_eq_one_iff_dvd _).1 h1
    exact ⟨(i : ℤ), -t, by linarith⟩
  have hdvd : (2 * (N : ℤ)) ∣ ((2 * N ^ 2 : ℕ) : ℤ) := Dvd.intro (N : ℤ) (by push_cast; ring)
  refine ⟨hcop.of_isCoprime_of_dvd_right hdvd, ?_⟩
  have h3' : ∀ i j, ((2 * N ^ 2 : ℕ) : ℤ) ∣ (Uᵀ * StandardAlternatingMatrix₂ ℤ g * U - χ • StandardAlternatingMatrix₂ ℤ g) i j := fun i j => by
    push_cast
    exact h3 i j
  exact (isCoprime_det_of_similitude_congr h3' hcop).of_isCoprime_of_dvd_right hdvd
theorem Conj.tr (h : Conj σ N F F' U χ) (hN : N ≠ 0) (b : Fin (g + g) → ℤ) :
    Conj σ N (tr (rr N b) F) (tr (rr N (U *ᵥ b)) F') U χ := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun m => ?_, h2, h3⟩
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have ha : ∀ v w : Fin (g + g) → ℤ, rr N v + rr N w = rr N (v + w) := by
    intro v w
    ext i
    simp only [rr, Pi.add_apply, Int.cast_add]
    ring
  simp only [MumfordTateTateForms.tr]
  rw [ha, ha, ← Matrix.mulVec_add, map_mul, h1]
  congr 1
  rw [symplecticPairing_torsion_of_ne_zero N hN (U *ᵥ b) (U *ᵥ m), symplecticPairing_torsion_of_ne_zero N hN b m]
  obtain ⟨s, hs⟩ := exists_symplecticPairing_mulVec_eq_add h3 b m
  have e1 : (((b ⬝ᵥ StandardAlternatingMatrix₂ ℤ g *ᵥ m : ℤ) : ℝ) / (N : ℝ) ^ 2) / 2 =
      ((b ⬝ᵥ StandardAlternatingMatrix₂ ℤ g *ᵥ m : ℤ) : ℝ) * (1 / (2 * (N : ℝ) ^ 2)) := by
    field_simp
  have e2 : (((U *ᵥ b) ⬝ᵥ StandardAlternatingMatrix₂ ℤ g *ᵥ (U *ᵥ m) : ℤ) : ℝ) / (N : ℝ) ^ 2 / 2 =
      ((b ⬝ᵥ StandardAlternatingMatrix₂ ℤ g *ᵥ m : ℤ) : ℝ) * ((χ : ℝ) / (2 * (N : ℝ) ^ 2)) + (s : ℝ) := by
    rw [hs]
    push_cast
    field_simp
  rw [e1, e2, expTwoPiI_add₃, expTwoPiI_intCast₃, mul_one, expTwoPiI_int_mul, expTwoPiI_int_mul, map_zpow₀,
    h2]
theorem Pt.fixes_I (P : Pt g) (hg : 0 < g) (γ : ℂ ≃ₐ[P.K] ℂ) : γ I = I := by
  obtain ⟨U, χ, ⟨-, h2, h3⟩, h32, -, -⟩ := P.law γ 4 (by norm_num)
  have hU : (Int.castRingHom (ZMod 32)).mapMatrix U = 1 := by
    ext i j
    have h0 : (((U - 1) i j : ℤ) : ZMod 32) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 32).2 (by exact_mod_cast h32 i j)
    rw [Matrix.sub_apply, Int.cast_sub, sub_eq_zero] at h0
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom]
    rw [h0, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hz : (Int.castRingHom (ZMod 32)).mapMatrix (Uᵀ * StandardAlternatingMatrix₂ ℤ g * U) =
      (Int.castRingHom (ZMod 32)).mapMatrix (χ • StandardAlternatingMatrix₂ ℤ g) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom]
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    have := h3 i j
    rw [Matrix.sub_apply] at this
    have e : ((32 : ℕ) : ℤ) = 2 * ((4 : ℕ) : ℤ) ^ 2 := by norm_num
    rw [e]
    exact dvd_sub_comm.1 this
  have hUt : (Int.castRingHom (ZMod 32)).mapMatrix Uᵀ = 1 := by
    rw [RingHom.mapMatrix_apply, Matrix.transpose_map, ← RingHom.mapMatrix_apply, hU,
      Matrix.transpose_one]
  rw [map_mul, map_mul, hUt, hU, one_mul, mul_one] at hz
  have hEab : StandardAlternatingMatrix₂ ℤ g (Fin.castAdd g ⟨0, hg⟩) (Fin.natAdd g ⟨0, hg⟩) = 1 := by
    simp only [StandardAlternatingMatrix₂, Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₁₂, Matrix.one_apply_eq]
  have hab := congrFun (congrFun hz (Fin.castAdd g ⟨0, hg⟩)) (Fin.natAdd g ⟨0, hg⟩)
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, hEab,
    mul_one, Int.coe_castRingHom, Int.cast_one] at hab
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 χ 32).1 (by exact_mod_cast hab)
  have hζ : γ (ee (1 / 32)) = ee (1 / 32) := by
    have e1 : (1 : ℝ) / (2 * ((4 : ℕ) : ℝ) ^ 2) = 1 / 32 := by norm_num
    have e2 : (χ : ℝ) / (2 * ((4 : ℕ) : ℝ) ^ 2) = 1 / 32 + (t : ℝ) := by
      have : (χ : ℝ) = 1 + 32 * t := by
        have : χ = 1 + 32 * t := by push_cast at ht; linarith
        exact_mod_cast this
      rw [this]
      norm_num
      ring
    rw [e1, e2, expTwoPiI_add₃, expTwoPiI_intCast₃, mul_one] at h2
    exact h2
  have hI : ee (1 / 32) ^ 8 = I := by
    rw [← expTwoPiI_nat_mul, ee]
    convert Complex.exp_pi_div_two_mul_I using 2
    push_cast
    ring
  rw [← hI, map_pow, hζ]
theorem Pt.similitude (P : Pt g) {N : ℕ} (hN : N ≠ 0) (γ) :
    (P.X.r N γ)ᵀ * StandardAlternatingMatrix₂ (ZMod N) g * P.X.r N γ = P.X.χ N γ • StandardAlternatingMatrix₂ (ZMod N) g := by
  obtain ⟨U, χ, ⟨-, -, h3⟩, -, hU, hχ⟩ := P.law γ N hN
  rw [← hU, ← hχ]
  have key : (Int.castRingHom (ZMod N)).mapMatrix (Uᵀ * StandardAlternatingMatrix₂ ℤ g * U) =
      (Int.castRingHom (ZMod N)).mapMatrix (χ • StandardAlternatingMatrix₂ ℤ g) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom]
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    have := h3 i j
    rw [Matrix.sub_apply] at this
    exact dvd_trans (Dvd.intro (2 * (N : ℤ)) (by ring)) (dvd_sub_comm.1 this)
  rw [map_mul, map_mul] at key
  simp only [RingHom.mapMatrix_apply, Int.coe_castRingHom, Matrix.transpose_map,
    symplecticForm_map_intCast] at key
  rw [key, ← symplecticForm_map_intCast (S := ZMod N) (g := g)]
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
theorem Pt.extend (P : Pt g) (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F] :
    ∃ P' : Pt g, P'.k = P.k ∧ P'.c = P.c ∧ P'.K = P.K ⊔ F ∧
      ∀ (γ' : ℂ ≃ₐ[P'.K] ℂ) (γ : ℂ ≃ₐ[P.K] ℂ), (∀ z, γ' z = γ z) →
        ∀ N, P'.X.r N γ' = P.X.r N γ ∧ P'.X.χ N γ' = P.X.χ N γ := by
  have hK : P.K ≤ P.K ⊔ F := le_sup_left
  have : FiniteDimensional ℚ P.K := P.fin
  refine ⟨⟨P.k, P.sp, P.K ⊔ F, inferInstance, galoisRepRestrict hK P.X, ?_, P.c, P.c_ne, ?_, P.H,
    P.size⟩, rfl, rfl, rfl, ?_⟩
  · intro N hN
    obtain ⟨F0, hF0, h0⟩ := P.cont N hN
    exact ⟨F0, hF0, fun γ hγ => h0 (algEquivRestrictBaseHom hK γ) hγ⟩
  · intro γ N hN
    exact P.law (algEquivRestrictBaseHom hK γ) N hN
  · intro γ' γ hγ N
    have : algEquivRestrictBaseHom hK γ' = γ := AlgEquiv.ext fun z => hγ z
    exact ⟨congrArg (P.X.r N) this, congrArg (P.X.χ N) this⟩
theorem Pt.exists_allFix {J : Type} [Fintype J] [DecidableEq J] (P : Pt g) {j : ℕ}
    {W : Submodule ℚ (Ten ℚ J (g + g))} (h : TateAll P.X j W) :
    ∃ P' : Pt g, P'.k = P.k ∧ AllFix P'.X j W := by
  obtain ⟨F, hF, hT⟩ := h
  obtain ⟨P', hk, -, hKF, hr⟩ := P.extend F
  refine ⟨P', hk, ?_⟩
  intro γ' w hw N hN
  have hK : P.K ≤ P'.K := by rw [hKF]; exact le_sup_left
  have hfix : ∀ z ∈ F, algEquivRestrictBaseHom hK γ' z = z := fun z hz => by
    have hz' : z ∈ P'.K := by rw [hKF]; exact (le_sup_right : F ≤ P.K ⊔ F) hz
    exact γ'.commutes ⟨z, hz'⟩
  obtain ⟨h1, h2⟩ := hr γ' (algEquivRestrictBaseHom hK γ') (fun z => rfl) N
  have := hT (algEquivRestrictBaseHom hK γ') hfix w hw N hN
  simp only [FixMod] at this ⊢
  rw [h1, h2]
  exact this

end MumfordTateTateForms
