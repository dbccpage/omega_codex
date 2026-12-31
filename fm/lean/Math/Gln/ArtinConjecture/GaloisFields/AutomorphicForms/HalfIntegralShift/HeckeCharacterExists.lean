import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HalfIntegralShift.CongruenceIdeles
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Matrix NumberField.InfinitePlace.Completion Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HalfIntegralShiftReduction
open ArtinGalois.Fam.F8B_hk2 (uF uC IsUnitaryHeckeCharacter₆)
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]

abbrev pr : Kˣ →* (RamanujanSelberg.Ad K)ˣ := Units.map (algebraMap K (RamanujanSelberg.Ad K)).toMonoidHom

theorem fv_pr_eq_algebraMap (v : RamanujanSelberg.Pl K) (y : Kˣ) : (fv v (pr y) : v.adicCompletion K) = algebraMap K (v.adicCompletion K) y := rfl

theorem valuation_of_principal_mem_congruenceIdeles {ℓ : ℕ} {y : Kˣ} (h : pr y ∈ G0 ℓ) (v : RamanujanSelberg.Pl K) :
    v.valuation K (y : K) = 1 ∧ v.valuation K ((y : K) - 1) ≤ v.valuation K (ℓ : K) := by
  have := mem_G0.1 h v
  obtain ⟨a, b⟩ := this
  rw [fv_pr_eq_algebraMap] at a b
  rw [← map_one (algebraMap K (v.adicCompletion K)), ← map_sub, ← map_natCast (algebraMap K (v.adicCompletion K))] at b
  change Valued.v (((y : K) : v.adicCompletion K)) = 1 at a
  change Valued.v ((((y : K) - 1 : K) : v.adicCompletion K)) ≤ Valued.v (((ℓ : K) : v.adicCompletion K)) at b
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at a
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at b
  exact ⟨a, b⟩

theorem emb_cong {ℓ : ℕ} (hℓ : ℓ ≠ 0) {y : Kˣ} (h : pr y ∈ G0 ℓ) (σ : K →+* ℂ) :
    Units.map σ.toMonoidHom y ∈ Cong ℓ := by
  have key : ∀ x : Kˣ, pr x ∈ G0 ℓ → ∃ b, IsIntegral ℤ b ∧ σ (x : K) = 1 + ℓ * b := fun x hx => by
    have h0 : (ℓ : K) ≠ 0 := Nat.cast_ne_zero.2 hℓ
    obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K (((x : K) - 1) / (ℓ : K)) fun v => by
      rw [map_div₀]
      exact div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h0)) |>.2 (valuation_of_principal_mem_congruenceIdeles hx v).2
    refine ⟨σ (algebraMap (𝓞 K) K b), map_isIntegral_int σ (RingOfIntegers.isIntegral_coe b), ?_⟩
    rw [hb, map_div₀, map_sub, map_one, map_natCast, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hℓ)]
    ring
  refine ⟨key y h, ?_⟩
  obtain ⟨b, hb, e⟩ := key y⁻¹ (by rw [map_inv]; exact inv_mem h)
  exact ⟨b, hb, e⟩

theorem prod_norm_embedding_eq_one_of_pr_mem {ℓ : ℕ} {y : Kˣ} (h : pr y ∈ G0 ℓ) : ∏ w : InfinitePlace K, ‖w.embedding (y : K)‖ = 1 := by
  obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K (y : K) fun v => (valuation_of_principal_mem_congruenceIdeles h v).1.le
  obtain ⟨b', hb'⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K ((y⁻¹ : Kˣ) : K) fun v =>
    (valuation_of_principal_mem_congruenceIdeles (ℓ := ℓ) (y := y⁻¹) (by rw [map_inv]; exact inv_mem h) v).1.le
  have hu : IsUnit b := IsUnit.of_mul_eq_one b' (RingOfIntegers.coe_injective (by
    rw [map_mul, map_one, hb, hb']; exact y.mul_inv))
  have e := InfinitePlace.prod_eq_abs_norm (y : K)
  rw [← hb] at e
  have hN : |Algebra.norm ℚ (algebraMap (𝓞 K) K b)| = 1 := by
    rw [← RingOfIntegers.coe_norm]
    exact NumberField.isUnit_iff_norm.1 hu
  rw [hN, Rat.cast_one, hb] at e
  have e2 : (∏ w : InfinitePlace K, ‖w.embedding (y : K)‖) ^ 2 = 1 := by
    rw [← Finset.prod_pow, ← e]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [InfinitePlace.norm_embedding_eq, InfinitePlace.mult_isComplex ⟨w, cx w⟩]
  exact (pow_eq_one_iff_of_nonneg (Finset.prod_nonneg fun w _ => norm_nonneg _) two_ne_zero).1 e2

theorem exists_phase_zpow_mul_norm_eq {k : ℤ} (hk : Odd k) (z : ℂˣ) : ∃ m : ℤ, k = 2 * m - 1 ∧
    ((ph z ^ k : Circle) : ℂ) * (‖(z : ℂ)‖ : ℝ) = ((z ^ m * (Units.map (starRingEnd ℂ).toMonoidHom z) ^ (1 - m) : ℂˣ) : ℂ) := by
  obtain ⟨m, rfl⟩ := hk
  refine ⟨m + 1, by ring, ?_⟩
  have h0 : ((‖(z : ℂ)‖ : ℝ) : ℂ) ≠ 0 := by simp
  have hz := z.ne_zero
  have hc : starRingEnd ℂ (z : ℂ) = ((‖(z : ℂ)‖ : ℝ) : ℂ) ^ 2 / (z : ℂ) := by
    rw [eq_div_iff hz, mul_comm, Complex.mul_conj']
  rw [Circle.coe_zpow, complexPhase_val, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val]
  show _ = (z : ℂ) ^ (m + 1) * (starRingEnd ℂ (z : ℂ)) ^ (1 - (m + 1))
  rw [hc, show 1 - (m + 1) = -m by ring, _root_.zpow_neg, div_zpow, div_zpow, ← zpow_natCast _ 2, ← _root_.zpow_mul,
    zpow_add₀ hz, _root_.zpow_one, zpow_add₀ hz, _root_.zpow_one, zpow_add₀ h0, _root_.zpow_one]
  field_simp
  simp only [← zpow_natCast, ← _root_.zpow_mul]
  norm_num [mul_comm]

theorem infinityTypeCharacter_pr_eq_one {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {χ : (RamanujanSelberg.Ad K)ˣ →* ℂ} {k : InfinitePlace K → ℤ} (hodd : ∀ w, Odd (k w))
    (hn : ∀ z, ‖χ z‖ = 1) (hc : Continuous χ) (hq : ∀ y : Kˣ, χ (pr y) = 1)
    (hk : ∀ w z, χ (uC w (cx w) z) = ((ph z ^ k w : Circle) : ℂ)) {y : Kˣ} (hy : pr y ∈ G0 ℓ) :
    infinityTypeCharacter k (pr y) = 1 := by
  obtain ⟨r, hr⟩ : ∃ r : (ArtinGaloisProofs.HeckeCharacterOfForm.R K)ˣ, ((Units.map ArtinGaloisProofs.HeckeCharacterOfForm.inR r : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K).2 = (pr y : RamanujanSelberg.Ad K).2 := by
    have hint : ∀ x : (RamanujanSelberg.Ad K)ˣ, x ∈ G0 ℓ → ∀ v, (fv v x : v.adicCompletion K) ∈ v.adicCompletionIntegers K :=
      fun x hx v => (mem_G0.1 hx v).1.le
    refine ⟨⟨fun v => ⟨_, hint _ hy v⟩, fun v => ⟨_, hint _ (inv_mem hy) v⟩, funext fun v => Subtype.ext ?_,
      funext fun v => Subtype.ext ?_⟩, RestrictedProduct.ext _ _ fun v => rfl⟩
    · show (fv v (pr y) : v.adicCompletion K) * (fv v (pr y)⁻¹ : (v.adicCompletion K)ˣ) = 1
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
    · show ((fv v (pr y)⁻¹ : (v.adicCompletion K)ˣ) : v.adicCompletion K) * fv v (pr y) = 1
      rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
  obtain ⟨M, hM, hpow⟩ := infinityTypeCharacter_fin hn hc hq hk y r hr
  choose m hm1 hm2 using fun w => exists_phase_zpow_mul_norm_eq (hodd w) (eu w (pr y))
  set z : ℂˣ := ∏ w, (eu w (pr y)) ^ (m w) * (Units.map (starRingEnd ℂ).toMonoidHom (eu w (pr y))) ^ (1 - m w)
  have hz : z ∈ Cong ℓ := (Cong ℓ).prod_mem fun w _ => by
    have e : eu w (pr y) = Units.map w.embedding.toMonoidHom y := Units.ext (eu_algebraMap_eq_embedding w y)
    have h := emb_cong (show ℓ ≠ 0 by omega) hy w.embedding
    rw [e]
    exact mul_mem (zpow_mem h _) (zpow_mem (Cong_star h) _)
  have hv : (infinityTypeCharacter k (pr y) : ℂ) = z := by
    show _ = ((∏ w, _ : ℂˣ) : ℂ)
    rw [infinityTypeCharacter_val, show ((∏ w, ph (eu w _) ^ k w : Circle) : ℂ) = _ from map_prod Circle.coeHom _ _, Units.coe_prod,
      ← Finset.prod_congr rfl (fun w _ => hm2 w), Finset.prod_mul_distrib, ← Complex.ofReal_prod]
    simp only [eu_algebraMap_eq_embedding, prod_norm_embedding_eq_one_of_pr_mem hy, Complex.ofReal_one, mul_one]
    rfl
  have z1 := root_one hℓ hz hM (Units.ext (by rw [Units.val_pow_eq_pow_val, ← hv, ← Circle.coe_pow, hpow]; rfl))
  exact Circle.ext (by rw [hv, z1]; rfl)

theorem exists_rho {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {χ : (RamanujanSelberg.Ad K)ˣ →* ℂ} {k : InfinitePlace K → ℤ} (hodd : ∀ w, Odd (k w))
    (hn : ∀ z, ‖χ z‖ = 1) (hc : Continuous χ) (hq : ∀ y : Kˣ, χ (pr y) = 1)
    (hk : ∀ w z, χ (uC w (cx w) z) = ((ph z ^ k w : Circle) : ℂ)) :
    ∃ ρ : (RamanujanSelberg.Ad K)ˣ →* Circle, IsUnitaryHeckeCharacter₆ ρ ∧ ∀ a ∈ G0 ℓ, ρ a = infinityTypeCharacter k a := by
  obtain ⟨f, f1, f2⟩ := ArtinGaloisProofs.charExt.ext_char (G := (RamanujanSelberg.Ad K)ˣ) (R := G0 (K := K) ℓ) (pr (K := K)).range
    (fun a b => by rw [mul_comm a b, mul_inv_cancel_right, mul_inv_cancel]; exact one_mem _)
    (G0 ℓ).subtype ((Circle.toUnits.comp (infinityTypeCharacter k)).comp (G0 ℓ).subtype) (fun r ⟨y, hy⟩ => by
      refine Units.ext ?_
      show (infinityTypeCharacter k (r : (RamanujanSelberg.Ad K)ˣ) : ℂ) = 1
      have hy' : pr y = (r : (RamanujanSelberg.Ad K)ˣ) := hy
      rw [← hy', infinityTypeCharacter_pr_eq_one hℓ hodd hn hc hq hk (hy' ▸ r.2)]
      rfl)
  have hph : ∀ z : Circle, ph (Circle.toUnits z) = z := fun z => Circle.ext (by
    rw [complexPhase_val]
    show (z : ℂ) / ((‖(z : ℂ)‖ : ℝ) : ℂ) = z
    rw [Circle.norm_coe, Complex.ofReal_one, div_one])
  have hG : ∀ a ∈ G0 (K := K) ℓ, ph (f a) = infinityTypeCharacter k a := fun a ha => by
    rw [show f a = Circle.toUnits (infinityTypeCharacter k a) from f2 ⟨a, ha⟩, hph]
  refine ⟨ph.comp f, ⟨?_, fun y => ?_⟩, hG⟩
  · refine continuous_of_continuousAt_one _ (ContinuousAt.congr ?_ (eventually_of_mem (G0_nhds (show ℓ ≠ 0 by omega)) fun a ha => (hG a ha).symm))
    refine Continuous.continuousAt ?_
    have cph : ∀ w : InfinitePlace K, Continuous fun a : (RamanujanSelberg.Ad K)ˣ => ph (eu w a) := fun w => by
      refine continuous_induced_rng.2 ?_
      show Continuous fun a : (RamanujanSelberg.Ad K)ˣ => (ph (eu w a) : ℂ)
      simp only [complexPhase_val]
      have ce : Continuous fun a : (RamanujanSelberg.Ad K)ˣ => (eu w a : ℂ) :=
        (ArtinGaloisProofs.F8B_hecke.E_cont (cx w)).comp ((continuous_apply w).comp (continuous_fst.comp Units.continuous_val))
      exact ce.div (Complex.continuous_ofReal.comp ce.norm) fun a => by simp
    have e : ⇑(infinityTypeCharacter (K := K) k) = fun a => ∏ w, ph (eu w a) ^ k w := funext (infinityTypeCharacter_val k)
    rw [e]
    exact continuous_finsetProd _ fun w _ => (cph w).zpow _
  · show ph (f _) = 1
    rw [f1 _ ⟨y, rfl⟩, map_one]

end ArtinGaloisProofs.HalfIntegralShiftReduction
