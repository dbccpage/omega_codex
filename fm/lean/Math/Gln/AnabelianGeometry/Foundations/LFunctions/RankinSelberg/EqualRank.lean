import Gln.AnabelianGeometry.Foundations.LFunctions.RankinSelberg.UnequalRank
import Gln.AnabelianGeometry.Foundations.LFunctions.RankinSelberg.HoweDegreeTwist
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om]

theorem exists_isRankinSelbergRootsPoles_of_rank_eq (hM : DoubleCosetMass.M0) (g0 : G0) (g1 : G1) (fs : CuspFormsFiniteSupport) (r0 : R0) (r1 : R1) (eu : EulerProductLogDerivative₂) (pl : DoubleCosetMass.EventuallyPeriodicSeriesProperty) (ih : HoweVectorEigenformProperty) (ot : CuspFormOrthogonalUnlessDual)
    (ho : Howe) (tw : CuspFormTwistsAndAdjoints) {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om}
    (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) {k₀ : ℕ} {sq : Om} {S : Finset (P ka K)} {A A' : Sat ka K Om} (hsq : sq ^ 2 = Nat.card ka)
    (hS : S.Nonempty) (hA : Cusp (k₀ + 1) sq (sS S) A) (hA' : Cusp (k₀ + 1) sq (sS S) A') : ∃ B B', IsRankinSelbergRootsPoles sq (sS S) A A' B B' := by
  have := fr.1
  have := fr.2.2.1
  have := fr.2.2.2.1
  have q0 : (Nat.card ka : Om) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  obtain ⟨⟨K1, om1, hW, hK1⟩, -⟩ := (g1 ka K Om gen K0 om ψ (k₀ + 1) fr).2 S
  have fr1 : IsGlobalCharacterFrame ka K Om gen K1 om1 ψ := ⟨fr.1, fr.2.1, fr.2.2.1, fr.2.2.2.1, hW, fr.2.2.2.2.2⟩
  have fr1' : IsGlobalCharacterFrame ka K Om gen K1 om1 ψ⁻¹ := ⟨fr.1, fr.2.1, fr.2.2.1, fr.2.2.2.1, hW, inv_ne_one.2 fr.2.2.2.2.2⟩
  choose t ht using hW.2.2.1
  obtain ⟨pi, hpi⟩ : ∃ pi : P ka K → Kˣ, ∀ V, B.IsUnif V (pi V : K) :=
    ⟨fun V => Units.mk0 (t V) fun h => B.Voc_unif_ne_zero V (ht V) (by rw [h, map_zero]), ht⟩
  have hA'i := (r0 ka K Om gen K0 om ψ (k₀ + 1) fr sq S A' hsq hS hA').1
  obtain ⟨-, φ0, hφ0⟩ := id hA
  obtain ⟨-, φ0'', hφ0''⟩ := id hA'
  obtain ⟨-, φ0', hφ0'⟩ := id hA'i
  obtain ⟨m1, H1⟩ := (ho ka K Om gen K1 om1 ψ k₀ fr1 sq pi S A hsq hpi hK1).2 φ0 hφ0
  obtain ⟨m2, H2⟩ := (ho ka K Om gen K1 om1 ψ k₀ fr1 sq pi S A' hsq hpi hK1).2 φ0'' hφ0''
  obtain ⟨m3, H3⟩ := (ho ka K Om gen K1 om1 ψ⁻¹ k₀ fr1' sq pi S A'.inv hsq hpi hK1).2 φ0' hφ0'
  obtain ⟨m, hmd⟩ : ∃ m, m = max m1 (max m2 m3) + 1 := ⟨_, rfl⟩
  have hm : 1 ≤ m := by omega
  obtain ⟨φ, eφ, hφ, -⟩ := H1 m (by omega)
  obtain ⟨φ'', eφ'', hφ'', -⟩ := H2 m (by omega)
  obtain ⟨φ', eφ', hφ', -⟩ := H3 m (by omega)
  obtain ⟨N1, cf1, nz1, v1⟩ := id eφ
  obtain ⟨N2, cf2, nz2, v2⟩ := id eφ'
  obtain ⟨N3, cf3, nz3, v3⟩ := id eφ''
  obtain ⟨N, hN⟩ : ∃ N, N = N1 + N2 + N3 := ⟨_, rfl⟩
  have l1 : N1 ≤ N := hN ▸ le_add_of_le_of_nonneg (le_add_of_nonneg_right cf2.1) cf3.1
  have l2 : N2 ≤ N := hN ▸ le_add_of_le_of_nonneg (le_add_of_nonneg_left cf1.1) cf3.1
  have nV : ∀ V, V ∉ S → N V = 0 := fun V hV => by
    have hV' := val_mem_sS_iff_mem.not.2 hV
    rw [hN]; simp [(v1 V hV').1, (v2 V hV').1, (v3 V hV').1]
  obtain ⟨V₀, hV₀⟩ := id hS
  obtain ⟨M1, hM1, z1⟩ := cf1.2.2.2.1
  obtain ⟨M2, hM2, z2⟩ := cf2.2.2.2.1
  obtain ⟨M3, hM3, z3⟩ := cf3.2.2.2.1
  obtain ⟨z, hzd⟩ : ∃ z : Fam ka K (k₀ + 1), z = CentralElementAtPlace V₀ (pi V₀) ((M1 * M2 * M3 : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨e, hed⟩ : ∃ e : ℕ, e = M1 * M2 * M3 * ((k₀ + 1) * V₀.deg) := ⟨_, rfl⟩
  have hz : z ∈ Subgroup.center (Fam ka K (k₀ + 1)) := hzd ▸ centralElementAtPlace_mem_center _ _ _
  have az : IsAdelicFamily z := hzd ▸ isAdelicFamily_centralElementAtPlace _ _ _
  have dz : IsDeg z e := by
    have := isDeg_centralElementAtPlace (k := k₀ + 1) V₀ (pi V₀) (hpi V₀) ((M1 * M2 * M3 : ℕ) : ℤ)
    rw [hzd, hed]; convert this using 1; push_cast; ring
  have he : 1 ≤ e := by
    have := one_le_place_degree fr.1 fr.2.1 V₀
    rw [hed]; exact Nat.one_le_iff_ne_zero.2 (by simp only [ne_eq, mul_eq_zero, not_or]; omega)
  have zf : ∀ (f : Fam ka K (k₀ + 1) → Om) (M : ℕ), (∀ g w, IsAdelicFamily g → IsAdelicFamily w → w ∈ Subgroup.center (Fam ka K (k₀ + 1)) → f (w ^ M * g) = f g) →
      M ∣ M1 * M2 * M3 → ∀ g, IsAdelicFamily g → f (g * z) = f g := by
    rintro f M hf ⟨j, hj⟩ g hg
    have hz' : z = (CentralElementAtPlace V₀ (pi V₀) (j : ℤ) : Fam ka K (k₀ + 1)) ^ M := by
      rw [hzd, centralElementAtPlace_pow]; congr 1; rw [hj]; push_cast; ring
    rw [Subgroup.mem_center_iff.1 hz g, hz']
    exact hf g _ hg (isAdelicFamily_centralElementAtPlace _ _ _) (centralElementAtPlace_mem_center _ _ _)
  have zφ := zf φ M1 z1 ⟨M2 * M3, by ring⟩
  have zφ' := zf φ' M2 z2 ⟨M1 * M3, by ring⟩
  have zφ'' := zf φ'' M3 z3 ⟨M1 * M2, by ring⟩
  have auN : IsLeftRightInvariantOfLevel ⊤ N (φ * φ') := automorphic_mul (au_top_of_isFiniteOrderCuspForm_of_le cf1 l1) (au_top_of_isFiniteOrderCuspForm_of_le cf2 l2)
  have per : ∀ n : ℤ, DegreeClassIntegral N (n + e) (φ * φ') = DegreeClassIntegral N n (φ * φ') :=
    degreeClassIntegral_add_of_invariant hM g0 fr auN (finiteSupport_degree_part_cusp_mul_invariant g0 fs fr (cuspForm_of_level_le cf1 le_rfl) auN) hz az dz fun g hg => by
      simp only [Pi.mul_apply]; rw [zφ g hg, zφ' g hg]
  obtain ⟨c1, e0, d0, c10, hR⟩ := r1 ka K Om gen K1 om1 ψ k₀ fr1 sq pi S A A'.inv m N φ φ' hsq hpi ⟨V₀, hV₀⟩ hK1 hm eφ eφ' hφ hφ' auN
  obtain ⟨L0, eL⟩ := eu ka K Om gen K0 om ψ (k₀ + 1) fr S (A.mul A'.inv)
  have cL : PowerSeries.constantCoeff (PowerSeries.mk (PartialLSeriesCoeff S (A.mul A'.inv))) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, L0]
  obtain ⟨p, hp⟩ : ∃ p : ℕ → Om, ∀ d, p d = c1 * DegreeClassIntegral N (d + e0) (φ * φ') := ⟨_, fun _ => rfl⟩
  obtain ⟨B, B', h0, hnd, hdis, hc, hX⟩ := pl Om (PowerSeries.mk (PartialLSeriesCoeff S (A.mul A'.inv))) p (Nat.card ka) e d0 q0 he cL
    (fun d => by rw [hp, hp, ← per ((d : ℤ) + e0)]; congr 2; push_cast; ring)
    (fun d hd => by rw [PowerSeries.coeff_mk, hR d hd, hp]; ring)
  have key : ∀ c : Om, c ^ e = 1 → ∑ d ∈ Finset.range e, p d / c ^ d =
      c1 * c ^ e0 * ∑ d ∈ Finset.range e, DegreeClassIntegral N d (φ * fun g => c⁻¹ ^ dg g * φ' g) := by
    intro c hc
    have c0 : c ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hc; exact zero_ne_one hc
    have hF : ∀ x : ℤ, DegreeClassIntegral N (x + e) (φ * φ') / c ^ (x + e) = DegreeClassIntegral N x (φ * φ') / c ^ x := fun x => by
      rw [per, zpow_add₀ c0, zpow_natCast, hc, mul_one]
    have h1 : ∀ d : ℕ, p d / c ^ d = c1 * c ^ e0 * (DegreeClassIntegral N ((d : ℤ) + e0) (φ * φ') / c ^ ((d : ℤ) + e0)) := fun d => by
      rw [hp, zpow_add₀ c0, zpow_natCast]; field_simp
    have h2 : ∀ d : ℕ, DegreeClassIntegral N d (φ * fun g => c⁻¹ ^ dg g * φ' g) = DegreeClassIntegral N d (φ * φ') / c ^ (d : ℤ) := fun d => by
      rw [itg_mul_zpow_dg g0 fr, inv_zpow, div_eq_inv_mul]
    rw [Finset.sum_congr rfl fun d _ => h1 d, ← Finset.mul_sum,
      sum_range_add_int_of_periodic (fun x : ℤ => DegreeClassIntegral N x (φ * φ') / c ^ x) e hF e0]
    simp only [h2]
  have pk : ∀ c : Om, c ^ e = 1 → c ≠ 0 ∧ IsFiniteOrderCuspForm N2 (fun g => c⁻¹ ^ dg g * φ' g) ∧ HasPeriodicDegreeIntegrals N e (φ * fun g => c⁻¹ ^ dg g * φ' g) ∧
      ∀ V, V ∉ S → EigAt sq (fun g => c⁻¹ ^ dg g * φ' g) V ((A'.inv V).map (c⁻¹ ^ V.deg * ·)) := by
    intro c hc
    have c0 : c ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hc; exact zero_ne_one hc
    have cfψ := isFiniteOrderCuspForm_degree_twist g0 fr ⟨e, he, by rw [inv_pow, hc, inv_one]⟩ cf2
    refine ⟨c0, cfψ, ⟨he, automorphic_mul (au_top_of_isFiniteOrderCuspForm_of_le cf1 l1) (au_top_of_isFiniteOrderCuspForm_of_le cfψ l2), fun d => ?_⟩, fun V hV => ?_⟩
    · rw [itg_mul_zpow_dg g0 fr, itg_mul_zpow_dg g0 fr, per, zpow_add₀ (inv_ne_zero c0), zpow_natCast, inv_pow, hc, inv_one, mul_one]
    · have hV' := val_mem_sS_iff_mem.not.2 hV
      exact (tw ka K Om gen K0 om ψ (k₀ + 1) fr sq N2 φ' φ' V (A'.inv V) hsq (au_top_of_isFiniteOrderCuspForm cf2) (v2 V hV').1 (v2 V hV').2).1 c⁻¹ (inv_ne_zero c0)
  refine ⟨B, B', isRankinSelbergRootsPoles_of_logDerivative h0 _ cL eL hX, hnd, hdis, fun c => ?_⟩
  rw [hsq, hc c]
  constructor
  · rintro ⟨hce, hs⟩
    obtain ⟨c0, cfψ, pe, eψ⟩ := pk c hce
    rw [key c hce] at hs
    have hs' := right_ne_zero_of_mul hs
    intro V hV
    have hVS : V ∉ S := val_mem_sS_iff_mem.not.1 hV
    have := ot ka K Om gen K0 om ψ (k₀ + 1) fr sq N e φ _ V (A V) _ hsq (cuspForm_of_level_le cf1 l1) (au_top_of_isFiniteOrderCuspForm_of_le cfψ l2) (nV V hVS) (v1 V hV).2
      (eψ V hVS) pe hs'
    change ((A' V).map (·⁻¹)).map (c⁻¹ ^ V.deg * ·) = _ at this
    rw [map_inv_map_inv_pow_mul] at this
    exact (Multiset.map_injective inv_injective this).symm
  · intro hT
    obtain ⟨Ea, -, hRa⟩ := (r0 ka K Om gen K0 om ψ (k₀ + 1) fr sq S A hsq hS hA).2
    obtain ⟨Eb, -, hRb⟩ := (r0 ka K Om gen K0 om ψ (k₀ + 1) fr sq S A' hsq hS hA').2
    obtain ⟨V1, hV1⟩ := exists_place_not_mem fr.1 fr.2.1 S
    have hV1' := val_mem_sS_iff_mem.not.2 hV1
    obtain ⟨Ma, Ma0, ea⟩ := isOfFinOrder_iff_pow_eq_one.1 (hRa V1 hV1).1
    obtain ⟨Mb, Mb0, eb⟩ := isOfFinOrder_iff_pow_eq_one.1 (hRb V1 hV1).1
    have hpr : (A V1).prod = (c ^ V1.deg) ^ (k₀ + 1) * (A' V1).prod := by
      rw [hT V1 hV1']
      show ((A' V1).map (c ^ V1.deg * ·)).prod = _
      rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, card_satake_of_cuspidal hA' hV1, Multiset.map_id']
    have fin : ∃ M : ℕ, 1 ≤ M ∧ c ^ M = 1 := by
      have := one_le_place_degree fr.1 fr.2.1 V1
      refine ⟨V1.deg * (k₀ + 1) * (Ma * Mb), Nat.one_le_iff_ne_zero.2 (by simp only [ne_eq, mul_eq_zero, not_or]; omega), ?_⟩
      have h1 : (A V1).prod ^ (Ma * Mb) = 1 := by rw [pow_mul, ea, one_pow]
      have h2 : (A' V1).prod ^ (Ma * Mb) = 1 := by rw [mul_comm, pow_mul, eb, one_pow]
      rw [hpr, mul_pow, h2, mul_one, ← pow_mul, ← pow_mul] at h1
      rw [mul_assoc]; exact h1
    obtain ⟨M, hM0, hMc⟩ := fin
    have c0 : c ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hMc; exact zero_ne_one hMc
    have cfχ := isFiniteOrderCuspForm_degree_twist g0 fr ⟨M, hM0, hMc⟩ cf3
    obtain ⟨g3, hg3, hne3⟩ := nz3
    have eχ : Eig sq (sS S) (fun g => c ^ dg g * φ'' g) A := ⟨N3, cfχ, ⟨g3, hg3, mul_ne_zero (zpow_ne_zero _ c0) hne3⟩,
      fun V hV => ⟨(v3 V hV).1, by
        rw [hT V hV]
        exact (tw ka K Om gen K0 om ψ (k₀ + 1) fr sq N3 φ'' φ'' V (A' V) hsq (au_top_of_isFiniteOrderCuspForm cf3) (v3 V hV).1 (v3 V hV).2).1 c c0⟩⟩
    obtain ⟨la, hla⟩ := (ho ka K Om gen K1 om1 ψ k₀ fr1 sq pi S A hsq hpi hK1).1 m hm φ _ eφ eχ hφ (howe_vector_unramified_twist hφ'' c)
    have hce : c ^ e = 1 := by
      have a2 : c ^ dg (g3 * z) * φ'' (g3 * z) = c ^ dg g3 * φ'' g3 := by
        rw [hla _ (adelic_mul hg3 az), zφ g3 hg3, ← hla g3 hg3]
      rw [degree_mul_of_isDegree g0 fr hg3 az dz, zφ'' g3 hg3, zpow_add₀ c0, zpow_natCast] at a2
      have ne : c ^ dg g3 * φ'' g3 ≠ 0 := mul_ne_zero (zpow_ne_zero _ c0) hne3
      apply mul_left_cancel₀ ne
      linear_combination a2
    obtain ⟨-, cfψ, pe, eψ⟩ := pk c hce
    obtain ⟨g2, hg2, hne2⟩ := nz2
    have eψA : Eig sq (sS S) (fun g => c⁻¹ ^ dg g * φ' g) A.inv := ⟨N2, cfψ,
      ⟨g2, hg2, mul_ne_zero (zpow_ne_zero _ (inv_ne_zero c0)) hne2⟩, fun V hV => ⟨(v2 V hV).1, by
        have e' : A.inv V = (A'.inv V).map (c⁻¹ ^ V.deg * ·) := by
          change (A V).map (·⁻¹) = ((A' V).map (·⁻¹)).map _
          rw [map_inv_map_inv_pow_mul, hT V hV]; rfl
        rw [e']; exact eψ V (val_mem_sS_iff_mem.not.1 hV)⟩⟩
    have := ih ka K Om gen K1 om1 ψ k₀ fr1 sq pi S A m N e φ _ hsq hpi hK1 hm eφ eψA hφ (howe_vector_unramified_twist hφ' c⁻¹) pe
    refine ⟨hce, ?_⟩
    rw [key c hce]
    exact mul_ne_zero (mul_ne_zero c10 (zpow_ne_zero _ c0)) this
end PadicSections.G.FunctionFieldLanglands.B2
