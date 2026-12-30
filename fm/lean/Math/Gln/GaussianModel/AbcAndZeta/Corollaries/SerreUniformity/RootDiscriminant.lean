import Gln.ForMathlib.NumberField.Discriminant.Bounds
import Gln.GaussianModel.AbcAndZeta.Corollaries.SerreUniformity.Intersection
import Gln.GaussianModel.AbcAndZeta.Corollaries.SerreUniformity.CongruentIsogeny
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open Modular arithmeticModularFunctions NumberField IsDedekindDomain.HeightOneSpectrum Real Module
open scoped Matrix.Module MatrixGroups

namespace SerreUniformityTheory.SmallImagePoint

variable {p : ℕ} [Fact p.Prime] (S : SmallImagePoint p)

open Matrix Finset in
theorem HasSmallIsogeny.hasCommonMultipleOfHeightLE {S : SmallImagePoint p} {Q}
    (hQ : S.HasSmallIsogeny Q)
    {k : ℕ} (hk : 0 < k) (le_p : k ^ 6 ≤ p) {v w : Fin 2 → GaloisField p 2} (hv : v ≠ 0) :
    S.HasCommonMultipleOfHeightLE (S.isogenousValues Q (lineTransporter p v w) 1) (12 / k) := by
  classical
  set Z := reduce p (S.isogenyGenerator Q)
  have pow_le {i} (hi : i ≤ 6) : (k * 1) ^ i ≤ p := by grw [mul_one, hi, le_p]
  have multiple {V} (le : V ≤ lineTransporter p v w) (misses : Z ∈ V → Z.det = 0) :
      S.HasCommonMultipleOfHeightLE (S.isogenousValues Q V 1) ((1 : ℕ) / k) := by
    refine S.hasCommonMultipleOfHeightLE_isogenousValues one_pos hk
      (pow_le (by norm_num)) Q hv le le_rfl
      (of_mem := fun _ mem ↦ ?_) (of_le := fun _ large ↦ by simpa using le_p.trans large)
    have large : p ≤ S.isogenyDegree Q := hQ.1.le_isogenyDegree (misses mem)
    simpa using (pow_le (by norm_num)).trans large
  by_cases! misses : Z ∈ lineTransporter p v w → Z.det = 0
  ·
    refine .of_cover (fun _ : Unit ↦ multiple le_rfl misses) (covers := by simp) (le := ?_)
    simp [field]
  obtain ⟨⟨s, hs : Z • v = s • w⟩, invertible⟩ := misses
  let u := Z • v
  have hu : u ≠ 0 := mt (det_eq_zero_of_smul_eq_zero hv) invertible
  have keeps {X} (mem : X ∈ lineTransporter p v w) : X * Z.adjugate ∈ lineTransporter p u u := by
    obtain ⟨t, ht : X • v = t • w⟩ := mem
    use Z.det • (t / s)
    calc (X * Z.adjugate) • Z • v = Z.det • t • w := by
          simp [← mul_smul, mul_assoc, adjugate_mul, ← ht]
      _ = (Z.det • (t / s)) • Z • v := by
          simp [hs, smul_smul, left_ne_zero_of_smul (hs.symm.trans_ne hu)]
  let ratios := (Polynomial.nthRoots 12 (1 : GaloisField p 2)).toFinset.erase 1
  let V (ζ : ratios) :=
    lineTransporter p v w ⊓ (eigenvalueRatioSpace p u ζ).comap (LinearMap.mulRight _ Z.adjugate)
  have notMem (ζ) : Z ∉ V ζ := fun mem ↦ by
    have fixed : ζ.1 • Z.det • u = Z.det • u := by
      simpa [eigenvalueRatioSpace, mul_adjugate, mul_two, add_smul, eq_comm] using mem.2
    exact ne_of_mem_erase ζ.2 (smul_left_injective _ (smul_ne_zero invertible hu) (by simpa))
  have covers (O) (unit : O.valuation S.badModulus = 1) :
      ∀ y ∈ S.isogenousValues Q (lineTransporter p v w) 1 O, ∃ ζ,
      y ∈ S.isogenousValues Q (V ζ) 1 O := by
    rintro _ ⟨ne, X, R, rfl, image, det_le, mem⟩
    have det_eq : X.det = 1 := le_antisymm det_le image.isIsogeny.1
    obtain ⟨ζ, ne_one, root : ζ ^ 12 = 1, ratio⟩ :=
      image.exists_mem_eigenvalueRatioSpace unit det_eq hQ ne.symm invertible hu (keeps mem)
    exact ⟨⟨ζ, by simp [ratios, ne_one, root]⟩, ne, X, R, rfl, image, det_le, mem, ratio⟩
  have few : #ratios ≤ 12 := by
    grw [card_erase_le, Multiset.toFinset_card_le, Polynomial.card_nthRoots]
  refine .of_cover (fun ζ ↦ multiple inf_le_left (absurd · (notMem ζ))) covers ?_
  calc ∑ _ : ratios, ((1 : ℕ) / k : ℝ) = #ratios / k := by simp [div_eq_mul_inv]
    _ ≤ 12 / k := by grw [few, Nat.cast_ofNat]

theorem logRootDiscr_le {k : ℕ} (hk : 0 < k) (le_p : k ^ 8 ≤ p) :
    logRootDiscr S.lambdaField ≤ 10 ^ 40 * S.referenceHeight *
    (12 * (finrank ℚ S.lambdaField / k ^ 2 + S.smallIsogenyCount * (12 / k))) +
      (1 + Nat.log 2 (finrank ℚ S.lambdaField)) * log S.badModulus := by
  have multiple : S.HasCommonMultipleOfHeightLE (S.congruentValues · 1)
      (12 * (finrank ℚ S.lambdaField / k ^ 2 + S.smallIsogenyCount * (12 / k))) :=
    mod_cast S.hasCommonMultipleOfHeightLE_congruentValues one_pos (pow_pos hk 2)
      (by simpa [← pow_mul])
      (by positivity) fun _ hQ _ hv _ ↦
        hQ.hasCommonMultipleOfHeightLE hk (le_p.trans' (Nat.pow_le_pow_right hk (by norm_num))) hv
  let K := S.lambdaField
  let L := S.levelField S.badModulus
  let b (w : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) : ℝ :=
    w.asIdeal.ramificationIdx (𝓞 K) * (w.under (𝓞 K)).differentExponent ℚ
  have average : logRootDiscr K = primeAverage b := by
    rw [logRootDiscr_eq_primeAverage, ← primeAverage_under L]
  have finite : b.HasFiniteSupport :=
    .fun_mul_right _ (finite_preimage_under L (hasFiniteSupport_differentExponent ..))
  have hensel (w) : b w ≤ (1 + Nat.log 2 (finrank ℚ K)) * w.ord (w.residueChar : L) := by
    simp only [b]
    grw [differentExponent_le_ramificationIdx_int_mul,
      Nat.log_anti_left one_lt_two (residueChar_prime _).two_le, w.ord_residueChar,
      w.ramificationIdx_int_eq_mul (K := K)]
    exact le_of_eq (by push_cast; ring)
  rw [average]
  refine multiple.primeAverage_le finite (by positivity) hensel fun w O hO unit _ ↦ ?_
  let ι := L.val
  let x := algebraMap K L S.lambda
  have j_mem := S.jInvariant_mem unit
  have x_mem : ι x ∈ O := modularLambda_mem (S.valuation_six_mul_badModulus unit) j_mem
  have covers (τ) (ne : τ ≠ ι) (near : ∀ z, ι z ∈ O → O.valuation (τ z - ι z) < 1) :
      τ x ∈ S.congruentValues O 1 :=
    apply_mem_congruentValues unit ne fun f ↦ near _ (apply_mem_of_jInvariant_mem f.2 1 j_mem)
  obtain ⟨c, s, ord_eq, subset, prod_le⟩ : ∃ (c : L) (s : Finset ℂ),
      w.ord c = w.differentExponent ℚ ∧ ↑s ⊆ S.congruentValues O 1 ∧
        ∏ y ∈ s, O.valuation (ι x - y) ≤ O.valuation (ι c) :=
    w.exists_different_dvd_prod_sub (fun _ ↦ trace_eq_sum_embeddings ℂ) hO (x := fun _ ↦ x)
      (y := id) (fun _ ↦ x_mem) fun τ ne near ↦ ⟨τ x, covers τ ne near, rfl⟩
  have b_le : b w ≤ w.ord c := by
    simp only [b, ord_eq]
    exact mod_cast w.ramificationIdx_mul_differentExponent_le
  exact ⟨c, s, b_le, subset, prod_le⟩

end SerreUniformityTheory.SmallImagePoint
