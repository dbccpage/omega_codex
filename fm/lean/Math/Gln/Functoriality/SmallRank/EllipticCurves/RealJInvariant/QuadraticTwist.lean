import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.TwistAndSplitting
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModels
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.FrobeniusFixedPoints
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.FromSplitPrimes
section
open WeierstrassCurve
noncomputable section
namespace TotallyRealModularity.QuadraticTwistPoints

theorem tw_delta {R : Type} [CommRing R] (A B δ : R) : (tw A B δ).Δ = δ ^ 6 * (tw A B 1).Δ := by
  simp only [tw, Δ, b₂, b₄, b₆, b₈]
  ring

theorem tw_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A B δ : R) :
    (tw A B δ).map f = tw (f A) (f B) (f δ) := by
  ext <;> simp [tw]

theorem exists_twist_parameter_of_j_eq {K : Type} [Field K] [CharZero K] (a b J : K) (h0 : J ≠ 0) (h1 : J ≠ 1728) (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (hJ : J = 6912 * a ^ 3 / (4 * a ^ 3 + 27 * b ^ 2)) : ∃ δ : K, δ ≠ 0 ∧
      3 * J * (1728 - J) * δ ^ 2 = a ∧ 2 * J * (1728 - J) ^ 2 * δ ^ 3 = b := by
  have ht : 1728 - J ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have e1 : J * (4 * a ^ 3 + 27 * b ^ 2) = 6912 * a ^ 3 := by rw [hJ, div_mul_cancel₀ _ hD]
  have ha : a ≠ 0 := by
    rintro rfl
    exact h0 ((mul_eq_zero.mp (e1.trans (by ring))).resolve_right hD)
  have e2 : (1728 - J) * (4 * a ^ 3 + 27 * b ^ 2) = 46656 * b ^ 2 := by linear_combination -e1
  have hb : b ≠ 0 := by
    rintro rfl
    have : (1728 - J) * (4 * a ^ 3 + 27 * 0 ^ 2) = 0 := by simpa using e2
    exact (mul_ne_zero ht hD) this
  have key : 27 * J * b ^ 2 = 4 * (1728 - J) * a ^ 3 := by
    have : (1728 : K) * (27 * J * b ^ 2 - 4 * (1728 - J) * a ^ 3) = 0 := by
      linear_combination (1728 - J) * e1 - J * e2
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by norm_num))
  set t := 1728 - J
  have hM : 2 * a * t ≠ 0 := by simp [ha, ht]
  set δ := 3 * b / (2 * a * t) with hδd
  have hδ : δ * (2 * a * t) = 3 * b := div_mul_cancel₀ _ hM
  refine ⟨δ, div_ne_zero (by simpa using hb) hM, ?_, ?_⟩
  · refine mul_right_cancel₀ (pow_ne_zero 2 hM) ?_
    linear_combination 3 * J * t * (δ * (2 * a * t) + 3 * b) * hδ + t * key
  · refine mul_right_cancel₀ (pow_ne_zero 3 hM) ?_
    linear_combination 2 * J * t ^ 2 * ((δ * (2 * a * t)) ^ 2 + δ * (2 * a * t) * 3 * b + 9 * b ^ 2) * hδ + 2 * b * t ^ 2 * key

theorem baseChange_variableChange_smul {F L : Type} [Field F] [Field L] [Algebra F L] (C : VariableChange F) (W : WeierstrassCurve F) :
    (C • W).baseChange L = C.baseChange L • W.baseChange L :=
  by simp only [WeierstrassCurve.baseChange, VariableChange.baseChange, map_variableChange]

theorem tw1_holds : QuadraticTwistDescent := by
  intro k K _ _ _ i W _ j hj h0 h1
  have hk : CharZero k := RingHom.charZero i
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  let _ : Invertible (3 : K) := invertibleOfNonzero three_ne_zero
  let C₀ := W.toShortNF
  have hs : (C₀ • W).IsShortNF := W.toShortNF_spec
  have hj' := j_of_isShortNF (C₀ • W)
  rw [variableChange_j] at hj'
  have hΔ := (C₀ • W).Δ'.ne_zero
  rw [coe_Δ', Δ_of_isShortNF] at hΔ
  have hD := right_ne_zero_of_mul hΔ
  obtain ⟨δ, d0, e1, e2⟩ := exists_twist_parameter_of_j_eq _ _ _ h0 h1 hD hj'
  have j0 : j ≠ 0 := by
    rintro rfl
    exact h0 (by rw [hj, map_zero])
  have j1 : 1728 - j ≠ 0 := by
    intro e
    apply h1
    rw [hj]
    have : i (1728 - j) = 0 := by rw [e, map_zero]
    rw [map_sub, map_ofNat] at this
    exact (sub_eq_zero.mp this).symm
  refine ⟨3 * j * (1728 - j), 2 * j * (1728 - j) ^ 2, δ, C₀, d0, ?_, ?_⟩
  · have : (tw (3 * j * (1728 - j)) (2 * j * (1728 - j) ^ 2) 1).Δ = -2985984 * j ^ 2 * (1728 - j) ^ 3 := by
      simp only [tw, Δ, b₂, b₄, b₆, b₈]
      ring
    rw [this]
    simp [j0, j1]
  · have hs1 := hs.a₁
    have hs2 := hs.a₂
    have hs3 := hs.a₃
    ext
    · simpa [tw] using hs1
    · simpa [tw] using hs2
    · simpa [tw] using hs3
    · simp only [tw, map_mul, map_sub, map_pow, map_ofNat]
      rw [← hj, e1]
    · simp only [tw, map_mul, map_sub, map_pow, map_ofNat]
      rw [← hj, e2]

theorem goodM_variableChange_smul_iff (K : CharactersWithLocalConditions.Fld) [NumberField K] (W : WeierstrassCurve K) (C : VariableChange K) (v) (b) :
    GoodM (C • W) v b ↔ GoodM W v b := by
  have key : ∀ (W : WeierstrassCurve K) (C : VariableChange K) b, GoodM W v b → GoodM (C • W) v b := by
    rintro W C b ⟨V, D, hV, h, hb⟩
    refine ⟨V, D * (C.baseChange (v.adicCompletion K))⁻¹, hV, ?_, hb⟩
    rw [baseChange_variableChange_smul, mul_smul, inv_smul_smul, h]
  refine ⟨fun h => ?_, key W C b⟩
  simpa using key _ C⁻¹ b h

end TotallyRealModularity.QuadraticTwistPoints
end
end
section
open WeierstrassCurve NumberField IsDedekindDomain CharactersWithLocalConditions
noncomputable section
namespace TotallyRealModularity.QuadraticTwistPoints

lemma char_ne_two {κ : Type} [Field κ] (h2 : (2 : κ) ≠ 0) : ringChar κ ≠ 2 := fun h => h2 (by
  have h0 := ringChar.Nat.cast_ringChar (R := κ)
  rw [h] at h0
  exact_mod_cast h0)

theorem card_twist {κ : Type} [Field κ] [Fintype κ] [DecidableEq κ] (a b d : κ) (h2 : (2 : κ) ≠ 0) (hd : d ≠ 0)
    (hΔ : (tw a b 1).Δ ≠ 0) :
    (Fintype.card κ + 1 - Nat.card (tw a b d).toAffine.Point : ℤ) =
      quadraticChar κ d * (Fintype.card κ + 1 - Nat.card (tw a b 1).toAffine.Point) := by
  have hΔd : (⟨0, 0, 0, a * d ^ 2, b * d ^ 3⟩ : WeierstrassCurve κ).Δ ≠ 0 := by
    have := tw_delta a b d
    simp only [tw] at this hΔ
    rw [this]
    exact mul_ne_zero (pow_ne_zero _ hd) hΔ
  have hΔ1 : (⟨0, 0, 0, a * 1 ^ 2, b * 1 ^ 3⟩ : WeierstrassCurve κ).Δ ≠ 0 := hΔ
  have c1 : (Nat.card (tw a b d).toAffine.Point : ℤ) = _ := card_pts 0 (a * d ^ 2) (b * d ^ 3) h2 hΔd
  have c2 : (Nat.card (tw a b 1).toAffine.Point : ℤ) = _ := card_pts 0 (a * 1 ^ 2) (b * 1 ^ 3) h2 hΔ1
  rw [c1, c2]
  have hs : ∑ x : κ, quadraticChar κ (x ^ 3 + 0 * x ^ 2 + a * d ^ 2 * x + b * d ^ 3) =
      quadraticChar κ d * ∑ x : κ, quadraticChar κ (x ^ 3 + 0 * x ^ 2 + a * 1 ^ 2 * x + b * 1 ^ 3) := by
    rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft₀ d hd)]
    refine Finset.sum_congr rfl fun x _ => ?_
    have e : (d * x) ^ 3 + 0 * (d * x) ^ 2 + a * d ^ 2 * (d * x) + b * d ^ 3 =
        d ^ 2 * (d * (x ^ 3 + 0 * x ^ 2 + a * 1 ^ 2 * x + b * 1 ^ 3)) := by ring
    rw [show (Equiv.mulLeft₀ d hd) x = d * x from rfl, e, map_mul, map_mul, quadraticChar_sq_one' hd, one_mul]
  rw [hs]
  ring

theorem frob_sign {K : Fld} [NumberField K] {P : Ideal Zb} [hP : P.IsPrime] {φ : G} (hφ : IsFrob K P φ)
    {κ : Type} [Field κ] [Fintype κ] [DecidableEq κ] (f : 𝓞 K →+* κ) (hf : ∀ a, f a = 0 ↔ a ∈ P.under (𝓞 K))
    (hc : Fintype.card κ = Nat.card (𝓞 K ⧸ P.under (𝓞 K))) (h2 : (2 : κ) ≠ 0) (x : 𝓞 K) (hx : f x ≠ 0)
    (y : Zb) (hy : y ^ 2 = algebraMap (𝓞 K) Zb x) : φ • y = y ↔ quadraticChar κ (f x) = 1 := by
  have hch := char_ne_two h2
  obtain ⟨m, hm⟩ := Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two hch)
  have hm2 : Fintype.card κ / 2 = m := by omega
  have eul := quadraticChar_eq_pow_of_char_ne_two' hch (f x)
  rw [hm2] at eul
  have hu : ∀ a, a ∈ P.under (𝓞 K) ↔ algebraMap (𝓞 K) Zb a ∈ P := fun a => Iff.rfl
  have fr := hφ.2 y
  have hN : y ^ Nat.card (𝓞 K ⧸ P.under (𝓞 K)) = y * algebraMap (𝓞 K) Zb x ^ m := by
    rw [← hc, hm, ← hy]; ring
  rw [hN] at fr
  have h2P : (2 : Zb) ∉ P := fun h => h2 (by
    have : f 2 = 0 := (hf 2).2 ((hu 2).2 (by rw [map_ofNat]; exact h))
    rwa [map_ofNat] at this)
  have hyP : y ∉ P := fun h => hx ((hf x).2 ((hu x).2 (hy ▸ P.pow_mem_of_mem h 2 two_pos)))
  have hsq : (φ • y - y) * (φ • y + y) = 0 := by
    have : (φ • y) ^ 2 = y ^ 2 := by rw [← smul_pow', hy, smul_alg hφ.1]
    linear_combination this
  have h1 : quadraticChar κ (f x) = 1 → φ • y - y ∈ P := fun h => by
    have : f (x ^ m - 1) = 0 := by rw [map_sub, map_pow, ← eul, h]; simp
    have e := (hu _).1 ((hf _).1 this)
    rw [map_sub, map_pow, map_one] at e
    have : φ • y - y = (φ • y - y * algebraMap (𝓞 K) Zb x ^ m) + y * (algebraMap (𝓞 K) Zb x ^ m - 1) := by ring
    rw [this]
    exact P.add_mem fr (P.mul_mem_left _ e)
  have h1' : quadraticChar κ (f x) = -1 → φ • y + y ∈ P := fun h => by
    have : f (x ^ m + 1) = 0 := by rw [map_add, map_pow, ← eul, h]; simp
    have e := (hu _).1 ((hf _).1 this)
    rw [map_add, map_pow, map_one] at e
    have : φ • y + y = (φ • y - y * algebraMap (𝓞 K) Zb x ^ m) + y * (algebraMap (𝓞 K) Zb x ^ m + 1) := by ring
    rw [this]
    exact P.add_mem fr (P.mul_mem_left _ e)
  have bad : (2 : Zb) * y ∉ P := fun h => (hP.mem_or_mem h).elim h2P hyP
  constructor
  · intro e
    rcases quadraticChar_dichotomy hx with h | h
    · exact h
    · exact absurd (by simpa [e, two_mul] using h1' h) bad
  · intro h
    rcases mul_eq_zero.mp hsq with e | e
    · exact sub_eq_zero.mp e
    · have e' : φ • y = -y := eq_neg_of_add_eq_zero_left e
      have := h1 h
      rw [e'] at this
      exact absurd (by rw [show (2 : Zb) * y = -(-y - y) by ring]; exact P.neg_mem this) bad

end TotallyRealModularity.QuadraticTwistPoints
end
end
section
open WeierstrassCurve NumberField IsDedekindDomain CharactersWithLocalConditions IsLocalRing
noncomputable section
namespace TotallyRealModularity.QuadraticTwistPoints
section
variable {K : Fld} [NumberField K] (v : Pl K)

def res : 𝓞 K →+* ResidueField (v.adicCompletionIntegers K) := (residue _).comp (algebraMap _ _)

lemma res_ker (a : 𝓞 K) : res v a = 0 ↔ a ∈ v.asIdeal := by
  rw [res, RingHom.comp_apply, AutomorphyLiftingStatement.nonunit_iff, ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := K),
    ← HeightOneSpectrum.valuedAdicCompletion_eq_valuation]
  rfl

lemma intl (x : K) (h : v.valuation K x ≤ 1) : algebraMap K (v.adicCompletion K) x ∈ v.adicCompletionIntegers K := by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers]
  exact (GoodModelsOverDVR.val_coe v x).trans_le h

lemma unit_of (x : K) (h0 : x ≠ 0) (h1 : v.valuation K x ≤ 1) (h2 : v.valuation K x⁻¹ ≤ 1) :
    IsUnit (⟨_, intl v x h1⟩ : v.adicCompletionIntegers K) := by
  refine isUnit_iff_exists_inv.mpr ⟨⟨_, intl v _ h2⟩, Subtype.ext ?_⟩
  show algebraMap K (v.adicCompletion K) x * algebraMap K (v.adicCompletion K) x⁻¹ = 1
  rw [← map_mul, mul_inv_cancel₀ h0, map_one]

lemma baseChange_twist_adicCompletion_eq (a b d : v.adicCompletionIntegers K) (A B δ : K) (ha : (a : v.adicCompletion K) = algebraMap K _ A)
    (hb : (b : v.adicCompletion K) = algebraMap K _ B) (hd : (d : v.adicCompletion K) = algebraMap K _ δ) :
    (tw a b d).baseChange (v.adicCompletion K) = (tw A B δ).baseChange (v.adicCompletion K) := by
  simp only [WeierstrassCurve.baseChange, tw_map]
  rw [← ha, ← hb, ← hd]
  rfl

lemma card_q [Fintype (ResidueField (v.adicCompletionIntegers K))] :
    (q v : ℤ) = Fintype.card (ResidueField (v.adicCompletionIntegers K)) := by
  rw [← Nat.card_eq_fintype_card, AutomorphyLiftingStatement.card_res]
  rfl

lemma res_two (h2' : v.valuation K (2 : K)⁻¹ ≤ 1) : (2 : ResidueField (v.adicCompletionIntegers K)) ≠ 0 := by
  rw [← map_ofNat (res v) 2, Ne, res_ker, ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := K)]
  intro hl0
  have hl : v.valuation K (2 : K) < 1 := by
    convert hl0 using 2
    first | exact (map_ofNat _ 2).symm | simp | rfl
  have : (1 : WithZero (Multiplicative ℤ)) ≤ v.valuation K (2 : K) := calc
    (1 : WithZero (Multiplicative ℤ)) = v.valuation K (2 * 2⁻¹) := by rw [mul_inv_cancel₀ two_ne_zero, map_one]
    _ = v.valuation K 2 * v.valuation K 2⁻¹ := map_mul _ _ _
    _ ≤ v.valuation K 2 := by
      first | exact mul_le_of_le_one_right' h2' | exact mul_le_of_le_one_right₀ h2' | (nth_rw 2 [← mul_one (v.valuation K 2)]; gcongr)
  exact absurd (this.trans_lt hl) (lt_irrefl _)

theorem loc_tw [Fintype (ResidueField (v.adicCompletionIntegers K))] [DecidableEq (ResidueField (v.adicCompletionIntegers K))]
    (A B δ : K) (hδ0 : δ ≠ 0) (hΔ0 : (tw A B 1).Δ ≠ 0) (hA : v.valuation K A ≤ 1) (hB : v.valuation K B ≤ 1)
    (hd : v.valuation K δ ≤ 1) (hd' : v.valuation K δ⁻¹ ≤ 1) (hD : v.valuation K (tw A B 1).Δ ≤ 1)
    (hD' : v.valuation K (tw A B 1).Δ⁻¹ ≤ 1) (h2' : v.valuation K (2 : K)⁻¹ ≤ 1)
    (b : ℤ) (hb : GoodM (tw A B 1) v b) :
    GoodM (tw A B δ) v (quadraticChar _ (residue (v.adicCompletionIntegers K) ⟨_, intl v δ hd⟩) * b) := by
  set a : v.adicCompletionIntegers K := ⟨_, intl v A hA⟩
  set b' : v.adicCompletionIntegers K := ⟨_, intl v B hB⟩
  set d : v.adicCompletionIntegers K := ⟨_, intl v δ hd⟩
  have e1 := baseChange_twist_adicCompletion_eq v a b' 1 A B 1 rfl rfl (by simp)
  have e2 := baseChange_twist_adicCompletion_eq v a b' d A B δ rfl rfl rfl
  have hΔ : (tw a b' 1).Δ = ⟨_, intl v _ hD⟩ := by
    apply Subtype.ext
    have := congrArg WeierstrassCurve.Δ e1
    simp only [WeierstrassCurve.baseChange, map_Δ] at this
    exact this
  have hV1 : IsUnit (tw a b' 1).Δ := hΔ ▸ unit_of v _ hΔ0 hD hD'
  have hdu : IsUnit d := unit_of v δ hδ0 hd hd'
  have hV2 : IsUnit (tw a b' d).Δ := by rw [tw_delta]; exact (hdu.pow 6).mul hV1
  obtain ⟨V, C, hV, h, rfl⟩ := hb
  have hc := GoodModelsOverDVR.card_red (R := v.adicCompletionIntegers K) (K := v.adicCompletion K) (tw a b' 1) V hV1 hV C (by rw [e1]; exact h)
  refine ⟨tw a b' d, 1, hV2, by rw [one_smul, e2], ?_⟩
  rw [← hc, card_q, tw_map, tw_map, map_one]
  have k2 := res_two v h2'
  have kd : residue (v.adicCompletionIntegers K) d ≠ 0 := by
    rw [Ne, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, not_not]; exact hdu
  have kD : (tw (residue _ a) (residue _ b') 1).Δ ≠ 0 := by
    have : (tw (residue (v.adicCompletionIntegers K) a) (residue _ b') 1).Δ = residue _ (tw a b' 1).Δ := by
      rw [← map_one (residue (v.adicCompletionIntegers K)), ← tw_map, map_Δ]
    rw [this, Ne, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, not_not]; exact hV1
  exact (card_twist _ _ _ k2 kd kD).symm

end

open scoped Classical in
theorem goodM_quadratic_twist (K : Fld) [NumberField K] : ∀ (A B δ : K) (y : Qb), δ ≠ 0 → (tw A B 1).Δ ≠ 0 → y ^ 2 = δ →
    ∃ S : Finset ℕ, ∀ P hP, AutomorphyLiftingStatement.Off S P → ∀ φ, IsFrob K P φ →
      ∀ b, GoodM (tw A B 1) (pl K P hP) b → GoodM (tw A B δ) (pl K P hP) (if φ y = y then b else -b) := by
  intro A B δ y hδ hΔ hy
  obtain ⟨r, s, hs, hrs⟩ := IsFractionRing.div_surjective (A := 𝓞 K) δ
  set sK := algebraMap (𝓞 K) K s
  have hs0 : sK ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr (nonZeroDivisors.ne_zero hs)
  have ev : ∀ᶠ v : Pl K in Filter.cofinite, v.valuation K A ≤ 1 ∧ v.valuation K B ≤ 1 ∧ v.valuation K δ ≤ 1 ∧
      v.valuation K δ⁻¹ ≤ 1 ∧ v.valuation K (tw A B 1).Δ ≤ 1 ∧ v.valuation K (tw A B 1).Δ⁻¹ ≤ 1 ∧
      v.valuation K (2 : K)⁻¹ ≤ 1 ∧ v.valuation K sK ≤ 1 ∧ v.valuation K sK⁻¹ ≤ 1 := by
    filter_upwards [GoodModelsOverDVR.ev_le_one A, GoodModelsOverDVR.ev_le_one B, GoodModelsOverDVR.ev_le_one δ, GoodModelsOverDVR.ev_le_one δ⁻¹, GoodModelsOverDVR.ev_le_one (tw A B 1).Δ,
      GoodModelsOverDVR.ev_le_one (tw A B 1).Δ⁻¹, GoodModelsOverDVR.ev_le_one (2 : K)⁻¹, GoodModelsOverDVR.ev_le_one sK, GoodModelsOverDVR.ev_le_one sK⁻¹] with v h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  obtain ⟨S, hS⟩ := UnitarySimilitudeShimura.FromSplitPrimes.off_of_finite (k := K) (Filter.eventually_cofinite.1 ev)
  refine ⟨S, fun P hP o φ hφ b hb => ?_⟩
  obtain ⟨hA, hB, hd, hd', hD, hD', h2', hs1, hs1'⟩ := not_not.1 (hS P hP o)
  set v := pl K P hP
  have : P.IsPrime := hP.isPrime
  have : Finite (ResidueField (v.adicCompletionIntegers K)) :=
    Nat.finite_of_card_ne_zero (by rw [AutomorphyLiftingStatement.card_res, Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)
  let _ := Fintype.ofFinite (ResidueField (v.adicCompletionIntegers K))
  have key := loc_tw v A B δ hδ hΔ hA hB hd hd' hD hD' h2' b hb
  set d : v.adicCompletionIntegers K := ⟨_, intl v δ hd⟩
  have kd : residue (v.adicCompletionIntegers K) d ≠ 0 := by
    rw [Ne, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, not_not]; exact unit_of v δ hδ hd hd'
  have ks : res v s ≠ 0 := by
    have : res v s = residue (v.adicCompletionIntegers K) ⟨_, intl v sK hs1⟩ := rfl
    rw [this, Ne, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, not_not]; exact unit_of v sK hs0 hs1 hs1'
  have hxK : algebraMap (𝓞 K) K (s * r) = sK ^ 2 * δ := by
    rw [← hrs, map_mul]; field_simp; ring
  have hx : res v (s * r) = res v s ^ 2 * residue (v.adicCompletionIntegers K) d := by
    have : algebraMap (𝓞 K) (v.adicCompletionIntegers K) (s * r) = algebraMap (𝓞 K) (v.adicCompletionIntegers K) s ^ 2 * d := by
      apply Subtype.ext
      show algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K (s * r)) =
        algebraMap K (v.adicCompletion K) sK ^ 2 * algebraMap K (v.adicCompletion K) δ
      rw [hxK, map_mul, map_pow]
    show residue _ (algebraMap _ _ (s * r)) = residue _ (algebraMap _ _ s) ^ 2 * _
    rw [this, map_mul, map_pow]
  have hx0 : res v (s * r) ≠ 0 := by rw [hx]; exact mul_ne_zero (pow_ne_zero _ ks) kd
  have hχ : quadraticChar _ (res v (s * r)) = quadraticChar _ (residue (v.adicCompletionIntegers K) d) := by
    rw [hx, map_mul, map_pow, quadraticChar_sq_one ks, one_mul]
  set yv : Qb := ((sK : K) : Qb) * y
  have hyv : yv ^ 2 = (((algebraMap (𝓞 K) K (s * r) : K)) : Qb) := by
    rw [hxK]; simp only [yv, mul_pow, hy]; push_cast; ring
  have hint : IsIntegral ℤ yv := by
    refine IsIntegral.of_pow two_pos ?_
    rw [hyv]
    exact (algebraMap (𝓞 K) Zb (s * r)).2
  set y' : Zb := ⟨yv, hint⟩
  have hy' : y' ^ 2 = algebraMap (𝓞 K) Zb (s * r) := by
    apply RingOfIntegers.ext
    rw [coe_alg]
    exact hyv
  have hu : ∀ a, res v a = 0 ↔ a ∈ P.under (𝓞 K) := fun a => by
    rw [res_ker, show v.asIdeal = P.under (𝓞 K) from (PolarisedDeformation.pt K P hP).ov.symm]
  have hc : Fintype.card (ResidueField (v.adicCompletionIntegers K)) = Nat.card (𝓞 K ⧸ P.under (𝓞 K)) := by
    rw [← Nat.card_eq_fintype_card, AutomorphyLiftingStatement.card_res, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    rw [show v.asIdeal = P.under (𝓞 K) from (PolarisedDeformation.pt K P hP).ov.symm]
  have fs := frob_sign hφ (res v) hu hc (res_two v h2') (s * r) hx0 y' hy'
  have hsQ : ((sK : K) : Qb) ≠ 0 := by simpa using hs0
  have hfix : φ ((sK : K) : Qb) = ((sK : K) : Qb) := mem_Gal.1 hφ.1 _ (sK : K).2
  have e3 : φ • y' = y' ↔ φ y = y := by
    constructor
    · intro h
      have := congrArg (fun z : Zb => (z : Qb)) h
      simp only [coe_smul] at this
      change φ (((sK : K) : Qb) * y) = ((sK : K) : Qb) * y at this
      rw [map_mul, hfix] at this
      exact mul_left_cancel₀ hsQ this
    · intro h
      apply RingOfIntegers.ext
      rw [coe_smul]
      change φ (((sK : K) : Qb) * y) = ((sK : K) : Qb) * y
      rw [map_mul, hfix, h]
  rw [hχ, e3] at fs
  have hsgn : (quadraticChar _ (residue (v.adicCompletionIntegers K) d) : ℤ) = if φ y = y then 1 else -1 := by
    split_ifs with h
    · exact fs.1 h
    · exact (quadraticChar_dichotomy kd).resolve_left (fun e => h (fs.2 e))
  convert key using 1
  rw [hsgn]
  split_ifs <;> ring

end TotallyRealModularity.QuadraticTwistPoints
end
end
section
noncomputable section
namespace TotallyRealModularity

theorem tw1 : QuadraticTwistDescent := QuadraticTwistPoints.tw1_holds

theorem tw2 : QuadraticTwistAlmostAllPlaces := fun K _ => ⟨QuadraticTwistPoints.goodM_variableChange_smul_iff K, QuadraticTwistPoints.goodM_quadratic_twist K⟩

end TotallyRealModularity

end
end
