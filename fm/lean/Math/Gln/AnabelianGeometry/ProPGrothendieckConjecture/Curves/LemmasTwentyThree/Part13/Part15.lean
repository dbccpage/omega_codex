import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part20

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {x y : F} {W V V' : ValuationSubring F}
variable (v D L x W) in
def hasExpansionAtSpecialFibrePoint : Prop := ∃ (A : Subring F) (s : A) (φ : A →+* PowerSeries (Qb p)), (A : Set F) = ModelLocalRing L x W ∧ IsParameterAt L W s ∧ φ s = PowerSeries.X ∧
  (∀ a : A, (∀ c, a.1 = algebraMap _ _ c → φ a = PowerSeries.C c) ∧ IsGreatest (Set.range fun n => ‖PowerSeries.coeff n (φ a)‖) (v a) ∧ FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range fun n => PowerSeries.coeff n (φ a))) ∧
    ∃ a' : A, a' * D s = D a ∧ φ a' = PowerSeries.derivative (R := _) (φ a)) ∧ (∀ c : Qb p, ‖c‖ < 1 → ∃ V, PlaceLiesInResidueDisc L x W V ∧ V.valuation (s - algebraMap _ _ c) < 1) ∧
  ∀ V (c : Qb p), PlaceLiesInResidueDisc L x W V → V.valuation (s - algebraMap _ _ c) < 1 → IsParameterAt L V (s - algebraMap _ _ c) ∧ ∀ a : A, ∃ b, HasSum (fun n => PowerSeries.coeff n (φ a) * c ^ n) b ∧ V.valuation (a - algebraMap _ _ b) < 1 ∧
    (a.1 - algebraMap _ _ b) / (s.1 - algebraMap _ _ c) ∈ A
theorem d0_sz {A : Subring F} (hA : (A : Set F) = ModelLocalRing L x W) (V) : CurveTowers.T.L.PlaceLiesInLocalDisc p ⟨W, A⟩ V ↔ PlaceLiesInResidueDisc L x W V :=
  ⟨fun h => ⟨h.1, fun a m => h.2 a (hA.ge m)⟩, fun h => ⟨h.1, fun a m => h.2 a (hA.le m)⟩⟩
theorem exists_discRing_eq_localRing (H : dsW v D L y W) (e : (chartLocalRing L y W : Set F) = ModelLocalRing L x W) (h : hasExpansionAtSpecialFibrePoint v D L x W) : ∃ (A : Subring F) (s : F), (A : Set F) = ModelLocalRing L x W ∧ IsDiscParameter₂ v D L ⟨W, A⟩ s := by
  obtain ⟨A, s, φ, hA, un, f1, f2, f3, f4⟩ := h
  have mA : ∀ {a}, a ∈ A ↔ a ∈ chartLocalRing L y W := fun {a} => by rw [← SetLike.mem_coe, hA, ← e]; rfl
  have sz := d0_sz (p := p) hA
  have hs : s.1 ∈ chartLocalRing L y W := mA.1 s.2
  have reg : ∀ q ∈ chartLocalRing L y W, v q = 1 → ∀ a, (∀ V, PlaceLiesInResidueDisc L x W V → a ∈ V) → q * a ∈ chartLocalRing L y W → a ∈ chartLocalRing L y W := fun q hq q1 =>
    H.fac hs un (fun q => ∀ a, (∀ V, PlaceLiesInResidueDisc L x W V → a ∈ V) → q * a ∈ chartLocalRing L y W → a ∈ chartLocalRing L y W)
      (fun q hq u a _ m => by simpa [ne_zero_of_valuation_eq_one₂ u] using mul_mem (inv_mem_chartLocalRing hq u) m)
      (fun q hq c c1 ih a ha m => by
        obtain ⟨V, z, hc⟩ := f3 c c1
        obtain ⟨b, -, k1, k2⟩ := (f4 V c z hc).2 ⟨_, mA.2 m⟩
        replace k1 : V.valuation ((s.1 - algebraMap _ F c) * q * a - algebraMap _ F b) < 1 := k1
        replace k2 : ((s.1 - algebraMap _ F c) * q * a - algebraMap _ F b) / (s.1 - algebraMap _ F c) ∈ A := k2
        have qV : q ∈ V := let ⟨_, o, _⟩ := z.2 q (e.le hq); mem_of_valuation_sub_algebraMap_lt_one z.1 o
        have n0 : s.1 - algebraMap _ F c ≠ 0 := fun o => by simpa [o] using H.un1 (H.unc un c1)
        obtain rfl : b = 0 := value_unique_of_Pl z.1 k1 (by rw [map_zero, sub_zero, mul_assoc]; exact valuation_mul_lt_one_of_lt_one_of_mem hc (mul_mem qV (ha V z)))
        refine ih a ha (mA.1 ?_)
        rwa [map_zero, sub_zero, mul_assoc, mul_div_cancel_left₀ _ n0] at k2) hq q1
  refine ⟨A, s, hA, H.pt, un, fun a => ⟨fun m => ⟨mem_field_of_mem_chartLocalRing (mA.1 m), H.v1 (mA.1 m), fun V z => let ⟨_, o, _⟩ := z.2 a m; mem_of_valuation_sub_algebraMap_lt_one z.1 o⟩, fun ⟨m, a1, h⟩ => ?_⟩, fun a m => H.mem_valuationSubring_of_mem_localRing (mA.1 m),
    fun a m => ⟨?_, fun w => (H.nor a m w).imp fun b o => ⟨mA.2 o.1, o.2⟩⟩, s.2, φ, f1, f2, fun c c1 => (f3 c c1).imp fun V o => ⟨(sz V).2 o.1, o.2⟩, fun V c z => f4 V c ((sz V).1 z)⟩
  · obtain ⟨q, dq, hq⟩ := H.den m a1
    exact mA.2 (reg q (H.mem_chartLocalRing_of_mem_polynomialRing (mem_integralPolynomialRing_of_isNormOneDenominator dq)) (H.vD dq) a (fun V z => h V ((sz V).2 z)) (mem_chartLocalRing_of_mem_dsB hq))
  · by_cases a1 : v a ≤ 1
    · obtain ⟨q, dq, hq⟩ := H.den m a1
      exact ⟨q, mA.2 (H.mem_chartLocalRing_of_mem_polynomialRing (mem_integralPolynomialRing_of_isNormOneDenominator dq)), fun o => by simpa [o] using H.vD dq, mA.2 (mul_comm q a ▸ mem_chartLocalRing_of_mem_dsB hq)⟩
    · have a0 : a ≠ 0 := fun o => a1 (by simp [o])
      obtain ⟨q, dq, hq⟩ := H.den (inv_mem m) (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ (not_le.1 a1).le)
      exact ⟨_, mA.2 (mem_chartLocalRing_of_mem_dsB hq), mul_ne_zero (fun o => by simpa [o] using H.vD dq) (inv_ne_zero a0), mA.2 (by rw [mul_left_comm, mul_inv_cancel₀ a0, mul_one]; exact H.mem_chartLocalRing_of_mem_polynomialRing (mem_integralPolynomialRing_of_isNormOneDenominator dq))⟩
section
variable (H : dsW v D L y W) {s : F} (hs : s ∈ chartLocalRing L y W) (hu : IsParameterAt L W s)
include H hs hu
theorem mem_place_iff_of_same_parameter_value (pl : IsPlaceTrivialOnConstants (Qb p) V) (pl' : IsPlaceTrivialOnConstants (Qb p) V') (hV : ∀ a ∈ chartLocalRing L y W, a ∈ V) (hV' : ∀ a ∈ chartLocalRing L y W, a ∈ V') {c : Qb p} (hc : V.valuation (s - algebraMap _ F c) < 1) (hc' : V'.valuation (s - algebraMap _ F c) < 1)
    {a : F} (m : a ∈ L) : a ∈ V ↔ a ∈ V' := by
  have c1 := (H.loc pl hV hs hc).2 hu.2.1
  have n0 : s - algebraMap _ F c ≠ 0 := fun o => by simpa [o] using H.un1 (H.unc hu c1)
  have key : ∀ a ∈ chartLocalRing L y W, v a = 1 → ∃ n : ℕ, ∀ V : ValuationSubring F, IsPlaceTrivialOnConstants (Qb p) V → (∀ a ∈ chartLocalRing L y W, a ∈ V) → V.valuation (s - algebraMap _ F c) < 1 → V.valuation a = V.valuation (s - algebraMap _ F c) ^ n := fun a ha a1 =>
    H.fac hs hu (fun a => ∃ n : ℕ, ∀ V : ValuationSubring F, IsPlaceTrivialOnConstants (Qb p) V → (∀ a ∈ chartLocalRing L y W, a ∈ V) → V.valuation (s - algebraMap _ F c) < 1 → V.valuation a = V.valuation (s - algebraMap _ F c) ^ n)
      (fun a ha e => ⟨0, fun V _ hV _ => by rw [pow_zero, valuation_eq_one_of_mem_chartLocalRing hV ha e]⟩) (fun a _ d _ ⟨n, hn⟩ => by
        by_cases o : d = c
        · exact ⟨n + 1, fun V pl hV hc => by rw [map_mul, o, hn V pl hV hc, pow_succ']⟩
        · refine ⟨n, fun V pl hV hc => ?_⟩
          rcases ((V.valuation_le_one_iff _).2 (sub_mem (hV s hs) (algebraMap_mem_of_Pl pl d))).eq_or_lt with u | u
          · rw [map_mul, u, one_mul, hn V pl hV hc]
          · exact (o (value_unique_of_Pl pl u hc)).elim) ha a1
  by_cases a0 : a = 0
  · simp [a0]
  obtain ⟨d, d0, -, a1⟩ := H.nrm' m a0
  obtain ⟨q, dq, hq⟩ := H.den (L.smul_mem m : d⁻¹ • a ∈ L) a1.le
  obtain ⟨n, hn⟩ := key q (H.mem_chartLocalRing_of_mem_polynomialRing (mem_integralPolynomialRing_of_isNormOneDenominator dq)) (H.vD dq)
  obtain ⟨k, hk⟩ := key _ (mem_chartLocalRing_of_mem_dsB hq) (by rw [map_mul, H.vD dq, a1, one_mul])
  have : ∀ V : ValuationSubring F, IsPlaceTrivialOnConstants (Qb p) V → (∀ a ∈ chartLocalRing L y W, a ∈ V) → V.valuation (s - algebraMap _ F c) < 1 → (a ∈ V ↔ n ≤ k) := fun V pl hV hc => by
    have t0 : 0 < V.valuation (s - algebraMap _ F c) := by simpa [pos_iff_ne_zero] using n0
    have := hk V pl hV hc
    rw [map_mul, hn V pl hV hc, Algebra.smul_def, map_mul, valuation_algebraMap_eq_one_of_Pl pl (inv_ne_zero d0), one_mul] at this
    rw [← V.valuation_le_one_iff, ← pow_le_pow_iff_right_of_lt_one₀ t0 hc, ← this]
    exact (mul_le_iff_le_one_right (pow_pos t0 n)).symm
  rw [this V pl hV hc, this V' pl' hV' hc']
theorem exists_int_residue_logDeriv {a : F} (m : a ∈ L) (a0 : a ≠ 0) : ∃ k : ℤ, W.valuation (D a / a * (s / D s) - k) < 1 := by
  obtain ⟨d0, dv⟩ := H.dv hs hu
  have s0 : s ≠ 0 := fun o => by simpa [o] using H.un1 hu
  have key : ∀ a ∈ chartLocalRing L y W, v a = 1 → ∃ n : ℕ, W.valuation (D a / a * (s / D s) - n) < 1 := fun a ha a1 =>
    H.fac hs hu (fun a => ∃ n : ℕ, W.valuation (D a / a * (s / D s) - n) < 1) (fun a ha e => ⟨0, by
        rw [Nat.cast_zero, sub_zero, show D a / a * (s / D s) = s * ((D s)⁻¹ * D a * a⁻¹) by field_simp]
        exact valuation_mul_lt_one_of_lt_one_of_mem hu.2.1 (H.mem_valuationSubring_of_mem_localRing (mul_mem (dv a ha) (inv_mem_chartLocalRing ha e)))⟩) (fun a ha c c1 ⟨n, hn⟩ => by
        by_cases z : a = 0
        · exact ⟨0, by simp [z]⟩
        have n0 : s - algebraMap _ F c ≠ 0 := fun o => by simpa [o] using H.un1 (H.unc hu c1)
        refine ⟨n + 1, ?_⟩
        rw [show D ((s - algebraMap _ F c) * a) / ((s - algebraMap _ F c) * a) * (s / D s) - ((n + 1 : ℕ) : F) = algebraMap _ F c / (s - algebraMap _ F c) + (D a / a * (s / D s) - n) by
          rw [Derivation.leibniz, map_sub, Derivation.map_algebraMap]; simp only [smul_eq_mul]; push_cast; field_simp; ring]
        exact W.valuation.map_add_lt (valuation_lt_one_of_abv_lt_one H.pt (by rw [map_div₀, H.hc, H.un1 (H.unc hu c1), div_one]; exact c1)) hn) ha a1
  obtain ⟨d, d1, -, a1⟩ := H.nrm' m a0
  obtain ⟨q, dq, hq⟩ := H.den (L.smul_mem m : d⁻¹ • a ∈ L) a1.le
  have q0 : q ≠ 0 := fun o => by simpa [o] using H.vD dq
  obtain ⟨n, hn⟩ := key q (H.mem_chartLocalRing_of_mem_polynomialRing (mem_integralPolynomialRing_of_isNormOneDenominator dq)) (H.vD dq)
  obtain ⟨k, hk⟩ := key _ (mem_chartLocalRing_of_mem_dsB hq) (by rw [map_mul, H.vD dq, a1, one_mul])
  refine ⟨k - n, ?_⟩
  have := W.valuation.map_sub_lt hk hn
  convert this using 2
  rw [Derivation.leibniz, Derivation.map_smul]; simp only [smul_eq_mul, Algebra.smul_def, Int.cast_sub, Int.cast_natCast]
  have : algebraMap (Qb p) F d⁻¹ ≠ 0 := by simpa using d1
  generalize algebraMap (Qb p) F d⁻¹ = e at this ⊢
  field_simp; ring
end
end ProPGrothendieck.CurveTowers.W
