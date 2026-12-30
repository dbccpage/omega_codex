import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.ChordDivisor.Statement
import Gln.AnabelianGeometry.Foundations.RigidGeometry.ChordDivisor.NonconstantLift
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.RegularFunctions
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section U2MC2
variable {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ F B : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F]
  [Algebra Ω F] [NormedField B] [Algebra κ B] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {Y : TiltedEllipticCover E B}
  {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} {X : ModelInDiscsAtInfinity M τ S.C}

theorem coeff_expansion_ta_mul (j : Fin (r + 1)) (w : F) (n : ℤ) :
    S.C.co (X.ex (X.ta j * w)) j n = S.C.co (X.ex w) j (n - 1) := by
  have hco : S.C.co (X.ex (X.ta j)) j = Pi.single 1 1 := (X.pl.2.2.2.2 j).2.2.2
  have hm := S.C.mu (X.ex (X.ta j)) (X.ex w) j n
  rw [hco, ← map_mul] at hm
  refine hm.unique ?_
  convert hasSum_single (f := fun i : ℤ => (Pi.single (1 : ℤ) (1 : ℂ_[l]) : ℤ → ℂ_[l]) i * S.C.co (X.ex w) j (n - i)) 1
    (fun i hi => by simp [Pi.single_eq_of_ne hi]) using 1
  simp

theorem coeff_expansion_ta_pow_mul (j : Fin (r + 1)) (m : ℕ) (w : F) (n : ℤ) :
    S.C.co (X.ex (X.ta j ^ m * w)) j n = S.C.co (X.ex w) j (n - m) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, coeff_expansion_ta_mul, ih]
    rw [show n - 1 - (m : ℤ) = n - ((m + 1 : ℕ) : ℤ) by push_cast; ring]

theorem coeff_ex_ta_pow (j : Fin (r + 1)) (m : ℕ) (n : ℤ) :
    S.C.co (X.ex (X.ta j ^ m)) j n = if n = m then 1 else 0 := by
  have := coeff_expansion_ta_pow_mul (X := X) j m 1 n
  rw [mul_one] at this
  rw [this, map_one]
  have h1 : S.C.co (1 : S.K) j (n - m) = if n - m = 0 then 1 else 0 := by simpa using S.C.cs 1 j (n - m)
  rw [h1]
  by_cases h : n = m
  · simp [h]
  · rw [if_neg (by omega), if_neg h]

theorem coeff_const_mul_tiltCover {r' : ℕ} {O S' K' : Type} [NormedCommRing O] [NormedCommRing S'] [NormedCommRing K'] {D' : PolarGapData r' O}
    (C : PolarGapLaurentChart D' S' K') (c : S') (w : K') (j : Fin (r' + 1)) (n : ℤ) : C.co (C.c c * w) j n = c * C.co w j n := by
  have hm := C.mu (C.c c) w j n
  refine hm.unique ?_
  convert hasSum_single (f := fun i : ℤ => C.co (C.c c) j i * C.co w j (n - i)) 0
    (fun i hi => by rw [C.cs, if_neg hi, zero_mul]) using 1
  rw [C.cs, if_pos rfl, sub_zero]

def IsDiscSeriesMap₂ (U : TiltedModelCover X Y) (j : Fin (r + 1)) (s : U.L (X.w j).1 → PowerSeries B) : Prop :=
    (∀ x ∈ DiscRegularFunctions X j, s (algebraMap _ _ (M.red (X.w j).1 x)) = DiscPowerSeries X U.rd j x) ∧
    (1 : U.L (X.w j).1) ∈ DiscRegularSpan X B U.L j ∧
    (∀ h ∈ DiscRegularSpan X B U.L j, ∀ h' ∈ DiscRegularSpan X B U.L j, h * h' ∈ DiscRegularSpan X B U.L j ∧ s (h + h') = s h + s h' ∧ s (h * h') = s h * s h') ∧
    (∀ (c : B), ∀ h ∈ DiscRegularSpan X B U.L j, s (c • h) = c • s h) ∧ s 1 = 1 ∧
    (∀ h ∈ DiscRegularSpan X B U.L j, ∃ C : ℝ, ∀ n, ‖PowerSeries.coeff n (s h)‖ ≤ C) ∧
    (∀ h ∈ DiscRegularSpan X B U.L j, ∀ z : B, ‖z‖ < 1 → Val (U.Q j z) h (∑' n : ℕ, PowerSeries.coeff n (s h) * z ^ n)) ∧
    (∀ h ∈ DiscRegularSpan X B U.L j, s h = 0 → h = 0) ∧
    (∀ z : B, ‖z‖ < 1 → IsUnif (U.Q j z) (algebraMap _ _ (M.red (X.w j).1 (X.ta j)) - algebraMap B _ z)) ∧
    ∀ h ∈ DiscRegularSpan X B U.L j, ∀ z : B, ‖z‖ < 1 → ∀ (n : ℕ) (g : ℕ → B), (∃ C : ℝ, ∀ m, ‖g m‖ ≤ C) →
      s h = (PowerSeries.X - algebraMap B (PowerSeries B) z) ^ n * PowerSeries.mk g →
      (U.Q j z).1.valuation h ≤ (U.Q j z).1.valuation (algebraMap _ _ (M.red (X.w j).1 (X.ta j)) - algebraMap B _ z) ^ n

theorem exists_isDiscSeriesMap (U : TiltedModelCover X Y) (j : Fin (r + 1)) (h : LocalSeriesClauses X B U.L U.rd U.Q j) :
    ∃ s, IsDiscSeriesMap₂ U j s := h

theorem ta_pow_mul_mem_discRegularFunctions (j : Fin (r + 1)) (m : ℕ) {w : F} (hw : w ∈ M.V (X.w j).1)
    (hn : ∀ n : ℤ, n < -(m : ℤ) → ‖S.C.co (X.ex w) j n‖ < 1) : X.ta j ^ m * w ∈ DiscRegularFunctions X j := by
  have hta : X.ta j ∈ M.V (X.w j).1 := mem_part_ring_of_integralOverChart_inv _ _ (X.pl.2.2.2.2 j).2.1
  refine ⟨(M.V (X.w j).1).mul_mem _ _ ((M.V (X.w j).1).pow_mem hta m) hw, fun n hn0 => ?_⟩
  rw [coeff_expansion_ta_pow_mul]
  exact hn _ (by omega)

theorem ta_pow_mem_discRegularFunctions (j : Fin (r + 1)) (m : ℕ) : X.ta j ^ m ∈ DiscRegularFunctions X j := by
  have := ta_pow_mul_mem_discRegularFunctions (X := X) j m (w := 1) (M.V (X.w j).1).one_mem (fun n hn => by
    rw [map_one]; have h1 : S.C.co (1 : S.K) j n = if n = 0 then 1 else 0 := by simpa using S.C.cs 1 j n
    rw [h1, if_neg (by omega)]; simp)
  rwa [mul_one] at this

theorem norm_lt_one_of_norm_sub_lt_one {c c' : ℂ_[l]} (hd : ‖c - c'‖ < 1) (h : ‖c‖ < 1) : ‖c'‖ < 1 := by
  have : c' = c + -(c - c') := by ring
  rw [this]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h (by rwa [norm_neg]))

theorem norm_eq_one_of_close_to_unit {c c' : ℂ_[l]} (hd : ‖c - c'‖ < 1) (h : ‖c‖ = 1) : ‖c'‖ = 1 := by
  have : c' = c + -(c - c') := by ring
  rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg, h]; exact hd.ne'), h, norm_neg]
  exact max_eq_left hd.le

theorem rd_one₂ (U : TiltedModelCover X Y) : U.rd 1 = 1 := by
  have := U.xt.2.1 1; simpa using this

theorem rd_zero₂ (U : TiltedModelCover X Y) : U.rd 0 = 0 := by
  have := U.xt.2.1 0; simpa using this

def ClearedChordNumerator (U : TiltedModelCover X Y) (j : Fin (r + 1)) (n : ℕ) (x y : F) (x₀ y₀ m : B) : U.L (X.w j).1 :=
  algebraMap _ _ (M.red (X.w j).1 (X.ta j ^ (3 * n) * x)) + (-m) • algebraMap _ _ (M.red (X.w j).1 (X.ta j ^ (3 * n) * y)) +
    (-(x₀ + m * y₀)) • algebraMap _ _ (M.red (X.w j).1 (X.ta j ^ (3 * n)))

theorem clearedChordNumerator_mem_discRegularSpan (U : TiltedModelCover X Y) (j : Fin (r + 1)) (n : ℕ) {x y : F} (x₀ y₀ m : B)
    (hx : X.ta j ^ (3 * n) * x ∈ DiscRegularFunctions X j) (hy : X.ta j ^ (3 * n) * y ∈ DiscRegularFunctions X j) :
    ClearedChordNumerator U j n x y x₀ y₀ m ∈ DiscRegularSpan X B U.L j := by
  unfold ClearedChordNumerator DiscRegularSpan
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.subset_span ⟨_, hx, rfl⟩)
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hy, rfl⟩)))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ta_pow_mem_discRegularFunctions j (3 * n), rfl⟩))

theorem coeff_series_clearedChordNumerator (U : TiltedModelCover X Y) (j : Fin (r + 1)) (n : ℕ) {x y : F} (x₀ y₀ m : B)
    {s : U.L (X.w j).1 → PowerSeries B} (hs : IsDiscSeriesMap₂ U j s)
    (hx : X.ta j ^ (3 * n) * x ∈ DiscRegularFunctions X j) (hy : X.ta j ^ (3 * n) * y ∈ DiscRegularFunctions X j) :
    s (ClearedChordNumerator U j n x y x₀ y₀ m) = PowerSeries.mk fun k : ℕ => U.rd (S.C.co (X.ex x) j ((k : ℤ) - 3 * n)) +
      (-m) * U.rd (S.C.co (X.ex y) j ((k : ℤ) - 3 * n)) + (-(x₀ + m * y₀)) * (if (k : ℤ) - 3 * n = 0 then 1 else 0) := by
  obtain ⟨hser, -, hring, hsmul, -⟩ := hs
  have mx : algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 (X.ta j ^ (3 * n) * x)) ∈ DiscRegularSpan X B U.L j :=
    Submodule.subset_span ⟨_, hx, rfl⟩
  have my : algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 (X.ta j ^ (3 * n) * y)) ∈ DiscRegularSpan X B U.L j :=
    Submodule.subset_span ⟨_, hy, rfl⟩
  have mp : algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 (X.ta j ^ (3 * n))) ∈ DiscRegularSpan X B U.L j :=
    Submodule.subset_span ⟨_, ta_pow_mem_discRegularFunctions j (3 * n), rfl⟩
  unfold ClearedChordNumerator
  rw [(hring _ (Submodule.add_mem _ mx (Submodule.smul_mem _ _ my)) _ (Submodule.smul_mem _ _ mp)).2.1,
    (hring _ mx _ (Submodule.smul_mem _ _ my)).2.1, hsmul _ _ my, hsmul _ _ mp, hser _ hx, hser _ hy,
    hser _ (ta_pow_mem_discRegularFunctions j (3 * n))]
  ext k
  simp only [DiscPowerSeries, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_smul, smul_eq_mul]
  rw [coeff_expansion_ta_pow_mul, coeff_expansion_ta_pow_mul, coeff_ex_ta_pow]
  push_cast
  split_ifs with h1 h2 h2
  · rw [rd_one₂]
  · exact absurd (by omega) h2
  · exact absurd (by omega) h1
  · rw [rd_zero₂]

theorem coeff_chordNumerator_eq_add {r' : ℕ} {O S' K' : Type} [NormedCommRing O] [NormedField S'] [NormedCommRing K'] {D' : PolarGapData r' O}
    (C : PolarGapLaurentChart D' S' K') (x y : K') (x₀ y₀ x₁ y₁ : S') (j : Fin (r' + 1)) (t : ℤ) :
    C.co (ChordNumerator C x y x₀ y₀ x₁ y₁) j t = C.co x j t + (-((x₁ - x₀) / (y₁ + y₀))) * C.co y j t +
      (-(x₀ + (x₁ - x₀) / (y₁ + y₀) * y₀)) * (if t = 0 then 1 else 0) := by
  unfold ChordNumerator
  rw [map_sub, map_sub, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, coeff_const_mul_tiltCover, map_add, Pi.add_apply,
    Pi.add_apply, C.cs, C.cs]
  split_ifs <;> ring

theorem series_clearedChordNumerator_eq_shift (U : TiltedModelCover X Y) (j : Fin (r + 1)) (n : ℕ) {x y : F} {x' y' : S.K} (x₀ y₀ x₁ y₁ : B)
    {s : U.L (X.w j).1 → PowerSeries B} (hs : IsDiscSeriesMap₂ U j s)
    (hx : X.ta j ^ (3 * n) * x ∈ DiscRegularFunctions X j) (hy : X.ta j ^ (3 * n) * y ∈ DiscRegularFunctions X j)
    (hx' : ‖x' - X.ex x‖ ≤ ρ) (hy' : ‖y' - X.ex y‖ ≤ ρ) (hkx : ∀ j n, S.C.co x' j n ∈ k.1) (hky : ∀ j n, S.C.co y' j n ∈ k.1)
    (h1x : ‖x'‖ ≤ 1) (h1y : ‖y'‖ ≤ 1) :
    s (ClearedChordNumerator U j n x y x₀ y₀ ((x₁ - x₀) / (y₁ + y₀))) = PowerSeries.mk fun k : ℕ =>
      U.C.co (ChordNumerator U.C (TiltSeries U.C S.C x') (TiltSeries U.C S.C y') x₀ y₀ x₁ y₁) j ((k : ℤ) - 3 * n) := by
  rw [coeff_series_clearedChordNumerator U j n _ _ _ hs hx hy]
  ext k
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, coeff_chordNumerator_eq_add, tilt_series_coeff_eq_rd U hx' hkx h1x,
    tilt_series_coeff_eq_rd U hy' hky h1y]

def ClearedChordDenominator (U : TiltedModelCover X Y) (j : Fin (r + 1)) (n : ℕ) (x : F) (x₀ : B) : U.L (X.w j).1 :=
  algebraMap _ _ (M.red (X.w j).1 (X.ta j ^ (2 * n) * x)) + (-x₀) • algebraMap _ _ (M.red (X.w j).1 (X.ta j ^ (2 * n)))

theorem clearedChordDenominator_mem_discRegularSpan (U : TiltedModelCover X Y) (j : Fin (r + 1)) (n : ℕ) {x : F} (x₀ : B)
    (hx : X.ta j ^ (2 * n) * x ∈ DiscRegularFunctions X j) : ClearedChordDenominator U j n x x₀ ∈ DiscRegularSpan X B U.L j := by
  unfold ClearedChordDenominator DiscRegularSpan
  exact Submodule.add_mem _ (Submodule.subset_span ⟨_, hx, rfl⟩)
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ta_pow_mem_discRegularFunctions j (2 * n), rfl⟩))

theorem LtL_U2M_C2_eulerFactorGeometricSeries (U : TiltedModelCover X Y) (j : Fin (r + 1)) (n : ℕ) {x : F} (x₀ : B)
    {s : U.L (X.w j).1 → PowerSeries B} (hs : IsDiscSeriesMap₂ U j s) (hx : X.ta j ^ (2 * n) * x ∈ DiscRegularFunctions X j) :
    s (ClearedChordDenominator U j n x x₀) = PowerSeries.mk fun k : ℕ => U.rd (S.C.co (X.ex x) j ((k : ℤ) - 2 * n)) +
      (-x₀) * (if (k : ℤ) - 2 * n = 0 then 1 else 0) := by
  obtain ⟨hser, -, hring, hsmul, -⟩ := hs
  have mx : algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 (X.ta j ^ (2 * n) * x)) ∈ DiscRegularSpan X B U.L j :=
    Submodule.subset_span ⟨_, hx, rfl⟩
  have mp : algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 (X.ta j ^ (2 * n))) ∈ DiscRegularSpan X B U.L j :=
    Submodule.subset_span ⟨_, ta_pow_mem_discRegularFunctions j (2 * n), rfl⟩
  unfold ClearedChordDenominator
  rw [(hring _ mx _ (Submodule.smul_mem _ _ mp)).2.1, hsmul _ _ mp, hser _ hx, hser _ (ta_pow_mem_discRegularFunctions j (2 * n))]
  ext k
  simp only [DiscPowerSeries, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_smul, smul_eq_mul]
  rw [coeff_expansion_ta_pow_mul, coeff_ex_ta_pow]
  push_cast
  split_ifs with h1 h2 h2
  · rw [rd_one₂]
  · exact absurd (by omega) h2
  · exact absurd (by omega) h1
  · rw [rd_zero₂]
end U2MC2
end PadicSections.G.LocalCurveModels
