import Gln.ForMathlib.LFunction.Artin.PrimeSums
import Gln.GaussianModel.AbcAndZeta.Zeta.ApproximateHeightBound
import Gln.GaussianModel.AbcAndZeta.Zeta.HeightLowerBound.RandomVector
import Gln.GaussianModel.AbcAndZeta.Zeta.ExplicitFormula.StepFunctions
later_mathlib

open Function Discrete CatZeroCone EuclideanCone NumberField ModP Module Filter LatticeBox
  IsDedekindDomain FiltrationCone Real LSeries
open scoped NNReal RealInnerProductSpace

noncomputable section

theorem FiltrationCone.Frobenius.localPrimeSide_ofMul {G γ : Type} [Group G] [Fintype G] [Fintype γ]
    (p w : ℕ) [Fact p.Prime] (c : G) (f : G → ℝ → ℕ) :
    (ofMul p γ c).localPrimeSide w (f ·.2) = Fintype.card γ *
      ∑ j ∈ .range w, ExplicitFormula.correlation
        (f · ·) (.mulLeft (c ^ (j + 1))) (p ^ (j + 1)) := by
  have pow (j) (k : γ × G) : (((ofMul p γ c).c ^ j) k).2 = c ^ j * k.2 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', pow_succ', mul_assoc, ← ih]
      rfl
  simp [localPrimeSide, ExplicitFormula.correlation, pow, Fintype.sum_prod_type, Finset.mul_sum]

theorem NumberField.sum_primesAbove_Icc_ite {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {Q t : ℕ} (prime : Q.Prime) (discr_lt : |discr L| < Q) (le : Q ≤ t)
    (f : HeightOneSpectrum (𝓞 L) → ℝ) (c : ℝ) :
    ∑ 𝔭 ∈ primesAbove L (Finset.Icc Q t),
        𝔭.normalizedLogNorm * (if Q < 𝔭.residueChar then f 𝔭 else c) =
      ∑ 𝔭 ∈ primesAbove L (Finset.Ioc Q t), 𝔭.normalizedLogNorm * f 𝔭 + log Q * c := by
  set S := primesAbove L (Finset.Icc Q t)
  have beyond : {𝔭 ∈ S | Q < 𝔭.residueChar} = primesAbove L (Finset.Ioc Q t) := by
    grind [mem_primesAbove]
  have above : {𝔭 ∈ S | ¬Q < 𝔭.residueChar} = primesAbove L {Q} := by grind [mem_primesAbove]
  have weight_above : ∑ 𝔭 ∈ primesAbove L {Q}, 𝔭.normalizedLogNorm = log Q :=
    sum_normalizedLogNorm_eq_log prime (not_dvd_discr_of_lt discr_lt)
  simp only [mul_ite, Finset.sum_ite, beyond, above, ← weight_above, Finset.sum_mul]

namespace ExplicitFormula.Ladder

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} [DecidableEq Gal(L/ℚ)]
  {γ : Type} [Fintype γ] {𝔮 : PadicPoint (𝓞 L)} {z : ℝ} {K : ℕ} {T : Ladder Gal(L/ℚ) K 𝔮.p}
  {n : Fin K → ℕ}

local notation "ν" => √(Fintype.card (γ × Gal(L/ℚ)) * z)

variable [DecidableEq γ] {Q r w : ℕ}

section LocalTerm

variable {G Λ α β : Type} [Fintype G] [DecidableEq G] [CommRing Λ] {q : ℝ} (T : Ladder G K q)
  {Φ : LocalFrame X Λ (γ × G) (γ × G)} {φ : Frobenius (γ × G) Φ.p} (laws : Φ.IsFrobenius φ)
  (hq : 2 ≤ q) (narrow : 2 * q < Φ.p) (wide : ∀ i, 2 * q * T.scale i ≤ 2 ^ w) (r_le : r ≤ z)
  {V : SampleSpace → Λ} {E : SampleSpace → α} {Z : SampleSpace → β} (flat : Uniform (pair E Z))
include laws hq narrow wide r_le flat

omit [DecidableEq Gal(L/ℚ)] in
theorem exists_localPrimeSide_add_le (hr : (∑ i, n i) * (w + 2) ≤ r)
    (hV' : UniformMod Φ.basis (Φ.p ^ (2 * (∑ i, n i) * (w + 1))) V)
    (known : V.FactorsThrough (pair E Z)) :
    ∃ u, ‖u‖ ≤ 2 ^ w * z * √(Fintype.card (γ × G) * z) ∧
      φ.localPrimeSide w (T.count n ·.2) + Φ.pairing.pair (info X (pair E Z)) u ≤
        ∑ i, Φ.pairing.pair (Φ.digitPoint X (T.windowProfile n i) V) u +
          Φ.pairing.pair (info X Z) u := by
  set M := ∑ i, n i
  have count (k : γ × G) := T.isBoundedCount n hq (top := (2 ^ w : ℝ≥0)) (mod_cast wide) k.2
  let θ := digitStaircase count r
  let u := Φ.digitPoint X θ V
  have short : ((2 ^ w : ℝ≥0) : ℝ) ≤ Φ.p ^ (w + 1) :=
    mod_cast (Nat.pow_le_pow_left Φ.prime.out.two_le w).trans
      (Nat.pow_le_pow_right Φ.prime.out.pos w.le_succ)
  have covers : HasWindowModulus Φ.p (Φ.p ^ (M * (w + 1))) θ :=
    hasWindowModulus_of_le_smul_countProfile count Φ.prime.out short (digitStaircase_le count r)
  have full := covers.hasFullNorm_hom (C := Φ.toSplittingHoms) (X := X)
    (hV'.mono (pow_dvd_pow _ (by grind)) .rfl)
  have norm_le := calc ‖u‖
    _ ≤ √(profileInner θ θ) := le_sqrt_of_sq_le full.norm_sq_eq.le
    _ ≤ r * (2 ^ w : ℝ≥0) * √(Fintype.card (γ × G) * r) :=
        sqrt_profileInner_digitStaircase_le count (w := w) (by simp) (by grind)
    _ ≤ 2 ^ w * z * √(Fintype.card (γ × G) * z) := by
        push_cast [mul_comm (r : ℝ)]
        gcongr
        positivity [r.cast_nonneg.trans r_le]
  have period (i) (k : γ × G) :
      (T.windowProfile n i k).IsSupportedIn M (T.scale i) (Φ.p * T.scale i) :=
    (T.isSupportedIn_windowProfile n hq i k).mono
      (Finset.single_le_sum (by simp) (Finset.mem_univ i)) le_rfl
      (mul_le_mul_of_nonneg_right narrow.le (T.scale_pos i).le)
  have index : φ.localPrimeSide w (T.count n ·.2) + profileMass θ ≤
      ∑ i, Φ.pairing.pair (Φ.digitPoint X (T.windowProfile n i) V) u :=
    laws.localPrimeSide_add_profileMass_le count short (by grind) hV' (T.sum_windowProfile n hq)
      T.scale_pos period
  have seen := calc Φ.pairing.pair (info X (pair E Z)) u
    _ ≤ ⟪info X (pair E Z), u⟫ :=
        Φ.pairing.pair_info_le_inner flat (Φ.dependsOnVar_digitPoint.mono known)
    _ = profileMass θ := (inner_comm ..).trans (full.inner_digitPoint_info flat (known.comp_left _))
  have acute : 0 ≤ ⟪info X Z, u⟫ :=
    inner_info_nonneg flat.snd (Φ.isFinitelySupported_digitPoint hV'.isLocal)
  exact ⟨u, norm_le, by linarith [Φ.pairing.inner_le_pairing (info X Z) u]⟩

omit [DecidableEq Gal(L/ℚ)] in
theorem exists_sum_mul_lebesgueWeight_add_le (hr : ∀ i, n i ≤ r) (log_le : r * log Φ.p ≤ z)
    (hV : UniformMod Φ.basis (Φ.p ^ r) V)
    (known : (coordMod Φ.basis (Φ.p ^ r) ∘ V).FactorsThrough Z) :
    ∃ u, ‖u‖ ≤ 2 ^ w * z * √(Fintype.card (γ × G) * z) ∧
      ∑ i, (r - n i) * ∑ k : γ × G, lebesgueWeight (T.windowProfile n i k) +
          Φ.pairing.pair (info X (pair E Z)) u ≤
        ∑ i, Φ.pairing.pair (Φ.digitPoint X (T.windowProfile n i) V) u +
          Φ.pairing.pair (info X Z) u := by
  set A := coordMod Φ.basis (Φ.p ^ r) ∘ V
  let u := (r * 2 ^ w : ℝ≥0) • info X A
  have short : ‖info X A‖ ≤ √(Fintype.card (γ × G) * z) := le_sqrt_of_sq_le <| by
    grw [norm_info_sq hV.uniform.isLocal, hV.uniform.entropy_eq, ← log_le]
    simp
  have norm_le : ‖u‖ ≤ 2 ^ w * z * √(Fintype.card (γ × G) * z) := by
    grw [EuclideanCone.norm_smul, short, ← r_le]
    simp [mul_comm]
  have gain (i) : (r - n i) * ∑ k : γ × G, lebesgueWeight (T.windowProfile n i k) ≤
      Φ.pairing.pair (Φ.digitPoint X (T.windowProfile n i) V) u := by
    have pos := T.scale_pos i
    let top : ℝ≥0 := ⟨2 * q * T.scale i, by positivity⟩
    have top_le : top ≤ 2 ^ w := mod_cast (wide i : (top : ℝ) ≤ 2 ^ w)
    exact laws.mul_lebesgueWeight_le_pairing_info pos hV (t' := top)
      (T.isSupportedIn_windowProfile n hq i) (mul_le_mul_of_nonneg_right narrow.le pos.le) (hr i)
      (by grw [top_le])
  have on_Z : DependsOnVar u Z :=
    ((dependsOnVar_info hV.uniform.isLocal).mono known).nnreal_smul _
  have cancel := calc Φ.pairing.pair (info X (pair E Z)) u
    _ ≤ ⟪info X (pair E Z), u⟫ := Φ.pairing.pair_info_le_inner flat (on_Z.pair_right E)
    _ = ⟪info X Z, u⟫ := by rw [inner_comm, on_Z.inner_info_pair flat.independent, inner_comm]
    _ ≤ Φ.pairing.pair (info X Z) u := Φ.pairing.inner_le_pairing ..
  exact ⟨u, norm_le, add_le_add (Finset.sum_le_sum fun i _ => gain i) cancel⟩

end LocalTerm

variable [IsGalois ℚ L] {ω : Basis Gal(L/ℚ) ℤ (𝓞 L)}

local notation "d" => (Fintype.card Gal(L/ℚ) : ℝ)

omit [DecidableEq γ] in
theorem primeSide_le_sum_localPrimeSide {c : HeightOneSpectrum (𝓞 L) → Gal(L/ℚ)}
    (hc : ∀ 𝔭, ActsAsPow (c 𝔭) 𝔭.residueChar 𝔭) (discr_lt : |discr L| < Q) (hn : ∀ i, 1 < n i)
    (wide : ∀ i, 2 * 𝔮.p * T.scale i ≤ 2 ^ w) :
    Fintype.card γ / d *
        primeSide (roughPart Q <| frobeniusVonMangoldt L ·) (T.trapezoidSum (n · - 1)) ≤
      ∑ 𝔭 ∈ primesAbove L (Finset.Ioc Q (2 ^ w)), 𝔭.normalizedLogNorm *
        (Frobenius.ofMul 𝔭.residueChar γ (c 𝔭)).localPrimeSide w (T.count n ·.2) := by
  let corr (σ : Gal(L/ℚ)) (m : ℕ) := correlation (T.count n · ·) (.mulLeft σ) m
  have nonneg (σ m) : 0 ≤ corr σ m := by
    unfold corr correlation
    positivity
  have le := calc primeSide (roughPart Q <| frobeniusVonMangoldt L ·) (T.trapezoidSum (n · - 1))
    _ ≤ ∑ σ, ∑ m ∈ Finset.Iic (2 ^ w), roughPart Q (frobeniusVonMangoldt L σ) m * corr σ m :=
        T.primeSide_le_sum_correlation_count (mod_cast 𝔮.prime.out.two_le) hn (mod_cast wide)
          fun σ => Set.indicator_nonneg fun m _ => frobeniusVonMangoldt_nonneg ..
    _ ≤ ∑ 𝔭 ∈ primesAbove L (Finset.Ioc Q (2 ^ w)),
          𝔭.logNorm * ∑ j ∈ Finset.range w, corr (c 𝔭 ^ (j + 1)) (𝔭.residueChar ^ (j + 1)) :=
        sum_frobeniusVonMangoldt_mul_le hc discr_lt.le nonneg le_rfl
  grw [le, Finset.mul_sum, ← Nat.card_eq_fintype_card (α := Gal(L/ℚ)), IsGalois.card_aut_eq_finrank]
  refine Finset.sum_le_sum fun 𝔭 _ => le_of_eq ?_
  rw [Frobenius.localPrimeSide_ofMul, HeightOneSpectrum.normalizedLogNorm]
  push_cast [corr]
  ring

variable (X 𝔮 ω Q) in
structure IsLargePrime : Prop where
  prime : Q.Prime
  discr_lt : |discr L| < Q
  two_mul_lt : 2 * 𝔮.p < Q
  house_le : (2 * ∑ k, house (ω k : L) + 1) ^ 2 ≤ Q
  isFrobenius (γ : Type) [Fintype γ] [DecidableEq γ] {𝔭 c} : Q ≤ 𝔭.residueChar →
    ActsAsPow c 𝔭.residueChar 𝔭 →
    LocalFrame.IsFrobenius (G := X) ⟨.pi .galois γ, 𝔭.point, ω.power γ⟩ (.ofMul _ γ c)

omit [DecidableEq Gal(L/ℚ)] in
variable (X 𝔮) in
theorem exists_isLargePrime : ∃ ω, ∃ Q ≥ (2 * 𝔮.p) ^ 2, IsLargePrime X 𝔮 Q ω := by
  let ω : Basis Gal(L/ℚ) ℤ (𝓞 L) := (finBasis ℤ _).reindex <| .symm <|
    Finite.equivFinOfCardEq (by rw [RingOfIntegers.rank, IsGalois.card_aut_eq_finrank])
  obtain ⟨Q₀, frobenius⟩ := eventually_atTop.1 (X.eventually_isFrobenius ω)
  obtain ⟨Q, le_Q, prime⟩ := Nat.exists_infinite_primes
    (⌈(2 * ∑ k, house (ω k : L) + 1) ^ 2⌉₊ + (discr L).natAbs + 2 * 𝔮.p + (2 * 𝔮.p) ^ 2 + Q₀ + 1)
  exact ⟨ω, Q, by omega, {
    prime
    discr_lt := by grind
    two_mul_lt := by omega
    house_le := Nat.ceil_le.1 (by omega)
    isFrobenius γ _ _ _ _ le := frobenius _ (by omega) γ rfl }⟩

variable (hQ : IsLargePrime X 𝔮 Q ω)
include hQ

omit [DecidableEq Gal(L/ℚ)] [IsGalois ℚ L] in
theorem IsLargePrime.four_le : 2 * 2 ≤ Q := by linarith [hQ.two_mul_lt, 𝔮.prime.out.two_le]

omit [DecidableEq Gal(L/ℚ)] [IsGalois ℚ L] in
theorem IsLargePrime.le_size (r M : ℕ) : r ≤ (r + 1) * log Q + M / d * log 𝔮.p := by
  have one_le : 1 ≤ log Q := by
    grw [le_log_iff_exp_le (mod_cast hQ.prime.pos), exp_one_lt_three, ← hQ.four_le]
    norm_num
  grw [← one_le, ← le_add_of_nonneg_right (by positivity)]
  simp

omit [DecidableEq Gal(L/ℚ)] [IsGalois ℚ L] in
theorem IsLargePrime.size_le {M : ℕ} (lt : M < r) :
    (r + 1) * log Q + M / d * log 𝔮.p ≤ 2 * r * log Q :=
  calc _ ≤ (r + 1) * log Q + M * log Q := by
        gcongr
        · exact div_le_self M.cast_nonneg (mod_cast Fintype.card_pos)
        · exact mod_cast 𝔮.prime.out.pos
        · linarith [hQ.two_mul_lt]
    _ ≤ 2 * r * log Q := by nlinarith [hQ.prime.log_pos, show (M : ℝ) + 1 ≤ r from mod_cast lt]

variable (wide : ∀ i, 2 * 𝔮.p * T.scale i ≤ 2 ^ w) (Q_le : Q ≤ 2 ^ w) (hn : ∀ i, 1 < n i)
  (hr : 2 * (∑ i, n i) * (w + 1) ^ 2 ≤ r)
  (hz : z = (r + 1) * log Q + (∑ i, n i) / Fintype.card Gal(L/ℚ) * log 𝔮.p)
include wide Q_le hn hr hz

theorem index_inequality {D ρ : Fin K → ℝ}
    (heights : ∀ i, NearHeightLEOn X (ρ i) (houseBall (exp z))
      (T.windowProfile (γ := γ) n i) (D i)) :
    Fintype.card γ / d *
        primeSide (roughPart Q <| frobeniusVonMangoldt L ·) (T.trapezoidSum (n · - 1)) +
        log Q * ∑ i, (r - n i) * ∑ k : γ × _, lebesgueWeight (T.windowProfile n i k) ≤
      ∑ i, (D i + 2 * (8 ^ w * z * ν * ρ i)) := by
  classical
  have hq : (2 : ℝ) ≤ 𝔮.p := mod_cast 𝔮.prime.out.two_le
  have sq_le : 2 ^ r * 2 ^ r ≤ Q ^ r := by grw [← mul_pow, ← hQ.four_le]
  let N : ℝ≥0 := (∑ i, n i) / Fintype.card Gal(L/ℚ)
  have mean : ∑ τ, ∑ i with T.sheet i = τ, n i ≤ N * d := by
    rw [Finset.sum_fiberwise]
    simp [N]
  obtain ⟨V, size_le, uniform, full_norm, _, _, E, Z, flat : Uniform (pair E Z),
      known : V.FactorsThrough (pair E Z), class_known, sum_eq⟩ :=
    exists_digitPoint_coneAdd_info_eq (X := X) hQ.house_le (pow_pos hQ.prime.pos r).ne' sq_le
      mean fun k : γ × _ => T.isIndicatorSum_count n k.2
  rw [← T.sum_windowProfile n hq] at full_norm sum_eq
  let y (i : Fin K) := (SplittingHoms.galois.pi γ).digitPoint X (T.windowProfile n i) V
  have full : HasFullNorm X (∑ i, T.windowProfile n i) ((SplittingHoms.galois.pi γ).hom ∘ V) :=
    full_norm
  have total : coneSum .univ y ∔ info X Z = info X (pair E Z) := by
    rw [← sum_eq]
    exact congrArg (· ∔ _) full.digitPoint_sum.symm
  have small (o k) := calc house (V o k : L)
    _ ≤ Q * ((Q ^ r : ℕ) * exp (N * log 𝔮.p)) := size_le k o
    _ = exp z := by simp [hz, N, exp_add, add_one_mul, exp_nat_mul, exp_log, hQ.prime.pos, field]
  have hy (i) : NearHeightLE (ρ i) (y i) (D i) :=
    heights i _ (fun o k => (house_map_le k.2 _).trans (small o k.1))
      (full.of_le (Finset.single_le_sum (by simp) (Finset.mem_univ i)))
  choose c hc using exists_actsAsPow_residueChar (L := L)
  let S := primesAbove L (Finset.Icc Q (2 ^ w))
  let gain (𝔭 : HeightOneSpectrum (𝓞 L)) := if Q < 𝔭.residueChar then
      (Frobenius.ofMul 𝔭.residueChar γ (c 𝔭)).localPrimeSide w (T.count n ·.2)
    else ∑ i, (r - n i) * ∑ k : γ × _, lebesgueWeight (T.windowProfile n i k)
  let β (𝔭) := (X.localPairingAt 𝔭).pair
  have r_le : r ≤ z := (hQ.le_size r _).trans hz.ge
  have gains (𝔭) (h𝔭 : 𝔭 ∈ S) : ∃ u, ‖u‖ ≤ 2 ^ w * z * ν ∧
      gain 𝔭 + β 𝔭 (info X (pair E Z)) u ≤ ∑ i, β 𝔭 (y i) u + β 𝔭 (info X Z) u := by
    obtain ⟨le_p, p_le⟩ := Finset.mem_Icc.1 (mem_primesAbove.1 h𝔭)
    have laws := hQ.isFrobenius γ le_p (hc 𝔭)
    have narrow : 2 * (𝔮.p : ℝ) < 𝔭.residueChar := mod_cast hQ.two_mul_lt.trans_le le_p
    unfold gain
    split_ifs with large
    · have modulus_le := calc 𝔭.residueChar ^ (2 * (∑ i, n i) * (w + 1))
        _ ≤ (2 ^ w) ^ (2 * (∑ i, n i) * (w + 1)) := Nat.pow_le_pow_left p_le _
        _ ≤ 2 ^ r := (pow_mul ..).ge.trans (Nat.pow_le_pow_right two_pos (le_trans (by ring_nf; omega)
          ‹2 * (∑ i, n i) * (w + 1) ^ 2 ≤ r›))
      exact T.exists_localPrimeSide_add_le laws hq narrow wide r_le flat 
        (le_trans (by ring_nf; omega) ‹2 * (∑ i, n i) * (w + 1) ^ 2 ≤ r›)
        (uniform _ (by simp [modulus_le, pow_pos 𝔭.residueChar_prime.pos])) known
    · obtain rfl : Q = 𝔭.residueChar := by omega
      have n_le (i) : n i ≤ ∑ i, n i := Finset.single_le_sum (by simp) (Finset.mem_univ i)
      have log_le : r * log 𝔭.residueChar ≤ z := by
        grw [hz, ← (lt_add_one (r : ℝ)).le, ← le_add_of_nonneg_right (by positivity)]
      exact T.exists_sum_mul_lebesgueWeight_add_le laws hq narrow wide r_le flat
        (fun i => (n_le i).trans (le_trans (by ring_nf; omega) ‹2 * (∑ i, n i) * (w + 1) ^ 2 ≤ r›))
        log_le (uniform _ (by simp)) class_known
  have factor : 8 ^ w * z * ν = (2 ^ w : ℕ) ^ 2 * (2 ^ w * z * ν) := by
    norm_num [← mul_assoc, sq, ← mul_pow]
  calc _ ≤ ∑ 𝔭 ∈ S, 𝔭.normalizedLogNorm * gain 𝔭 := by
        grw [primeSide_le_sum_localPrimeSide hc hQ.discr_lt hn wide,
          ← sum_primesAbove_Icc_ite hQ.prime hQ.discr_lt Q_le]
    _ ≤ ∑ i, (D i + 2 * (8 ^ w * z * ν * ρ i)) := by
        rw [← total] at gains
        have bound := nearHeightLE_coneSum_sub_gain hy (heightLE_info_zero _)
          (sum_weight_primesAbove_le_sq _ _)
          (by positivity [r.cast_nonneg.trans r_le]) gains
        rw [factor]
        simpa using lipschitzHeight_nonneg.trans (bound 0)

theorem primeSide_le_of_nearHeightLEOn [Nonempty γ] {E : Fin K → ℝ}
    (heights : ∀ i, NearHeightLEOn X (n i ^ 2 / (8 ^ w * z ^ 2) * ν) (houseBall (exp z))
      (T.windowProfile (γ := γ) n i)
      (Fintype.card γ * (z * lebesgueWeight (windowStack 𝔮.p (T.scale i) (n i)) + E i))) :
    primeSide (roughPart Q <| frobeniusVonMangoldt L ·) (T.trapezoidSum (n · - 1)) ≤
      degreeProduct (T.trapezoidSum (n ·)) +
        d * ∑ i, (E i + 2 * (17 / 16 * (𝔮.p - 1) * log Q + d) * (T.scale i * n i ^ 2)) := by
  have hq : (2 : ℝ) ≤ 𝔮.p := mod_cast 𝔮.prime.out.two_le
  have log_pos := hQ.prime.log_pos
  have z_pos : 0 < z := by rw [hz]; positivity
  rw [T.degreeProduct_trapezoidSum _ (one_lt_two.trans_le hq)]
  set κ : ℝ := 17 / 16 * (𝔮.p - 1)
  have κ_pos : 0 < κ := by positivity [sub_pos.2 (one_lt_two.trans_le hq)]
  set B := primeSide _ (T.trapezoidSum _)
  set S := Fintype.card γ
  let N := (∑ i, n i) / d
  let W (i) := n i * (κ * T.scale i)
  let error (i) := E i + 2 * (κ * log Q + d) * (T.scale i * n i ^ 2)
  have index : S / d * B ≤ ∑ i, S * (N * log 𝔮.p * W i + error i) := by
    grw [le_sub_iff_add_le.2 (index_inequality hQ wide Q_le hn hr hz heights), Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have distance : 8 ^ w * z * ν * (n i ^ 2 / (8 ^ w * z ^ 2) * ν) = S * d * n i ^ 2 := by
      rw [mul_mul_mul_comm, mul_self_sqrt (by positivity), Fintype.card_prod, Nat.cast_mul]
      field
    have scale_pos := T.scale_pos i
    calc _ = S * (z * W i + E i) + 2 * (S * d * n i ^ 2) - log Q * ((r - n i) * (S * W i)) := by
          rw [distance, sum_lebesgueWeight_windowProfile,
            lebesgueWeight_windowCount hq scale_pos (hn i)]
      _ = S * (N * log 𝔮.p * W i + (E i + (n i + 1) * log Q * W i + 2 * d * 1 * n i ^ 2)) := by
          rw [hz]
          ring
      _ ≤ S * (N * log 𝔮.p * W i +
          (E i + (n i + n i) * log Q * W i + 2 * d * T.scale i * n i ^ 2)) := by
          gcongr
          · exact mod_cast (hn i).le
          · exact T.one_le_scale (one_le_two.trans hq) i
      _ = _ := by ring
  calc B = d / S * (S / d * B) := by field
    _ ≤ d / S * ∑ i, S * (N * log 𝔮.p * W i + error i) := by gcongr
    _ = κ * log 𝔮.p * (∑ i, n i * T.scale i) * ∑ j, (n j : ℝ) + d * ∑ i, error i := by
        simp [N, W, Finset.sum_add_distrib, ← Finset.mul_sum, mul_left_comm (n _ : ℝ)]
        field

end ExplicitFormula.Ladder
