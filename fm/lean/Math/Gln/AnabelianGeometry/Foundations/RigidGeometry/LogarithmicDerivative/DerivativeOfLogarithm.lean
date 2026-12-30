import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmicDerivative.Derivation
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmicDerivative.PointModule
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section
variable {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K]

theorem coeff_const_mul_logDeriv (L : Lr r S K) (t : S) (x : K) (j : Fin (r + 1)) (n : ℤ) : L.co (L.c t * x) j n = t * L.co x j n := by
  have hs := L.mu (L.c t) x j n
  simp only [L.cs] at hs
  refine hs.unique ?_
  have := hasSum_single (f := fun i : ℤ => (if i = 0 then t else 0) * L.co x j (n - i)) 0 (fun i hi => by rw [if_neg hi, zero_mul])
  simpa using this

theorem norm_const_mul_eq_of_scales (L : Lr r S K) (t : S) (c₀ : ℝ) (hc : 0 < c₀) (ht : ∀ s, ‖t * s‖ = c₀ * ‖s‖) (x : K) :
    ‖L.c t * x‖ = c₀ * ‖x‖ := by
  have key : ∀ ρ ≥ (0 : ℝ), ‖L.c t * x‖ ≤ ρ ↔ c₀ * ‖x‖ ≤ ρ := by
    intro ρ hρ
    rw [L.nr _ ρ hρ, ← le_div_iff₀' hc, L.nr x _ (div_nonneg hρ hc.le)]
    refine forall_congr' fun j => forall_congr' fun i => ?_
    rw [coeff_const_mul_logDeriv, ht, le_div_iff₀' hc]
  exact le_antisymm ((key _ (by positivity)).mpr le_rfl) ((key _ (norm_nonneg _)).mp le_rfl)
end
section
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ] {P : HeightTwoPeriodRing k ρ f R}
  {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {S : Sv P r} {S' : Sv P r'}

theorem norm_prime_padicComplex₁₅ : ‖(l : ℂ_[l])‖ = (l : ℝ)⁻¹ := by
  have h := PadicComplex.norm_extends' (p := l) (l : ℚ_[l])
  rw [Padic.norm_p] at h
  rw [← h]
  congr 1
  simp

theorem norm_prime_mul_cover (S : Sv P r) (s : S.K) : ‖(l : S.K) * s‖ = (l : ℝ)⁻¹ * ‖s‖ := by
  rw [show (l : S.K) = S.C.c (l : ℂ_[l]) from (map_natCast S.C.c l).symm]
  exact norm_const_mul_eq_of_scales S.C.toLr _ _ (inv_pos.mpr (Nat.cast_pos.mpr (Fact.out : l.Prime).pos)) (fun s => by rw [norm_mul, norm_prime_padicComplex₁₅]) s

theorem norm_prime_mul_doubleSeries (W : DoubleSeries S S') (x : W.K) : ‖(l : W.K) * x‖ = (l : ℝ)⁻¹ * ‖x‖ := by
  rw [show (l : W.K) = W.C.c (l : S.K) from (map_natCast W.C.c l).symm]
  exact norm_const_mul_eq_of_scales W.C.toLr _ _ (inv_pos.mpr (Nat.cast_pos.mpr (Fact.out : l.Prime).pos)) (norm_prime_mul_cover S) x

theorem doubleSeries_splitting_padic_condition (h3 : L3) (W : DoubleSeries S S') : W.C.toCe.IsScaledPrimeInvertible l := by
  have hL3 := h3 r' (IntegerSubring₃ k) S.K W.K S'.D W.C
  refine ⟨Fact.out, ⟨W.C.c (S.C.c (l : ℂ_[l])⁻¹), (hL3.2.1 _ 1).1, (hL3.2.1 _ 1).2.1, ?_⟩, fun x => ?_⟩
  · rw [show (l : W.K) = W.C.c (S.C.c (l : ℂ_[l])) by simp, ← map_mul, ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero), map_one, map_one]
  · rw [norm_prime_mul_doubleSeries, div_eq_inv_mul]
end

section
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ] {P : HeightTwoPeriodRing k ρ f R}
  {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {S : Sv P r} {S' : Sv P r'}

theorem norm_prime_pow_mul_doubleSeries (W : DoubleSeries S S') (n : ℕ) (x : W.K) : ‖(l : W.K) ^ n * x‖ = ((l : ℝ)⁻¹) ^ n * ‖x‖ := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_assoc, ih, norm_prime_mul_doubleSeries, pow_succ]; ring

theorem coeffDerivation_pow_succ (h1 : L1) (W : DoubleSeries S S') (u : W.K) (N : ℕ) :
    CoeffDerivation₃ h1 S W (u ^ (N + 1)) = ((N + 1 : ℕ) : W.K) * u ^ N * CoeffDerivation₃ h1 S W u := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ, coeffDerivation_mul₃, ih]; push_cast; ring

theorem coeffDerivation_log (h1 : L1) (h3 : L3) (n3 : N3) (W : DoubleSeries S S') (u wi : W.K) (hu : U1 u) (hwi : u * wi = 1) :
    CoeffDerivation₃ h1 S W (lo l u) = wi * CoeffDerivation₃ h1 S W u := by
  set δ := CoeffDerivation₃ h1 S W with hδ
  have ht := ((n3 l W.K W.C.toCe (doubleSeries_splitting_padic_condition h3 W)).1 u hu).1
  set c0 : W.K := W.C.c (S.C.c (l : ℂ_[l])⁻¹) with hc0
  have hlc : (l : W.K) * c0 = 1 := by
    rw [hc0, show (l : W.K) = W.C.c (S.C.c (l : ℂ_[l])) by simp, ← map_mul, ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero), map_one, map_one]
  have hil : Ring.inverse (l : W.K) = c0 := by
    calc Ring.inverse (l : W.K) = Ring.inverse (l : W.K) * ((l : W.K) * c0) := by rw [hlc, mul_one]
      _ = c0 := by rw [← mul_assoc, Ring.inverse_mul_cancel _ (IsUnit.of_mul_eq_one _ hlc), one_mul]
  have hdc : ∀ n : ℕ, δ (c0 ^ n) = 0 := by
    intro n
    rw [hc0, ← map_pow, ← map_pow, hδ, coeffDerivation_const, laurent_deriv_const, map_zero]
  have hd1 : δ 1 = 0 := leibniz_map_one_eq_zero δ (coeffDerivation_mul₃ h1 W)
  have hdt : ∀ n : ℕ, δ (Ring.inverse (l : W.K) ^ n * (u ^ l ^ n - 1)) = u ^ (l ^ n - 1) * δ u := by
    intro n
    have hpos : 0 < l ^ n := pow_pos (Fact.out : l.Prime).pos n
    rw [hil, hδ, coeffDerivation_mul₃, ← hδ, hdc, mul_zero, add_zero, map_sub, hd1, sub_zero,
      show l ^ n = (l ^ n - 1) + 1 by omega, coeffDerivation_pow_succ h1 W u, ← hδ]
    rw [show (l ^ n - 1 + 1) - 1 = l ^ n - 1 by omega, show l ^ n - 1 + 1 = l ^ n by omega]
    have : c0 ^ n * ((l ^ n : ℕ) : W.K) = 1 := by push_cast; rw [← mul_pow, mul_comm, hlc, one_pow]
    linear_combination (u ^ (l ^ n - 1) * δ u) * this
  have hlim1 : Tendsto (fun n => δ (Ring.inverse (l : W.K) ^ n * (u ^ l ^ n - 1))) atTop (nhds (δ (lo l u))) :=
    ((continuous_coeffwiseAddHom W.C.toLr (CoverDerivAddHom h1 S) (norm_cover_deriv_le h1 S)).tendsto _).comp ht
  have hpow : Tendsto (fun n => u ^ l ^ n) atTop (nhds 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have e : ∀ n : ℕ, u ^ l ^ n - 1 = (l : W.K) ^ n * (Ring.inverse (l : W.K) ^ n * (u ^ l ^ n - 1)) := by
      intro n; rw [hil, ← mul_assoc, ← mul_pow, hlc, one_pow, one_mul]
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (Nat.cast_nonneg l))
      (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr (Fact.out : l.Prime).one_lt))).mul ht.norm
    rw [zero_mul] at h0
    refine h0.congr fun n => ?_
    rw [← norm_prime_pow_mul_doubleSeries, ← e n]
  have hlim2 : Tendsto (fun n => δ (Ring.inverse (l : W.K) ^ n * (u ^ l ^ n - 1))) atTop (nhds (wi * δ u)) := by
    have := (hpow.mul_const wi).mul_const (δ u)
    rw [one_mul] at this
    refine this.congr fun n => ?_
    rw [hdt n]
    have hpos : 0 < l ^ n := pow_pos (Fact.out : l.Prime).pos n
    calc u ^ l ^ n * wi * δ u = u ^ (l ^ n - 1) * (u * wi) * δ u := by
          rw [← mul_assoc, ← pow_succ, show l ^ n - 1 + 1 = l ^ n by omega]
      _ = u ^ (l ^ n - 1) * δ u := by rw [hwi, mul_one]
  exact tendsto_nhds_unique hlim1 hlim2
end
end PadicSections.G.LocalCurveModels
