import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureConstruction.LocalTateIntegrals
import Gln.ArtinConjecture.AllFieldsProofs.HarmonicAnalysis.LocalFourierInversion.InvariantIntegral
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical

namespace ArtinAllFieldsLemmas.LocalFourierInversion
variable {K : Type} [Field K] [NumberField K] {w : ArtinSoluble.Z.K.Pl K}
local notation3 "Kw" => HeightOneSpectrum.adicCompletion K w

theorem fourier_eq {φ : Kw → ℂ} (s : ArtinAllFieldsProofs.Z.IsLocalSchwartz w φ) (u : Kw) :
    ArtinAllFieldsProofs.Z.fourier w φ u = (ArtinSoluble.X.Katz.selfDual (K := K) {w} : ℂ) * I w (fun x => φ x * chi w (u * x)) := by
  have l : IsLocallyConstant fun x => chi w (u * x) := (chi_lc w).comp_continuous (continuous_const_mul u)
  rw [ArtinAllFieldsProofs.Z.fourier, funext fun x => congrArg (φ x * ·) (localAddChar_eq_chi w (u * x)), mean_eq (localSchwartz_mul_locallyConstant s l)]

theorem fourier_sum {D : Kw} (hD : ∀ u : Kw, (∀ x : Kw, Valued.v x ≤ 1 → chi w (u * x) = 1) ↔ Valued.v (u * D) ≤ 1)
    {a : Kw} (ha : a ≠ 0) {ι : Type} (S : Finset ι) (c : ι → ℂ) (r : ι → Kw) (u : Kw) :
    I w (fun x => (∑ q ∈ S, c q * one w a (x - r q)) * chi w (u * x)) =
      ∑ q ∈ S, c q * chi w (u * r q) * (if Valued.v (u * a * D) ≤ 1 then I w (one w a) else 0) := by
  simp only [Finset.sum_mul]
  have l : IsLocallyConstant fun x => chi w (u * x) := (chi_lc w).comp_continuous (continuous_const_mul u)
  rw [I_sum (f := fun q x => c q * one w a (x - r q) * chi w (u * x)) _ fun q _ =>
    localSchwartz_mul_locallyConstant (h := fun x => c q * one w a (x - r q)) ⟨(localSchwartz_comp_sub (localSchwartz_one_of_ne_zero ha) (r q)).1.comp (c q * ·), (localSchwartz_comp_sub (localSchwartz_one_of_ne_zero ha) (r q)).2.mul_left⟩ l]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← key hD ha u, ← I_mul, ← I_trans (r q)]
  congr 1 with x
  rw [add_sub_cancel_right, mul_add, AddChar.map_add_eq_mul]
  ring

theorem selfDual_sq : (ArtinSoluble.X.Katz.selfDual (K := K) {w} : ℂ) ^ 2 * (Ideal.absNorm w.asIdeal : ℂ) ^ delta w = 1 := by
  have hN : (0 : ℝ) < (Ideal.absNorm w.asIdeal : ℝ) ^ delta w :=
    pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h))) _
  have e : ArtinSoluble.X.Katz.selfDual (K := K) {w} = (√((Ideal.absNorm w.asIdeal : ℝ) ^ delta w))⁻¹ := by
    rw [ArtinSoluble.X.Katz.selfDual, finprod_mem_singleton]
    rfl
  rw [e]
  norm_cast
  have : ((√((Ideal.absNorm w.asIdeal : ℝ) ^ delta w))⁻¹) ^ 2 * (Ideal.absNorm w.asIdeal : ℝ) ^ delta w = 1 := by
    rw [inv_pow, Real.sq_sqrt hN.le, inv_mul_cancel₀ hN.ne']
  exact_mod_cast this

theorem inversion (φ : Kw → ℂ) (s : ArtinAllFieldsProofs.Z.IsLocalSchwartz w φ) :
    ArtinAllFieldsProofs.Z.fourier w (ArtinAllFieldsProofs.Z.fourier w φ) = fun x => φ (-x) := by
  obtain ⟨D, D0, vD, hD⟩ := exists_d0 w
  obtain ⟨a, ha, per⟩ := exists_ball s
  obtain ⟨S, -, dec⟩ := decomp s (ball_open a) per
  replace dec : ∀ x, φ x = ∑ q ∈ S, φ q.out * one w a (x - q.out) := dec
  set b := (a * D)⁻¹ with hb
  have b0 : b ≠ 0 := inv_ne_zero (mul_ne_zero ha D0)
  set sd := (ArtinSoluble.X.Katz.selfDual (K := K) {w} : ℂ)
  have F : ArtinAllFieldsProofs.Z.fourier w φ = fun u => sd * (∑ q ∈ S, φ q.out * I w (one w a) * (one w b u * chi w (q.out * u))) := by
    funext u
    rw [fourier_eq s, funext fun x => congrArg (· * chi w (u * x)) (dec x), fourier_sum hD ha S]
    refine congrArg (sd * ·) (Finset.sum_congr rfl fun q _ => ?_)
    rw [one_apply, hb, inv_inv, mul_comm u q.out, show a * D * u = u * a * D by ring]
    split_ifs <;> ring
  have st : ∀ q ∈ S, ArtinAllFieldsProofs.Z.IsLocalSchwartz w fun u => φ q.out * I w (one w a) * (one w b u * chi w (q.out * u)) := fun q _ => by
    have h := localSchwartz_mul_locallyConstant (localSchwartz_one_of_ne_zero b0) ((chi_lc w).comp_continuous (continuous_const_mul q.out))
    exact ⟨h.1.comp (φ q.out * I w (one w a) * ·), h.2.mul_left⟩
  have sF : ArtinAllFieldsProofs.Z.IsLocalSchwartz w (ArtinAllFieldsProofs.Z.fourier w φ) := by
    rw [F]
    exact ⟨(localSchwartz_finset_sum S st).1.comp (sd * ·), (localSchwartz_finset_sum S st).2.mul_left⟩
  have vol : I w (one w a) * I w (one w b) = (Ideal.absNorm w.asIdeal : ℂ) ^ delta w := by
    have h : I w (one w a) * I w (one w b) * I w (one w D) = 1 := by
      rw [← one_mul_one ha b0, ← one_mul_one (mul_ne_zero ha b0) D0, hb,
        show a * (a * D)⁻¹ * D = 1 by field_simp, one_one]
    have vD1 : Valued.v D ≤ 1 := by
      rw [vD, ← WithZero.exp_zero, WithZero.exp_le_exp]
      omega
    have hT : ∀ x, x ∈ ball w D ↔ Valued.v x ≤ WithZero.exp (-(delta w : ℤ)) := fun x => by
      rw [mem_ball, map_mul, map_inv₀, ← vD, inv_mul_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 D0)), mul_one]
    have hd := index_ball (ball_open D) (fun x hx => ((hT x).1 hx).trans (vD ▸ vD1))
    rw [relIndex_ball w (delta w) _ hT] at hd
    push_cast at hd
    exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hd) (h.trans hd.symm)
  funext x
  have l : IsLocallyConstant fun u => chi w (x * u) := (chi_lc w).comp_continuous (continuous_const_mul x)
  rw [fourier_eq sF, F, dec (-x)]
  simp only [mul_assoc sd, Finset.sum_mul]
  rw [I_mul, I_sum (f := fun q u => φ q.out * I w (one w a) * (one w b u * chi w (q.out * u)) * chi w (x * u)) _
    fun q hq => localSchwartz_mul_locallyConstant (st q hq) l, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have e : (fun u => φ q.out * I w (one w a) * (one w b u * chi w (q.out * u)) * chi w (x * u)) =
      fun u => φ q.out * I w (one w a) * (one w b u * chi w ((q.out + x) * u)) := by
    funext u
    rw [add_mul, AddChar.map_add_eq_mul]
    ring
  rw [e, I_mul, key hD b0, one_apply]
  have c : Valued.v ((q.out + x) * b * D) = Valued.v (a⁻¹ * (-x - q.out)) := by
    rw [← Valuation.map_neg Valued.v (a⁻¹ * _), hb]
    congr 1
    field_simp
    ring
  rw [c]
  split_ifs with m
  · linear_combination φ q.out * sd ^ 2 * vol + φ q.out * selfDual_sq (w := w)
  · ring

end ArtinAllFieldsLemmas.LocalFourierInversion

theorem ArtinAllFieldsProofs.Z.X.headFourierInv_holds : ArtinAllFieldsProofs.Z.X.HeadFourierInv := by
  unfold ArtinAllFieldsProofs.Z.X.HeadFourierInv
  intro K _ _ w φ s
  exact ArtinAllFieldsLemmas.LocalFourierInversion.inversion φ s
