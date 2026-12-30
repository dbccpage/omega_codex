import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.GenericPoint.TwistedDifference
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.GenericPoint.CharacterDerivative

noncomputable section
namespace ProPGrothendieck.SO.F
open PowerSeries ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Filter Topology
open scoped MvPowerSeries.WithPiTopology
theorem apply_iterate_eq_binomial_sum {V R : Type} [CommRing R] {τ σ : R} (h : σ * τ = 1) (κ : V → V) {M : ℕ} (S : Set V) (s : ∀ y ∈ S, κ y ∈ S) (N : ℕ) : ∀ c : V → R, (∀ y ∈ S, (twistedDifferenceAlong τ κ)^[M + 1] c y = 0) → ∀ y ∈ S,
    c (κ^[N] y) = σ ^ N * (c y + ∑ i ∈ Finset.range M, (N.choose (i + 1) : R) * (twistedDifferenceAlong τ κ)^[i + 1] c y) := by
  induction N with
  | zero => simp
  | succ N a =>
    intro c z y m
    have e : ∀ i, (twistedDifferenceAlong τ κ)^[i] c (κ y) = σ * ((twistedDifferenceAlong τ κ)^[i] c y + (twistedDifferenceAlong τ κ)^[i + 1] c y) := fun i => by
      rw [Function.iterate_succ_apply', twistedDifferenceAlong, Pi.sub_apply, add_sub_cancel, Pi.smul_apply, smul_eq_mul, ← mul_assoc, h, one_mul]; rfl
    have f := (Finset.sum_range_succ' (fun i => (N.choose i : R) * (twistedDifferenceAlong τ κ)^[i + 1] c y) M).symm.trans (Finset.sum_range_succ ..)
    rw [z y m, Nat.choose_zero_right] at f
    rw [Function.iterate_succ_apply, a c z _ (s y m), show c (κ y) = _ from e 0]
    simp only [e, Nat.choose_succ_succ', Nat.cast_add, add_mul, mul_add, Finset.sum_add_distrib, mul_left_comm _ σ, ← Finset.mul_sum, Function.iterate_zero_apply]
    linear_combination σ ^ N * σ * f
theorem genericLogarithm_holds : GLg := by
  intro p _ Q _ _ _ _ _ _ U h z χ ψ x ev _ hP uv cr _ he m hx _ _ k κ t M g e c hc n y u
  obtain ⟨N, o⟩ : ∃ N, ψ t ^ p ^ N = 1 := (le_ord (ub_of_uv hP uv) m m).imp fun _ a => DFunLike.congr_fun a.1 t
  have s : ∀ y ∈ commutator U, κ y ∈ commutator U := fun y a => Subgroup.commutator_mono le_top le_top ((map_commutator_eq _ κ).le ⟨y, a, rfl⟩)
  have a := waD_of_character_powers o (x t) (fun n => ev (χ t) ^ p ^ n) fun n => by rw [he, smul_pow, ← map_pow (rescale _), exp_pow_eq_rescale_exp, rescale_rescale, Nat.cast_pow]
  have b : hasPrimePowerDerivative p (fun n => c y + ∑ i ∈ Finset.range M, ((p ^ n).choose (i + 1) : ℂ_[p]⟦X⟧) * (twistedDifferenceAlong (ev (χ t⁻¹)) κ)^[i + 1] c y) (c y) _ :=
    (tendsto_finsetSum (Finset.range M) fun i _ => (tendsto_inv_pow_mul_choose_prime_pow (p := p) i).smul_const ((twistedDifferenceAlong (ev (χ t⁻¹)) κ)^[i + 1] c y)).congr fun n => by
      simp only [add_sub_cancel_left, Finset.smul_sum, mul_smul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  refine (tendsto_nhds_unique (le_t1 uv.1 cr m (fun t => (congrArg _ (he t)).trans (by rw [← coeff_zero_eq_constantCoeff_apply, map_smul, coeff_rescale]; simp)) hc g y) ((a.mul b).congr fun j => ?_)).trans (by rw [one_mul, smul_mul_assoc]; rfl)
  have : ∀ N : ℕ, (k ^ N) y = κ^[N] y := fun N => by
    induction N with
    | zero => rfl
    | succ N i => rw [pow_succ', MulAut.mul_apply, i, Function.iterate_succ_apply', e]
  rw [this, lex_in, lex_in, one_mul, apply_iterate_eq_binomial_sum (σ := ev (χ t)) (τ := ev (χ t⁻¹)) (M := M) (by rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]) κ _ s _ c (fun y a => by
    rw [Function.iterate_succ_apply']; exact sub_eq_zero.2 ((mul_eq_zero_of_right _ (n _ (s y a))).trans (n y a).symm)) y u]
end ProPGrothendieck.SO.F
