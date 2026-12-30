import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CoordinateNorm.DecompositionComparisonKey
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.PartialDerivatives

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ} {io : ℂ_[p] →+* CC}
  {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r r' : Fin (m + 1) → ℝ}

theorem nu_tw_tw {γ γ' : CC →+* CC} {u u' : Fin (m + 1) → CC} (hγ : ∀ x, γ' (γ x) = x)
    (hu : ∀ i, u' i * γ' (u i) = 1) (f : PS m CC) : tw γ' u' (tw γ u f) = f := by
  ext I
  rw [coeff_seriesTwist, coeff_seriesTwist, map_mul, hγ, map_prod, ← mul_assoc, ← Finset.prod_mul_distrib]
  simp only [map_pow, ← mul_pow, hu, one_pow, Finset.prod_const_one, one_mul]

theorem nu_Le_tw {γ : CC →+* CC} (hγ : ∀ x, ‖γ x‖ = ‖x‖) {u : Fin (m + 1) → CC}
    (hu : ∀ i, r' i * ‖u i‖ = r i) {g : PS m CC} {K : ℝ} (hg : HasGaussNormLe r g K) : HasGaussNormLe r' (tw γ u g) K := by
  have e : ∀ I : Fin (m + 1) →₀ ℕ,
      ‖coeff I (tw γ u g)‖ * ∏ i, r' i ^ I i = ‖coeff I g‖ * ∏ i, r i ^ I i := fun I => by
    rw [coeff_seriesTwist, norm_mul, hγ, norm_prod, mul_right_comm, ← Finset.prod_mul_distrib, mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [norm_pow, ← mul_pow, mul_comm, hu]
  refine ⟨?_, fun I => by rw [e]; exact hg.2 I⟩
  have h1 := hg.1
  unfold IsRestricted at h1 ⊢
  simpa only [finsupp_prod_pow_eq_prod, e] using h1

theorem nu_beta_smul (lin : ∀ i a, β i a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β i (Pi.single l 1))
    (i : Fin (m + 1)) (t : ℤ_[p]) (a : Fin h → ℤ_[p]) : β i (t • a) = io (GaussFieldAbelConverse.zc p t) * β i a := by
  rw [lin i (t • a), lin i a, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp [mul_assoc]

theorem linear_form_prime_pow_smul (lin : ∀ i a, β i a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β i (Pi.single l 1))
    (i : Fin (m + 1)) (k : ℕ) (a : Fin h → ℤ_[p]) : β i (((p : ℤ_[p]) ^ k) • a) = (p : CC) ^ k * β i a := by
  rw [nu_beta_smul lin, map_pow, map_pow, map_natCast, map_natCast]

variable [IsUltrametricDist CC] [CharZero CC]

theorem nu_norm_p (hio : ∀ x, ‖io x‖ = ‖x‖) : ‖(p : CC)‖ = (p : ℝ)⁻¹ := by
  rw [W71.Fn.fn_padic io hio p, padicNorm.padicNorm_p_of_prime]
  simp

theorem nu_p_ne (hio : ∀ x, ‖io x‖ = ‖x‖) : (p : CC) ≠ 0 := by
  rw [← norm_pos_iff, nu_norm_p hio]
  exact inv_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)

theorem scaledRadius_mul_norm_prime_pow (hio : ∀ x, ‖io x‖ = ‖x‖) (k : ℕ) (i : Fin (m + 1)) :
    pr p k r i * ‖(p : CC) ^ k‖ = r i := by
  have : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [norm_pow, nu_norm_p hio, pr, zpow_natCast, inv_pow]
  field_simp

theorem radius_mul_norm_inv_prime_pow (hio : ∀ x, ‖io x‖ = ‖x‖) (k : ℕ) (i : Fin (m + 1)) :
    r i * ‖((p : CC) ^ k)⁻¹‖ = pr p k r i := by
  rw [norm_inv, norm_pow, nu_norm_p hio, pr, zpow_natCast, inv_pow, inv_inv, mul_comm]

theorem DLe_twist (hr : ∀ i, 0 ≤ r' i) {γ : CC →+* CC} (hγ : ∀ x, ‖γ x‖ = ‖x‖) {u : Fin (m + 1) → CC}
    (hu : ∀ i, r' i * ‖u i‖ = r i) (q : (Fin h → ℤ_[p]) → Fin h → ℤ_[p])
    (hq : ∀ i a, β i (q a) = u i * γ (β i a)) {f : PS m CC} {K : ℝ} (hK : 0 ≤ K)
    (hf : DLe β Set.univ r f K) : DLe β Set.univ r' (tw γ u f) K := by
  obtain ⟨T, g, -, rfl, hg⟩ := hf
  rw [← seriesTwistRingHom_apply, map_sum]
  refine Finset.sum_induction _ (fun f => DLe β Set.univ r' f K)
    (fun _ _ h1 h2 => by simpa using DLe_add_max hr hK hK h1 h2) DLe_zero_series fun a ha => ?_
  rw [map_mul, seriesTwistRingHom_apply, seriesTwistRingHom_apply, br, twist_expSeries]
  simp only [← hq]
  exact DLe_bracket_mul (Set.mem_univ (q a)) (nu_Le_tw hγ hu (hg a ha))

theorem HLe_twist (hr : ∀ i, 0 ≤ r' i) {γ : CC →+* CC} (hγ : ∀ x, ‖γ x‖ = ‖x‖) {u : Fin (m + 1) → CC}
    (hu : ∀ i, r' i * ‖u i‖ = r i) (q : (Fin h → ℤ_[p]) → Fin h → ℤ_[p])
    (hq : ∀ i a, β i (q a) = u i * γ (β i a)) {f : PS m CC} {K : ℝ}
    (hf : HLe β r f K) : HLe β r' (tw γ u f) K := by
  obtain ⟨T, g, rfl, hg⟩ := hf
  rw [← seriesTwistRingHom_apply, map_sum]
  refine Finset.sum_induction _ (fun f => HLe β r' f K)
    (fun _ _ h1 h2 => by simpa using HLe_add hr h1 h2) HLe_zero fun a ha => ?_
  rw [map_mul, seriesTwistRingHom_apply, seriesTwistRingHom_apply, twist_expSeries]
  simp only [← hq]
  exact HLe_ex (fun i => q (a i)) (nu_Le_tw hγ hu (hg a ha))

theorem HLe_scale (hio : ∀ x, ‖io x‖ = ‖x‖)
    (lin : ∀ i a, β i a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β i (Pi.single l 1)) (k : ℕ) (hr : ∀ i, 0 ≤ pr p k r i)
    {f : PS m CC} {K : ℝ} (hf : HLe β r f K) : HLe β (pr p k r) (sc p k f) K :=
  HLe_twist (γ := RingHom.id CC) hr (fun _ => rfl) (scaledRadius_mul_norm_prime_pow hio k) (fun a => ((p : ℤ_[p]) ^ k) • a)
    (fun i a => linear_form_prime_pow_smul lin i k a) hf

theorem DLe_scale (hio : ∀ x, ‖io x‖ = ‖x‖)
    (lin : ∀ i a, β i a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β i (Pi.single l 1)) (k : ℕ) (hr : ∀ i, 0 ≤ pr p k r i)
    {f : PS m CC} {K : ℝ} (hK : 0 ≤ K) (hf : DLe β Set.univ r f K) : DLe β Set.univ (pr p k r) (sc p k f) K :=
  DLe_twist (γ := RingHom.id CC) hr (fun _ => rfl) (scaledRadius_mul_norm_prime_pow hio k) (fun a => ((p : ℤ_[p]) ^ k) • a)
    (fun i a => linear_form_prime_pow_smul lin i k a) hK hf

theorem HLe_of_HLe_scale (hio : ∀ x, ‖io x‖ = ‖x‖)
    (lin : ∀ i a, β i a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β i (Pi.single l 1)) (k : ℕ) (hr : ∀ i, 0 ≤ r i)
    (hG : Gen β (pr p k r)) {f : PS m CC} (hf : f ∈ HolomorphicFunctions β r) {K : ℝ}
    (hH : HLe β (pr p k r) (sc p k f) K) : HLe β r f K := by
  obtain ⟨K0, T, g, rfl, hg⟩ := hf
  have hp : ((p : CC) ^ k) ≠ 0 := pow_ne_zero k (nu_p_ne hio)
  let U : PS m CC →+* PS m CC := seriesTwistRingHom (RingHom.id CC) fun _ => ((p : CC) ^ k)⁻¹
  have hU : ∀ f, U (sc p k f) = f := fun f =>
    nu_tw_tw (γ := RingHom.id CC) (γ' := RingHom.id CC) (fun _ => rfl) (fun _ => inv_mul_cancel₀ hp) f
  have e1 : ∀ a : Fin (m + 1) → Fin h → ℤ_[p], sc p k (ex fun i => β i (a i)) =
      ex fun i => β i (((p : ℤ_[p]) ^ k) • a i) := fun a => by
    rw [sc, twist_expSeries]
    simp only [linear_form_prime_pow_smul lin, RingHom.id_apply]
  have e : sc p k (∑ a ∈ T, ex (fun i => β i (a i)) * g a) =
      ∑ a ∈ T, ex (fun i => β i (((p : ℤ_[p]) ^ k) • a i)) * sc p k (g a) := by
    rw [sc, ← seriesTwistRingHom_apply, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_mul, ← e1]; rfl
  rw [← hU (∑ a ∈ T, ex (fun i => β i (a i)) * g a)]
  rw [e] at hH ⊢
  refine nu_key hio lin hG T (fun a i => ((p : ℤ_[p]) ^ k) • a i) (fun a => sc p k (g a))
    (fun a ha => (nu_Le_tw (γ := RingHom.id CC) (fun _ => rfl) (scaledRadius_mul_norm_prime_pow hio k) (hg a ha)).1) hH
    (fun v => HLe β r (U v) K) (by rw [map_zero]; exact HLe_zero)
    (fun u v hu hv => by rw [map_add]; simpa using HLe_add hr hu hv) fun a _ v hv => ?_
  show HLe β r (U _) K
  rw [map_mul, ← e1, hU]
  exact HLe_ex a (nu_Le_tw (γ := RingHom.id CC) (fun _ => rfl) (radius_mul_norm_inv_prime_pow hio k) hv)

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm
