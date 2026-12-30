import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.UniversalNorms.IsotropicWeights
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Growth.NaturalOperators
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.TowerIndex

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Filter Topology ProPGrothendieck.SO.C
open ProPGrothendieck.VirtuallySolubleAction (AdK ad_tend)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open ProPGrothendieck.SO.F (lm)
variable {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {U : Subgroup Y.Q} {k : MulAut Y.Q}
theorem eventually_prime_pow_stabilizes_open (pk : IsFrattiniTrivial p k) (o : IsOpen (U : Set Y.Q)) : ∃ a, ∀ n ≥ a, IsOpenInvariant (k ^ p ^ n) U := by
  obtain ⟨N, cr, le⟩ := exists_Cr_subset_of_isOpen Y o (one_mem _)
  have := normal_of_Cr cr
  obtain ⟨b, b0, fb, pw⟩ := exists_pow_trivial_on_level (p := p) (Ke_of_Cr cr pk.1)
  obtain ⟨a, rfl⟩ := pw (proP_surfaceGroup Y) pk
  have it : ∀ (m : ℕ) y, y⁻¹ * ((k ^ p ^ a) ^ m) y ∈ N := fun m => by
    induction m with
    | zero => intro y; simp
    | succ m ih =>
      intro y
      rw [pow_succ, MulAut.mul_apply]
      simpa [mul_assoc] using mul_mem (fb y) (ih ((k ^ p ^ a) y))
  refine ⟨a, fun n hn => ⟨o, fun y => ?_⟩⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add, pow_mul, ← mul_inv_cancel_left y (((k ^ p ^ a) ^ p ^ d) y), U.mul_mem_cancel_right (le (it _ y))]
variable {G : Subgroup (MulAut Y.Q)} (H : AdK p G) (m : k ∈ G) (pk : IsFrattiniTrivial p k) {q : ℤ_[p]ˣ} (hk : HasMultiplier₂ k q) (o : IsOpen (U : Set Y.Q)) {J : Y.Q → Y.Q → ℤ_[p]} (j1 : ∀ y ∈ U, IsZeroExtendedHom U (J y)) (j2 : ∀ y z, J y z = -J z y)
  (j3 : ∀ k q, HasMultiplier₂ k q → IsOpenInvariant k U → ∀ y z, J (k y) (k z) = q * J y z) {h : ℕ} {a b : Fin h → U} {e : ℤ_[p]} (j5 : ∀ y z, J y z = e * ∑ i, (J y (a i) * J z (b i) - J y (b i) * J z (a i)))
include H m pk hk o j1 j2 j3 j5
theorem tendsto_log_pairing_sub {y z} (hy : y ∈ U) (hz : z ∈ U) :
    Tendsto (fun n : ℕ => ((p : ℂ_[p]) ^ n)⁻¹ * (zC p q ^ p ^ n - 1) * zC p (J y z)) atTop (𝓝 (lg k (zC p ∘ J y) z - lg k (zC p ∘ J z) y)) := by
  have t : ∀ a ∈ U, ∀ w, Tendsto (fun n : ℕ => ((p : ℂ_[p]) ^ n)⁻¹ * (zC p (J a ((k ^ p ^ n) w)) - zC p (J a w))) atTop (𝓝 (lg k (zC p ∘ J a) w)) := fun a ha w =>
    ad_tend H m (growth_property_of_homomorphism H o (isForm_padicComplex_comp (j1 a ha))) w
  have p0 : Tendsto (fun n : ℕ => (p : ℂ_[p]) ^ n) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rw [← map_natCast (zC p), norm_zC]; exact Padic.norm_p_lt_one)
  have T := ((t y hy z).sub (t z hz y)).add ((p0.const_mul (zC p e)).mul (tendsto_finsetSum Finset.univ fun i _ => ((t _ (a i).2 y).mul (t _ (b i).2 z)).sub ((t _ (b i).2 y).mul (t _ (a i).2 z))))
  rw [mul_zero, zero_mul, add_zero] at T
  obtain ⟨n0, ke⟩ := eventually_prime_pow_stabilizes_open pk o
  refine T.congr' ((eventually_ge_atTop n0).mono fun n hn => ?_)
  have K := ke n hn
  have hq := hasMultiplier_pow hk (p ^ n)
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = k ^ p ^ n := ⟨_, rfl⟩
  rw [← hκ] at K hq
  simp only [← hκ]
  have P : (p : ℂ_[p]) ^ n * ((p : ℂ_[p]) ^ n)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.1.ne_zero))
  have y' := (K.2 y).2 hy
  have z' := (K.2 z).2 hz
  have ad : ∀ a ∈ U, ∀ w ∈ U, J a (κ w * w⁻¹) = J a (κ w) - J a w := fun a ha w hw => by
    have := (j1 a ha).2.2 (κ w * w⁻¹) (mul_mem ((K.2 w).2 hw) (inv_mem hw)) w hw
    rw [inv_mul_cancel_right] at this
    linear_combination -this
  have dy := mul_mem y' (inv_mem hy)
  have dz := mul_mem z' (inv_mem hz)
  have e1 : J (κ y) (κ z) = J (κ y) (κ z * z⁻¹) + J (κ y) z := by
    have := (j1 _ y').2.2 (κ z * z⁻¹) dz z hz
    rwa [inv_mul_cancel_right] at this
  have e2 : ∀ w ∈ U, J (κ y) w = J (κ y * y⁻¹) w + J y w := fun w hw => by
    rw [j2 (κ y) w, j2 (κ y * y⁻¹) w, j2 y w, ad w hw y hy]; ring
  have e4 : ∀ c : U, ∀ w ∈ U, J (κ w * w⁻¹) c = -(J c (κ w) - J c w) := fun c w hw => by rw [j2, ad _ c.2 w hw]
  have key : ((q ^ p ^ n : ℤ_[p]ˣ) : ℤ_[p]) * J y z = J y z + (J y (κ z) - J y z) - (J z (κ y) - J z y) +
      e * ∑ i, ((J (a i) (κ y) - J (a i) y) * (J (b i) (κ z) - J (b i) z) - (J (b i) (κ y) - J (b i) y) * (J (a i) (κ z) - J (a i) z)) := by
    rw [← j3 κ _ hq K y z, e1, e2 _ dz, e2 z hz, j5 (κ y * y⁻¹) (κ z * z⁻¹), ad y hy z hz, j2 (κ y * y⁻¹) z, ad z hz y hy]
    simp only [e4 _ y hy, e4 _ z hz]
    rw [Finset.sum_congr rfl fun i _ => show -(J (a i) (κ y) - J (a i) y) * -(J (b i) (κ z) - J (b i) z) - -(J (b i) (κ y) - J (b i) y) * -(J (a i) (κ z) - J (a i) z) =
      (J (a i) (κ y) - J (a i) y) * (J (b i) (κ z) - J (b i) z) - (J (b i) (κ y) - J (b i) y) * (J (a i) (κ z) - J (a i) z) by ring]
    ring
  have key' := congrArg (zC p) key
  simp only [map_add, map_sub, map_mul, map_sum, Units.val_pow_eq_pow_val, map_pow] at key'
  obtain ⟨Sg, hSg⟩ : ∃ Sg, Sg = ∑ i, ((zC p (J (a i) (κ y)) - zC p (J (a i) y)) * (zC p (J (b i) (κ z)) - zC p (J (b i) z)) - (zC p (J (b i) (κ y)) - zC p (J (b i) y)) * (zC p (J (a i) (κ z)) - zC p (J (a i) z))) := ⟨_, rfl⟩
  rw [← hSg] at key'
  rw [show ∑ i, (((p : ℂ_[p]) ^ n)⁻¹ * (zC p (J (a i) (κ y)) - zC p (J (a i) y)) * (((p : ℂ_[p]) ^ n)⁻¹ * (zC p (J (b i) (κ z)) - zC p (J (b i) z))) -
      ((p : ℂ_[p]) ^ n)⁻¹ * (zC p (J (b i) (κ y)) - zC p (J (b i) y)) * (((p : ℂ_[p]) ^ n)⁻¹ * (zC p (J (a i) (κ z)) - zC p (J (a i) z)))) = ((p : ℂ_[p]) ^ n)⁻¹ * ((p : ℂ_[p]) ^ n)⁻¹ * Sg by
    rw [hSg, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring]
  linear_combination (-((p : ℂ_[p]) ^ n)⁻¹) * key' + (zC p e * ((p : ℂ_[p]) ^ n)⁻¹ * Sg) * P
theorem lg_pairing_sub_eq_lm_mul {y₀ z₀} (h₀ : y₀ ∈ U) (h₁ : z₀ ∈ U) (e₀ : J y₀ z₀ = 1) {y z} (hy : y ∈ U) (hz : z ∈ U) : lg k (zC p ∘ J y) z - lg k (zC p ∘ J z) y = lm p (zC p q) * zC p (J y z) := by
  have c := tendsto_log_pairing_sub H m pk hk o j1 j2 j3 j5 h₀ h₁
  simp only [e₀, map_one, mul_one] at c
  rw [show lm p (zC p q) = _ from c.limUnder_eq]
  exact tendsto_nhds_unique (tendsto_log_pairing_sub H m pk hk o j1 j2 j3 j5 hy hz) (c.mul_const _)
end ProPGrothendieck.SO.A.B
