import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.Orthogonality.EvaluationForm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Growth.NaturalOperators

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Module Filter Topology ProPGrothendieck.SO.C ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.HyperbolicCurves (lg)
open ProPGrothendieck.SO.F (lm)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {U : Subgroup Y.Q} {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]} (pa : IsDualityPairingFamily I) (o : IsOpen (U : Set Y.Q))
include pa o in
theorem pairing_comp_eq_smul {k : MulAut Y.Q} {q : ℤ_[p]ˣ} (h : HasMultiplier₂ k q) (e : IsOpenInvariant k U) (z : Y.Q) : (zC p ∘ I U z) ∘ k = zC p q • (zC p ∘ I U (k⁻¹ z)) := funext fun w => by
  have := (pa U o).2.2.1 k q h e (k⁻¹ z) w
  rw [MulAut.apply_inv_self] at this
  simp [this]
theorem inv_mul_pow_apply_mem₂ {N : Subgroup Y.Q} {κ : MulAut Y.Q} (h : ∀ y, y⁻¹ * κ y ∈ N) (m : ℕ) : ∀ y, y⁻¹ * (κ ^ m) y ∈ N := by
  induction m with
  | zero => intro y; simp
  | succ m i =>
    intro y
    rw [pow_succ, MulAut.mul_apply]
    simpa [mul_assoc] using mul_mem (h y) (i (κ y))
include o in
theorem exists_Ke_pow_prime_pow {k : MulAut Y.Q} (h : IsFrattiniTrivial p k) : ∃ a, ∀ j ≥ a, IsOpenInvariant (k ^ p ^ j) U := by
  obtain ⟨N, -, cr, hN⟩ := exists_lefschetz_ne_zero_near_one o
  have := normal_of_Cr cr
  obtain ⟨n, -, hn, pn⟩ := exists_pow_trivial_on_level (p := p) (Ke_of_Cr cr h.1)
  obtain ⟨a, rfl⟩ := pn (proP_surfaceGroup Y) h
  refine ⟨a, fun j hj => ?_⟩
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [pow_add, pow_mul]
  exact (hN _ (continuous_coe_pow (continuous_coe_pow h.1 _) _) (inv_mul_pow_apply_mem₂ hn _)).2.1
theorem tendsto_prime_pow_zero₂ : Tendsto (fun j : ℕ => (p : ℂ_[p]) ^ j) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rw [← map_natCast (zC p), norm_zC, PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))
variable {W : (Y.Q → ℂ_[p]) →ₗ[ℂ_[p]] (Y.Q → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (ev : ∀ l, IsZeroExtendedHom U l → ∀ z, W l (zC p ∘ I U z) = l z)
include pa o ev
theorem bilinForm_comp_eq_multiplier_mul {k : MulAut Y.Q} {q : ℤ_[p]ˣ} (h : HasMultiplier₂ k q) (e : IsOpenInvariant k U) {l l' : Y.Q → ℂ_[p]} (hl : IsZeroExtendedHom U l) (hl' : IsZeroExtendedHom U l') : W (l ∘ k) (l' ∘ k) = zC p q * W l l' := by
  obtain ⟨n, x, y, hy, sp⟩ := exists_form_eq_sum_smul_pairing pa o
  have a : l' ∘ k = ∑ j, l' (x j) • ((zC p ∘ I U (y j)) ∘ k) := funext fun w => by
    rw [Function.comp_apply, congrFun (sp l' hl') (k w)]
    simp [Finset.sum_apply]
  have b : W l l' = ∑ j, l' (x j) * l (y j) := by
    conv_lhs => rw [sp l' hl']
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, ev _ hl, smul_eq_mul]
  rw [a, b, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, pairing_comp_eq_smul pa o h e, map_smul, ev _ (isForm_comp_of_isOpenInvariant hl h.1 e), Function.comp_apply, MulAut.apply_inv_self]
  simp only [smul_eq_mul]
  ring
variable (ct : ∀ (f g : ℕ → Y.Q → ℂ_[p]) f' g', (∀ y, Tendsto (f · y) atTop (𝓝 (f' y))) → (∀ y, Tendsto (g · y) atTop (𝓝 (g' y))) → Tendsto (fun j => W (f j) (g j)) atTop (𝓝 (W f' g')))
  {G : Subgroup (MulAut Y.Q)} (H : AdK p G)
include ct H
theorem tendsto_similitude_derivative {k : MulAut Y.Q} (m : k ∈ G) (pp : IsFrattiniTrivial p k) {q : ℤ_[p]ˣ} (h : HasMultiplier₂ k q) {l l' : Y.Q → ℂ_[p]} (hl : IsZeroExtendedHom U l) (hl' : IsZeroExtendedHom U l') :
    Tendsto (fun j : ℕ => ((p : ℂ_[p]) ^ j)⁻¹ * (zC p q ^ p ^ j - 1) * W l l') atTop (𝓝 (W (lg k l) l' + W l (lg k l'))) := by
  obtain ⟨a, ha⟩ := exists_Ke_pow_prime_pow o pp
  have t1 := ad_tend H m (growth_property_of_homomorphism H o hl)
  have t2 := ad_tend H m (growth_property_of_homomorphism H o hl')
  have t3 : ∀ y, Tendsto (fun j : ℕ => l' ((k ^ p ^ j) y)) atTop (𝓝 (l' y)) := fun y => by
    have := (tendsto_prime_pow_zero₂.mul (t2 y)).add_const (l' y)
    rw [zero_mul, zero_add] at this
    refine this.congr fun j => ?_
    have p0 : (p : ℂ_[p]) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    rw [mul_inv_cancel_left₀ p0, sub_add_cancel]
  have T := (ct (fun j => ((p : ℂ_[p]) ^ j)⁻¹ • (l ∘ ⇑(k ^ p ^ j) - l)) (fun j => l' ∘ ⇑(k ^ p ^ j)) (lg k l) l' (fun y => t1 y) t3).add
    (ct (fun _ => l) (fun j => ((p : ℂ_[p]) ^ j)⁻¹ • (l' ∘ ⇑(k ^ p ^ j) - l')) l (lg k l') (fun _ => tendsto_const_nhds) (fun y => t2 y))
  refine T.congr' ?_
  filter_upwards [eventually_ge_atTop a] with j hj
  have i := bilinForm_comp_eq_multiplier_mul pa o ev (hasMultiplier_pow h (p ^ j)) (ha j hj) hl hl'
  simp only [map_smul, LinearMap.smul_apply, map_sub, LinearMap.sub_apply, smul_eq_mul]
  rw [i, Units.val_pow_eq_pow_val, map_pow]
  ring
theorem bilinForm_log_add_log_eq_zero {k : MulAut Y.Q} (m : k ∈ G) (pp : IsFrattiniTrivial p k) (h : HasMultiplier₂ k 1) {l l' : Y.Q → ℂ_[p]} (hl : IsZeroExtendedHom U l) (hl' : IsZeroExtendedHom U l') : W (lg k l) l' + W l (lg k l') = 0 := by
  have T := tendsto_similitude_derivative pa o ev ct H m pp h hl hl'
  simp only [Units.val_one, map_one, one_pow, sub_self, mul_zero, zero_mul] at T
  exact tendsto_nhds_unique T tendsto_const_nhds
theorem form_lg_add_form_lg_eq_lm_mul {k : MulAut Y.Q} (m : k ∈ G) (pp : IsFrattiniTrivial p k) {q : ℤ_[p]ˣ} (h : HasMultiplier₂ k q) {l l' : Y.Q → ℂ_[p]} (hl : IsZeroExtendedHom U l) (hl' : IsZeroExtendedHom U l') :
    W (lg k l) l' + W l (lg k l') = lm p (zC p q) * W l l' := by
  have T := tendsto_similitude_derivative pa o ev ct H m pp h hl hl'
  by_cases z : W l l' = 0
  · simp only [z, mul_zero] at T ⊢
    exact tendsto_nhds_unique T tendsto_const_nhds
  · have T' := T.mul_const (W l l')⁻¹
    simp only [mul_inv_cancel_right₀ z] at T'
    have e : lm p (zC p q) = (W (lg k l) l' + W l (lg k l')) * (W l l')⁻¹ := T'.limUnder_eq
    rw [e, inv_mul_cancel_right₀ z]
end ProPGrothendieck.SO.A.B
