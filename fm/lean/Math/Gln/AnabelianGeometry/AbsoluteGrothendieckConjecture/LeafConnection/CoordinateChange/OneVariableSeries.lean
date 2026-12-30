import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CoordinateChange.Substitution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.CoordinatesAndLaws

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateChange₂
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule MvPowerSeries Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {m h : ℕ}

theorem boundedOnClosedDisc_mono {ρ K K' : ℝ} {f : PowerSeries CC} (hf : BoundedOnClosedDisc ρ f K) (hK : K ≤ K') : BoundedOnClosedDisc ρ f K' :=
  ⟨hf.1, fun n => (hf.2 n).trans hK⟩

theorem boundedOnClosedDisc_mul {ρ K L : ℝ} (hρ : 0 ≤ ρ) {f g : PowerSeries CC} (hf : BoundedOnClosedDisc ρ f K) (hg : BoundedOnClosedDisc ρ g L) :
    BoundedOnClosedDisc ρ (f * g) (K * L) := by
  refine boundedOnClosedDisc_of_Le_inVariable (m := 0) (r := fun _ => ρ) (i := 0) ?_
  rw [inVariable_map_mul]
  exact gaussLe_mul (fun _ => hρ) (Le_inVariable_of_boundedOnClosedDisc hf) (Le_inVariable_of_boundedOnClosedDisc hg)

theorem boundedOnClosedDisc_C (ρ : ℝ) (c : CC) : BoundedOnClosedDisc ρ (PowerSeries.C c) ‖c‖ := by
  refine boundedOnClosedDisc_of_Le_inVariable (m := 0) (r := fun _ => ρ) (i := 0) ?_
  rw [inV_C]
  exact gaussLe_C c

theorem boundedOnClosedDisc_X {ρ : ℝ} (hρ : 0 ≤ ρ) : BoundedOnClosedDisc ρ (PowerSeries.X : PowerSeries CC) ρ := by
  refine boundedOnClosedDisc_of_Le_inVariable (m := 0) (r := fun _ => ρ) (i := 0) ?_
  rw [inV_X]
  exact gaussLe_X (fun _ => hρ) 0

theorem boundedOnClosedDisc_subst {ρ ρ' K : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ') {z f : PowerSeries CC}
    (h0 : PowerSeries.constantCoeff z = 0) (hz : BoundedOnClosedDisc ρ' z ρ) (hf : BoundedOnClosedDisc ρ f K) :
    BoundedOnClosedDisc ρ' (PowerSeries.subst z f) K := by
  refine boundedOnClosedDisc_of_Le_inVariable (m := 0) (r := fun _ => ρ') (i := 0) ?_
  have e := coordSubst_inVariable (m := 0) (l := fun _ => z) (fun _ => h0) 0 f
  rw [← e]
  have hf' : HasGaussNormLe (fun _ : Fin (0 + 1) => ρ) (inV 0 f) K := Le_inVariable_of_boundedOnClosedDisc hf
  have hz' : ∀ i : Fin (0 + 1), HasGaussNormLe (fun _ : Fin (0 + 1) => ρ') (inV i z) ρ := fun i => Le_inVariable_of_boundedOnClosedDisc hz
  obtain ⟨h1, h2⟩ := UltrametricPolydiscs.subst_rad (ρ := fun _ : Fin (0 + 1) => ρ) (ρ' := fun _ : Fin (0 + 1) => ρ')
    (fun _ => hρ) (fun _ => hρ') (a := nuZ fun _ => z) (nu_Z_cc fun _ => h0) (fun i => (hz' i).1)
    (fun i => polyradiusGaussNorm_le_of_Le (fun _ => hρ'.le) (hz' i)) hf'.1
  exact Le_of_polyradiusGaussNorm_le h1 (h2.trans (polyradiusGaussNorm_le_of_Le (fun _ => hρ.le) hf'))

theorem boundedOnClosedDisc_of_coeff_le {ρ B : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) {f : PowerSeries CC} (hf : ∀ n, ‖PowerSeries.coeff n f‖ ≤ B) :
    BoundedOnClosedDisc ρ f B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hf 0)
  refine ⟨?_, fun n => ?_⟩
  · have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ hρ1).const_mul B
    rw [mul_zero] at h1
    exact squeeze_zero (fun n => by positivity) (fun n => mul_le_mul_of_nonneg_right (hf n) (by positivity)) h1
  · exact (mul_le_mul (hf n) (pow_le_one₀ hρ hρ1.le) (by positivity) hB).trans_eq (mul_one B)

theorem one_lt_prime_real₇ : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt

variable [CharZero CC] {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC}

theorem generic_zpow_mul_of_genericAtAllScales {r : Fin (m + 1) → ℝ} (hG : GenericAtAllScales β r) (i : Fin (m + 1)) (t : ℤ) : Gen1 (β i) ((p : ℝ) ^ t * r i) :=
  hG t i

theorem generic_pow_mul_of_genericAtAllScales {r : Fin (m + 1) → ℝ} (hG : GenericAtAllScales β r) (i : Fin (m + 1)) (t : ℕ) : Gen1 (β i) ((p : ℝ) ^ t * r i) := by
  simpa only [zpow_natCast] using generic_zpow_mul_of_genericAtAllScales hG i t

theorem radius_pos_of_genericAtAllScales {r : Fin (m + 1) → ℝ} (hG : GenericAtAllScales β r) (i : Fin (m + 1)) : 0 < r i := by
  simpa using (generic_pow_mul_of_genericAtAllScales hG i 0).1

theorem boundedOnClosedDisc_subst_iterate_X (Q : DiscCoordinates β) {r : Fin (m + 1) → ℝ} (hG : GenericAtAllScales β r) (i : Fin (m + 1)) (k : ℕ) (t : ℤ) :
    BoundedOnClosedDisc (Q.ρ i ((p : ℝ) ^ (t + k) * r i)) ((fun f => PowerSeries.subst (Q.pp i) f)^[k] PowerSeries.X)
      (Q.ρ i ((p : ℝ) ^ t * r i)) := by
  have hp : (p : ℝ) ≠ 0 := (zero_lt_one.trans one_lt_prime_real₇).ne'
  induction k with
  | zero => simpa using boundedOnClosedDisc_X (CC := CC) (Q.ρ_pos i _ (generic_zpow_mul_of_genericAtAllScales hG i t)).1.le
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have e : (p : ℝ) ^ (t + (k + 1 : ℕ)) * r i = p * ((p : ℝ) ^ (t + k) * r i) := by
      rw [Nat.cast_succ, ← add_assoc, zpow_add_one₀ hp]; ring
    have g1 := generic_zpow_mul_of_genericAtAllScales hG i (t + (k + 1 : ℕ))
    refine boundedOnClosedDisc_subst (Q.ρ_pos i _ (generic_zpow_mul_of_genericAtAllScales hG i (t + k))).1 (Q.ρ_pos i _ g1).1 (Q.discMulBySeriesIntegral i).1 ?_ ih
    rw [e] at g1 ⊢
    exact Q.discMulBySeriesLe i _ (generic_zpow_mul_of_genericAtAllScales hG i (t + k)) g1

def coordinateSystemGroup (Q : DiscCoordinates β) (r : Fin (m + 1) → ℝ) (hG : GenericAtAllScales β r) : Grp p CC m where
  l := Q.l
  l_zero := Q.l_zero
  l_one := Q.l_one
  l_conv := Q.l_conv
  pp := Q.pp
  mulBySeriesIntegral := Q.discMulBySeriesIntegral
  mulBySeriesLog := Q.discMulBySeriesLog
  ρ i n := Q.ρ i ((p : ℝ) ^ n * r i)
  ρ_pos i n := (Q.ρ_pos i _ (generic_pow_mul_of_genericAtAllScales hG i n)).1
  ρ_lt i n := (Q.ρ_pos i _ (generic_pow_mul_of_genericAtAllScales hG i n)).2.1
  ρ_norm i n := (Q.ρ_pos i _ (generic_pow_mul_of_genericAtAllScales hG i n)).2.2
  ρ_mono i n n' hn := Q.ρ_mono i _ _ (generic_pow_mul_of_genericAtAllScales hG i n) (generic_pow_mul_of_genericAtAllScales hG i n')
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_lt_prime_real₇.le hn) (radius_pos_of_genericAtAllScales hG i).le)
  ρ_lim i := by
    refine tendsto_order.2 ⟨fun η hη => ?_, fun η hη => Eventually.of_forall fun n =>
      (Q.ρ_pos i _ (generic_pow_mul_of_genericAtAllScales hG i n)).2.1.trans hη⟩
    obtain ⟨r0, h0⟩ := Q.ρ_one i ((η + 1) / 2) (by linarith)
    have h1 := (tendsto_pow_atTop_atTop_of_one_lt (one_lt_prime_real₇ (p := p))).atTop_mul_const (radius_pos_of_genericAtAllScales hG i)
    filter_upwards [h1.eventually_ge_atTop r0] with n hn
    exact lt_of_lt_of_le (by linarith) (h0 _ (generic_pow_mul_of_genericAtAllScales hG i n) hn)
  mulBySeriesLe i n := by
    have g1 := generic_pow_mul_of_genericAtAllScales hG i (n + 1)
    have e : (p : ℝ) ^ (n + 1) * r i = p * ((p : ℝ) ^ n * r i) := by ring
    rw [e] at g1 ⊢
    exact Q.discMulBySeriesLe i _ (generic_pow_mul_of_genericAtAllScales hG i n) g1
  exists_pow_small₂ i η hη := by
    obtain ⟨r0, hr0, h0⟩ := Q.ρ_zero i η hη
    have h1 := (tendsto_pow_atTop_atTop_of_one_lt (one_lt_prime_real₇ (p := p))).atTop_mul_const hr0
    obtain ⟨b, hb⟩ := (h1.eventually_ge_atTop (r i)).exists
    refine ⟨b, fun n k hk => ?_⟩
    have h2 := boundedOnClosedDisc_subst_iterate_X Q hG i k ((n : ℤ) - k)
    rw [sub_add_cancel, zpow_natCast] at h2
    refine boundedOnClosedDisc_mono h2 (h0 _ (generic_zpow_mul_of_genericAtAllScales hG i _) ?_)
    have hp : (0 : ℝ) < p := zero_lt_one.trans one_lt_prime_real₇
    calc (p : ℝ) ^ ((n : ℤ) - k) * r i ≤ (p : ℝ) ^ (-(b : ℤ)) * ((p : ℝ) ^ b * r0) :=
          mul_le_mul (zpow_le_zpow_right₀ one_lt_prime_real₇.le (by omega)) hb (radius_pos_of_genericAtAllScales hG i).le (by positivity)
      _ = r0 := by rw [zpow_neg, zpow_natCast, inv_mul_cancel_left₀ (by positivity)]

theorem map_es₂ (γ : CC →+* CC) (y : CC) : PowerSeries.map γ (es y) = es (γ y) := by
  ext n
  simp [es, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]

theorem subst_C_mul_es (c y : CC) {l : PowerSeries CC} (hl : PowerSeries.constantCoeff l = 0) :
    PowerSeries.subst (PowerSeries.C c * l) (es y) = e1 l (c * y) := by
  have hl' := PowerSeries.HasSubst.of_constantCoeff_zero' hl
  have e : es (c * y) = PowerSeries.rescale c (es y) := by
    ext n
    simp [es, PowerSeries.coeff_rescale, mul_pow, mul_assoc]
  rw [e1, e, PowerSeries.rescale_eq_subst, PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.smul_X' c) hl',
    PowerSeries.smul_eq_C_mul, subst_C_mul_X₂ c hl]

theorem coeff_one_subst {z f : PowerSeries CC} (hz : PowerSeries.constantCoeff z = 0) :
    PowerSeries.coeff 1 (PowerSeries.subst z f : PowerSeries CC) = PowerSeries.coeff 1 f * PowerSeries.coeff 1 z := by
  have h1 := congrArg PowerSeries.constantCoeff
    (PowerSeries.derivative_subst (f := f) (PowerSeries.HasSubst.of_constantCoeff_zero' hz))
  have h2 : PowerSeries.constantCoeff (PowerSeries.subst z (PowerSeries.derivative (R := CC) f) : PowerSeries CC) =
      PowerSeries.constantCoeff (PowerSeries.derivative (R := CC) f) :=
    UltrametricPolydiscs.constantCoeff_subst_of_zero (a := fun _ : Unit => z) (fun _ => hz) _
  rw [map_mul, h2] at h1
  simpa [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative] using h1

theorem exists_subst_map_eq_C_mul (Q : DiscCoordinates β) (γ : CC ≃+* CC) (hγ : ∀ x, ‖γ x‖ = ‖x‖) (i : Fin (m + 1)) (c : CC) (hc : ‖c‖ = 1)
    (hA : ∀ a, ∃ a', β i a' = c * γ (β i a)) : ∃ u : PowerSeries CC, (IsIntegralNoConstantTerm u ∧ ‖PowerSeries.coeff 1 u‖ = 1) ∧
      PowerSeries.subst u (PowerSeries.map (γ : CC →+* CC) (Q.l i)) = PowerSeries.C c * Q.l i := by
  have hγ' : ∀ x, ‖γ.symm x‖ = ‖x‖ := fun x => by rw [← hγ, γ.apply_symm_apply]
  have hU : IsUnit (PowerSeries.coeff 1 (Q.l i)) := (Q.l_one i).isUnit
  have hl := PowerSeries.HasSubst.of_constantCoeff_zero' (Q.l_zero i)
  have hcl : PowerSeries.constantCoeff (PowerSeries.C c * Q.l i) = 0 := by simp [Q.l_zero i]
  set y := PowerSeries.map (γ.symm : CC →+* CC) (PowerSeries.C c * Q.l i) with hy
  have hy0 : PowerSeries.constantCoeff y = 0 := constantCoeff_map_eq_zero _ hcl
  have hy' := PowerSeries.HasSubst.of_constantCoeff_zero' hy0
  set z : PowerSeries CC := PowerSeries.subst y ((Q.l i).substInvOfIsUnit hU) with hz
  have hz0 : PowerSeries.constantCoeff z = 0 := PowerSeries.constantCoeff_subst_eq_zero hy0 _ (by simp)
  have hz' := PowerSeries.HasSubst.of_constantCoeff_zero' hz0
  have hlz : PowerSeries.subst z (Q.l i) = y := by
    rw [hz, ← PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.substInvOfIsUnit _ hU) hy',
      PowerSeries.subst_substInvOfIsUnit_right _ (Q.l_zero i), PowerSeries.subst_X hy']
  have hzi : IsIntegralNoConstantTerm z := by
    refine Q.cl i z hz0 fun a n => ?_
    obtain ⟨a', ha'⟩ := hA a
    have e : PowerSeries.subst z (e1 (Q.l i) (β i a)) = PowerSeries.map (γ.symm : CC →+* CC) (e1 (Q.l i) (β i a')) := by
      rw [ha', ← subst_C_mul_es c _ (Q.l_zero i), e1, PowerSeries.subst_comp_subst_apply hl hz', hlz]
      have := PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hcl) (h := (γ.symm : CC →+* CC))
        (es (γ (β i a)))
      rw [map_es₂] at this
      simp only [RingHom.coe_coe, RingEquiv.symm_apply_apply] at this
      exact this.symm
    rw [e, PowerSeries.coeff_map, RingHom.coe_coe, hγ']
    exact Q.coordSeriesIntegral i a' n
  have hu : PowerSeries.subst (PowerSeries.map (γ : CC →+* CC) z) (PowerSeries.map (γ : CC →+* CC) (Q.l i)) =
      PowerSeries.C c * Q.l i := by
    have := PowerSeries.map_subst hz' (h := (γ : CC →+* CC)) (Q.l i)
    rw [hlz] at this
    refine this.symm.trans ?_
    ext n
    change PowerSeries.coeff n (PowerSeries.map (γ : CC →+* CC) y) = _
    rw [hy, PowerSeries.coeff_map, PowerSeries.coeff_map]
    exact γ.apply_symm_apply _
  refine ⟨PowerSeries.map (γ : CC →+* CC) z, ⟨⟨constantCoeff_map_eq_zero _ hz0, fun n => ?_⟩, ?_⟩, hu⟩
  · rw [PowerSeries.coeff_map, RingHom.coe_coe, hγ]
    exact hzi.2 n
  · have h1 := congrArg (fun f => ‖PowerSeries.coeff 1 f‖) hu
    simp only [coeff_one_subst (constantCoeff_map_eq_zero _ hz0), PowerSeries.coeff_C_mul, norm_mul, hc, one_mul] at h1
    rw [PowerSeries.coeff_map, RingHom.coe_coe, hγ] at h1
    exact (mul_right_inj' (norm_ne_zero_iff.2 (Q.l_one i))).1 (h1.trans (mul_one _).symm)

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateChange₂
