import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LineCoordinates.LogarithmDiscs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LineCoordinates.DominantCoefficient

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineCoordinates
open PowerSeries Filter Topology AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC]

theorem c1_assoc {z w : PowerSeries CC} (hz : constantCoeff z = 0) (hw : constantCoeff w = 0)
    (f : PowerSeries CC) : subst w (f.subst z) = f.subst (z.subst w) :=
  subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hz) (HasSubst.of_constantCoeff_zero' hw) f

theorem c1_cancel {z w : PowerSeries CC} (hz : constantCoeff z = 0) (hw : constantCoeff w = 0)
    (e : z.subst w = X) (f : PowerSeries CC) : subst w (f.subst z) = f := by
  rw [c1_assoc hz hw, e, X_subst]

theorem c1_inv {Z : PowerSeries CC} (h0 : constantCoeff Z = 0) (h1 : coeff 1 Z ≠ 0) :
    ∃ W : PowerSeries CC, constantCoeff W = 0 ∧ Z.subst W = X ∧ W.subst Z = X :=
  ⟨substInvOfIsUnit Z h1.isUnit, constantCoeff_substInvOfIsUnit _ _, subst_substInvOfIsUnit_right Z h0 _,
    subst_substInvOfIsUnit_left Z h0 _⟩

theorem c1_subst_sum {z : PowerSeries CC} (hz : constantCoeff z = 0) {ι : Type} (s : Finset ι)
    (f : ι → PowerSeries CC) : (∑ i ∈ s, f i).subst z = ∑ i ∈ s, (f i).subst z := by
  rw [← coe_substAlgHom (HasSubst.of_constantCoeff_zero' hz), map_sum]

theorem c1_le_X {ρ : ℝ} (h : 0 ≤ ρ) : BoundedOnClosedDisc ρ (X : PowerSeries CC) ρ := c1_le_iff.2 ⟨isRestricted_powerSeries_X ρ, c1_bd_X h⟩

variable [IsUltrametricDist CC] [CharZero CC]
  {h : ℕ} {io : ℂ_[p] →+* CC} {β : Fin (0 + 1) → (Fin h → ℤ_[p]) → CC}

structure isLineLogarithm (β : Fin (0 + 1) → (Fin h → ℤ_[p]) → CC) (l li : PowerSeries CC) : Prop where
  zero : constantCoeff l = 0
  zero' : constantCoeff li = 0
  ri : l.subst li = X
  le : li.subst l = X
  conv : ∀ η : ℝ, 0 < η → η < 1 → IsRestricted η l
  int : ∀ a n, ‖coeff n (e1 l (β 0 a))‖ ≤ 1
  cl : ∀ z : PowerSeries CC, constantCoeff z = 0 →
    (∀ a n, ‖coeff n (PowerSeries.subst z (e1 l (β 0 a)))‖ ≤ 1) → IsIntegralNoConstantTerm z

variable {l li Z W : PowerSeries CC} {r : ℝ}

omit [IsUltrametricDist CC] in
theorem c1_e_le (L : isLineLogarithm β l li) (a : Fin h → ℤ_[p]) {η : ℝ} (h0 : 0 < η) (h1 : η < 1) :
    BoundedOnClosedDisc η ((es (β 0 a)).subst l) 1 := by
  have : coeffBoundedAtRadius 1 ((es (β 0 a)).subst l) 1 := fun n => by simpa [e1] using L.int a n
  exact c1_le_iff.2 ⟨isRestricted_of_coeffBoundedAtRadius this h0.le h1, c1_bd_mono_r this h0.le h1.le⟩

omit [IsUltrametricDist CC] in
theorem c1_cl (L : isLineLogarithm β l li) {z : PowerSeries CC} (hz : constantCoeff z = 0)
    (hb : ∀ a, coeffBoundedAtRadius 1 ((es (β 0 a)).subst z) 1) : coeffBoundedAtRadius 1 (li.subst z) 1 := by
  have h0 : constantCoeff (li.subst z) = 0 := by rw [c1_cc_subst hz, L.zero']
  suffices hh : IsIntegralNoConstantTerm (li.subst z) from fun n => by simpa using hh.2 n
  refine L.cl _ h0 fun a n => ?_
  rw [e1, ← c1_assoc L.zero' hz, c1_cancel L.zero L.zero' L.ri]
  simpa using hb a n

omit [IsUltrametricDist CC] [CharZero CC] in
theorem c1_down (D : c1Disc β r Z) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : PowerSeries CC) (K : ℝ), BoundedOnClosedDisc 1 g K → oneVariableExpSumBound β r (g.subst Z) (C * K) := by
  obtain ⟨C, hC⟩ := D.down
  exact ⟨max C 0, le_max_right _ _, fun g K hg => HLe_mono (hC g K hg)
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (c1_bd_nn hg.2))⟩

omit [IsUltrametricDist CC] in
theorem c1_x_int (L : isLineLogarithm β l li) (D : c1Disc β r Z) (hW : constantCoeff W = 0) (e : Z.subst W = X) :
    coeffBoundedAtRadius 1 (li.subst W) 1 := by
  refine c1_cl L hW fun a => ?_
  have h1 : BoundedOnClosedDisc r (1 : PowerSeries CC) 1 := c1_le_iff.2 ⟨isRestricted_one r, c1_bd_one r⟩
  obtain ⟨g, hg, e'⟩ := D.up _ 1 zero_le_one (oneVariableExpSumBound_expSeries_mul a h1)
  rw [mul_one] at e'
  rw [e', c1_cancel D.zero hW e]; exact hg.2

theorem c1_approx (L : isLineLogarithm β l li) (hr : 0 ≤ r) (D : c1Disc β r Z) {ε : ℝ} (hε : 0 < ε) :
    ∃ P e : PowerSeries CC, (∀ η : ℝ, 0 < η → η < 1 → IsRestricted η P) ∧ BoundedOnClosedDisc 1 e ε ∧
      Z = P.subst li + e.subst Z := by
  obtain ⟨C, hC⟩ := D.down
  have h1 := hC X 1 (c1_le_X zero_le_one)
  rw [subst_X (HasSubst.of_constantCoeff_zero' D.zero)] at h1
  obtain ⟨T, g, e, hg⟩ := oneVariableExpSumBound_decomposition h1
  choose! P t hP ht using fun a (ha : a ∈ T) => c1_trunc (c1_le_iff.1 (hg a ha)).1 hε
  obtain ⟨e', he', h2⟩ := D.up _ ε hε.le (oneVariableExpSumBound_sum hr T _ fun a ha => oneVariableExpSumBound_expSeries_mul (a 0) (ht a ha))
  refine ⟨(∑ a ∈ T, es (β 0 (a 0)) * (P a : PowerSeries CC)).subst l, e', fun η h0 h1 => ?_, he', ?_⟩
  · rw [c1_subst_sum L.zero]
    refine Finset.sum_induction _ (IsRestricted η) (fun _ _ => isRestricted.add η) (isRestricted_zero η)
      fun a _ => ?_
    rw [subst_mul (HasSubst.of_constantCoeff_zero' L.zero)]
    exact isRestricted.mul η (c1_le_iff.1 (c1_e_le L _ h0 h1)).1 (isRestricted_polynomial_subst L.zero (L.conv η h0 h1) _)
  · rw [c1_cancel L.zero L.zero' L.ri, ← h2, ← Finset.sum_add_distrib]
    exact e.trans (Finset.sum_congr rfl fun a ha => by rw [hP a ha, mul_add])

variable [CompleteSpace CC] [IsAlgClosed CC]

theorem c1_x_le (hD : OneVariableClosedDisc p) (hL : Lin io β) (L : isLineLogarithm β l li) (hr : 0 ≤ r) (D : c1Disc β r Z)
    (hW : constantCoeff W = 0) (e : Z.subst W = X) : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ BoundedOnClosedDisc 1 (li.subst W) θ := by
  have hp := c1_p_one (p := p)
  obtain ⟨r', hr', hG⟩ := c1_gen_big hL (p * r)
  obtain ⟨Z', D'⟩ := c1_disc hD hL hG
  obtain ⟨W', hW', e1, e2⟩ := c1_inv D'.zero D'.one
  obtain ⟨C, hC0, hC⟩ := c1_down D'
  obtain ⟨θ, g, hθ, hg, eg⟩ := D'.small
  have hs := HasSubst.of_constantCoeff_zero' D'.zero
  have hθ0 : 0 < max θ (1 / 2) := by positivity
  have hθ1 : max θ (1 / 2) < 1 := max_lt hθ (by norm_num)
  have hu : ∀ n : ℕ, BoundedOnClosedDisc 1 ((Z'.subst W) ^ n) (C * max θ (1 / 2) ^ n) := fun n => by
    have a1 := hC _ _ (c1_le_pow zero_le_one (c1_le_X zero_le_one) n)
    have a2 := hC _ _ (c1_le_pow zero_le_one (f := g) ⟨hg.1, c1_bd_mono hg.2 (le_max_left θ (1 / 2))⟩ n)
    rw [subst_pow hs, subst_X hs] at a1
    rw [subst_pow hs, eg, ← map_pow] at a2
    have a3 := oneVariableExpSumBound_mono_radius hr ((le_inv_mul_iff₀ (by positivity)).2 hr') (oneVariableExpSumBound_of_rescale_prime hL hG (by positivity) a1 a2)
    obtain ⟨g', hg', e'⟩ := D.up _ _ (by positivity) a3
    rwa [← subst_pow (HasSubst.of_constantCoeff_zero' hW), e', c1_cancel D.zero hW e]
  have hu1 : IsRestricted 1 (Z'.subst W) := by simpa using (c1_le_iff.1 (hu 1)).1
  have hx := c1_x_int L D' hW' e1
  have hx0 : constantCoeff (li.subst W') = 0 := by rw [c1_cc_subst hW', L.zero']
  refine ⟨_, hθ0, hθ1, ?_⟩
  have : li.subst W = subst (Z'.subst W) (li.subst W') := by
    rw [← c1_assoc D'.zero hW, c1_cancel hW' D'.zero e2]
  rw [this]
  refine c1_le_subst zero_le_one (by rw [c1_cc_subst hW, D'.zero])
    (c1_le_iff.2 ⟨hu1, c1_bd_of_pow one_pos hθ0 hu1 fun n => (hu n).2⟩)
    (c1_le_iff.2 ⟨isRestricted_of_coeffBoundedAtRadius hx hθ0.le hθ1, ?_⟩)
  simpa using c1_bd_small hx hx0 hθ0.le one_pos hθ1.le

structure isLogarithmDiscRadius (β : Fin (0 + 1) → (Fin h → ℤ_[p]) → CC) (l li : PowerSeries CC) (r ρ : ℝ) : Prop where
  pos : 0 < ρ
  lt : ρ < 1
  nrm : ∃ t : CC, ‖t‖ = ρ
  up : ∀ (f : PowerSeries CC) (K : ℝ), 0 ≤ K → oneVariableExpSumBound β r f K → BoundedOnClosedDisc ρ (f.subst l) K
  down : ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : PowerSeries CC) (K : ℝ), BoundedOnClosedDisc ρ g K → oneVariableExpSumBound β r (g.subst li) (C * K)

theorem c1_rad (hD : OneVariableClosedDisc p) (hL : Lin io β) (L : isLineLogarithm β l li) (hr : Gen1 (β 0) r) :
    ∃ ρ, isLogarithmDiscRadius β l li r ρ := by
  obtain ⟨Z, D⟩ := c1_disc hD hL hr
  obtain ⟨W, hW, e1, e2⟩ := c1_inv D.zero D.one
  obtain ⟨θ, hθ0, hθ1, hx⟩ := c1_x_le hD hL L hr.1.le D hW e1
  have hx0 : constantCoeff (li.subst W) = 0 := by rw [c1_cc_subst hW, L.zero']
  have hw0 : constantCoeff (Z.subst l) = 0 := by rw [c1_cc_subst L.zero, D.zero]
  have hs := HasSubst.of_constantCoeff_zero' hx0
  have hwx : subst (li.subst W) (Z.subst l) = X := by
    rw [← c1_assoc L.zero' hW, c1_cancel L.zero L.zero' L.ri, e1]
  have hdom : coeffBoundedAtRadius 1 (li.subst W) ‖coeff 1 (li.subst W)‖ := by
    obtain ⟨P, e, hP, he, h⟩ := c1_approx L hr.1.le D (ε := 1 / 2) (by norm_num)
    obtain ⟨Q, hQ, hQr⟩ := c1_shift hθ0 (hP θ hθ0 hθ1)
    obtain ⟨K, -, hK⟩ := exists_coeffBoundedAtRadius_of_isRestricted hQr
    have hq := c1_le_subst zero_le_one hx0 hx (c1_le_iff.2 ⟨hQr, hK⟩)
    refine c1_dom (c := constantCoeff P) (by norm_num) hx0 (c1_le_iff.1 hx).1 (c1_le_iff.1 hq).1 he.2 ?_
    have h2 := congrArg (subst W) h
    rw [e1, subst_add (HasSubst.of_constantCoeff_zero' hW), c1_cancel D.zero hW e1, c1_assoc L.zero' hW] at h2
    rw [h2]
    congr 1
    conv_lhs => rw [hQ]
    rw [subst_add hs, subst_mul hs, subst_X hs, subst_C]
    rfl
  have hne : coeff 1 (li.subst W) ≠ 0 := fun h => by
    have := c1_c1_subst hx0 (Z.subst l)
    rw [hwx, h] at this; simp at this
  have hpos := norm_pos_iff.2 hne
  have hlt : ‖coeff 1 (li.subst W)‖ < 1 := lt_of_le_of_lt (by simpa using hx.2 1) hθ1
  have hb := c1_bd_inv hx0 hdom hwx
  have hw : BoundedOnClosedDisc ‖coeff 1 (li.subst W)‖ (Z.subst l) 1 := by
    refine c1_le_iff.2 ⟨isRestricted_of_approx hpos.le fun ε hε => ?_, hb⟩
    obtain ⟨P, e, hP, he, h⟩ := c1_approx L hr.1.le D hε
    refine ⟨P, e.subst (Z.subst l), ?_, hP _ hpos hlt, c1_bd_subst hpos.le hw0 hb he.2⟩
    conv_lhs => rw [h]
    rw [subst_add (HasSubst.of_constantCoeff_zero' L.zero), c1_cancel L.zero' L.zero L.le, c1_assoc D.zero L.zero]
  obtain ⟨C, hC0, hC⟩ := c1_down D
  refine ⟨_, hpos, hlt, ⟨_, rfl⟩, fun f K hK hf => ?_, C, hC0, fun g K hg => ?_⟩
  · obtain ⟨g, hg, rfl⟩ := D.up f K hK hf
    rw [c1_assoc D.zero L.zero]
    exact c1_le_subst hpos.le hw0 hw hg
  · have := hC _ _ (c1_le_subst zero_le_one hx0 ⟨hx.1, hdom⟩ hg)
    rwa [c1_assoc hx0 D.zero, c1_cancel hW D.zero e2] at this

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineCoordinates
