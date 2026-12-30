import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.SecondKindRelation.TopWeight

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Filter Topology Multiplicative ProPGrothendieck.SO.C ProPGrothendieck.IR
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open ProPGrothendieck.SO.U (PreservesSubgroupFamily PowerHasSingleRoot FrattiniTowerStep FrattiniTowerIntersection Kb)
open ProPGrothendieck.SO.F (HasGeneralizedWeight lm)
open Subgroup (zpowers)
open MulAut (conj)
open ProPGrothendieck.VirtuallySolubleAction (AdK IsPolynomialAlongLayer)
open ProPGrothendieck.SO.U (t0_op t0_le frattiniTowerStep_succ_le norm_le_of_mem_frattiniTowerStep)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {X : Subgroup Y.Q → Subgroup Y.Q} {O : Subgroup Y.Q} {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]}
theorem j2_s1 (o : IsOpen (O : Set Y.Q)) (pa : IsDualityPairingFamily I) {u : MulAut Y.Q} (hm : HasMultiplier₂ u 1) (ke : IsOpenInvariant u O) {R : Y.Q → Prop}
    (c1 : ∀ g f : Y.Q → ℂ_[p], IsZeroExtendedHom O g → f = g ∘ u - g → f ∘ u = f → (∀ y, R y → f y = 0) → f = 0) {μ : Y.Q} (hμ : μ ∈ O)
    (c3 : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → l ∘ u = l → l μ = 0) (fu : I O μ ∘ u = I O μ) (r : ∀ y, R y → I O μ y = 0) : I O μ = 0 := by
  obtain ⟨i1, i2, i3, -, -⟩ := pa O o
  have ho : ∀ y ∈ O, IsZeroExtendedHom O (I O y) := fun y hy => (i1 _).2 ⟨y, hy, rfl⟩
  by_contra ne
  have hl := isForm_padicComplex_comp (ho μ hμ)
  have l0 : zC p ∘ I O μ ≠ 0 := fun e => ne (funext fun y => zC_injective (by simpa using congrFun e y))
  obtain ⟨h, x, l, -, b⟩ := exists_surface_generators_dual_basis Y o
  obtain ⟨c, c_1, c_2⟩ := j2_sep b hm.1 ke hl fun g hg e => l0 (c1 g _ hg e (by rw [Function.comp_assoc, fu]) fun y hy => by simp [r y hy])
  obtain ⟨lc, hlc⟩ : ∃ lc : Y.Q → ℂ_[p], lc = ∑ j, c j • (zC p ∘ I O (x j)) := ⟨_, rfl⟩
  have hlm : IsZeroExtendedHom O lc := hlc ▸ Ho_of_mem_span (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (isForm_padicComplex_comp (ho _ (x j).2))))
  have ap : ∀ ζ, lc ζ = -∑ j, c j * zC p (I O ζ (x j)) := fun ζ => by
    rw [hlc, Finset.sum_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul, Function.comp_apply, i2, map_neg, mul_neg]
  have inv : lc ∘ u = lc := funext fun ζ => by
    by_cases hζ : ζ ∈ O
    · have k := c_1 _ (isForm_padicComplex_comp (ho (u ζ) ((ke.2 ζ).2 hζ)))
      simp only [Function.comp_apply, i3 u 1 hm ke ζ, Units.val_one, one_mul, mul_sub, Finset.sum_sub_distrib] at k
      rw [Function.comp_apply, ap, ap, sub_eq_zero.1 k]
    · rw [Function.comp_apply, hlm.2.1 _ (mt (ke.2 ζ).1 hζ), hlm.2.1 _ hζ]
  have z := c3 lc hlm inv
  rw [ap, neg_eq_zero] at z
  exact c_2 z
theorem j2_f0 (T : SO.U.IsSubgroupTower X) (dp : TwoFormsKillEachFloor X O) : ∃ f₀ : Y.Q → ℤ_[p], IsZeroExtendedHom O f₀ ∧ f₀ ≠ 0 ∧ (∀ b ∈ X O, f₀ b = 0) ∧ ∀ i, ∀ v ∈ FrattiniTowerStep X O i, (p : ℤ_[p]) ^ i ∣ f₀ v := by
  have hp := (Fact.out : p.Prime)
  have o := dp.1
  obtain ⟨F, li, hF⟩ := dp.2.2 0
  obtain ⟨F1, F2⟩ : IsZeroExtendedHom O (F 0) ∧ ∀ y ∈ X O, F 0 y = 0 := hF 0
  obtain ⟨h, x, l, -, b⟩ := exists_surface_generators_dual_basis Y o
  obtain ⟨i₀, hi₀⟩ : ∃ i, F 0 (x i) ≠ 0 := by
    by_contra! a
    exact li.ne_zero 0 (funext fun y => by rw [b.2 _ F1 y]; simp [a])
  obtain ⟨τ₀, hτ⟩ := Module.Projective.exists_dual_ne_zero ℚ_[p] hi₀
  obtain ⟨M, hM⟩ := (Finset.univ.image fun i => ‖τ₀ (F 0 (x i))‖).exists_le
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt M (show (1 : ℝ) < p from by exact_mod_cast hp.one_lt)
  have pa0 : (0 : ℝ) < (p : ℝ) ^ a := pow_pos (by exact_mod_cast hp.pos) a
  have bd : ∀ i, ‖(p : ℚ_[p]) ^ a * τ₀ (F 0 (x i))‖ ≤ 1 := fun i => by
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_iff₀ pa0, mul_one]
    exact (hM _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))).trans ha.le
  choose r' hr' using fun i => (⟨⟨_, bd i⟩, rfl⟩ : ∃ r : ℤ_[p], (r : ℚ_[p]) = (p : ℚ_[p]) ^ a * τ₀ (F 0 (x i)))
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : Y.Q → ℤ_[p], f₀ = ∑ i, r' i • l i := ⟨_, rfl⟩
  have ho : IsZeroExtendedHom O f₀ := hf₀ ▸ Ho_of_mem_span (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (b.1 i).1))
  have val : ∀ y, ((f₀ y : ℤ_[p]) : ℚ_[p]) = (p : ℚ_[p]) ^ a * τ₀ (F 0 y) := fun y => by
    have e1 : F 0 y = ∑ i, ((l i y : ℤ_[p]) : ℚ_[p]) • F 0 (x i) := by
      have zc : ∀ a : ℤ_[p], zC p a = algebraMap ℚ_[p] ℂ_[p] (a : ℚ_[p]) := fun _ => rfl
      rw [b.2 _ F1 y]
      exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, ← zc, Function.comp_apply]
    rw [e1, map_sum τ₀, Finset.mul_sum, hf₀, Finset.sum_apply]
    change PadicInt.Coe.ringHom (∑ i, (r' i • l i) y) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, Pi.smul_apply, smul_eq_mul, map_mul]
    change (r' i : ℚ_[p]) * (l i y : ℚ_[p]) = _
    rw [hr']
    ring
  have p0 : (p : ℚ_[p]) ^ a ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)
  have kx : ∀ b ∈ X O, f₀ b = 0 := fun y hy => Subtype.ext (by rw [val, F2 y hy, map_zero, mul_zero]; rfl)
  refine ⟨f₀, ho, fun e => mul_ne_zero p0 hτ (by rw [← val, e]; rfl), kx, fun i v hv => ?_⟩
  have k := norm_le_of_mem_frattiniTowerStep T o (isForm_padicComplex_comp ho) (fun y hy => by simp [kx y hy]) (C := 1) (fun v _ => by rw [Function.comp_apply, norm_zC]; exact (f₀ v).norm_le_one) i v hv
  rw [Function.comp_apply, norm_zC, mul_one, inv_pow, ← zpow_natCast, ← zpow_neg] at k
  exact Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 k)
theorem j2_fin {J : Type} [Fintype J] {x : J → Y.Q} {u : MulAut Y.Q} {c : J → ℂ_[p]} (c1 : ∀ g : Y.Q → ℂ_[p], IsZeroExtendedHom O g → ∑ j, c j * (g (u (x j)) - g (x j)) = 0) {f₀ : Y.Q → ℤ_[p]} (c2 : ∑ j, c j * zC p (f₀ (x j)) ≠ 0)
    (xO : ∀ j, x j ∈ O) {n : ℤ_[p]} (ap : ∀ j : ℕ, ∃ m : Y.Q → ℤ_[p], IsZeroExtendedHom O m ∧ ∀ y ∈ O, (p : ℤ_[p]) ^ j ∣ n * f₀ y - (m y - m (u y))) : n = 0 := by
  have hp := (Fact.out : p.Prime)
  by_contra n0
  have A0 : zC p n * ∑ j, c j * zC p (f₀ (x j)) ≠ 0 := mul_ne_zero ((map_ne_zero_iff _ zC_injective).2 n0) c2
  have C0 : (0 : ℝ) < ∑ j, ‖c j‖ + 1 := by positivity
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos (norm_pos_iff.2 A0) C0) (show (p : ℝ)⁻¹ < 1 from inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
  obtain ⟨m, hm, dv⟩ := ap j
  choose e he using fun i => dv (x i) (xO i)
  have k := c1 _ (isForm_padicComplex_comp hm)
  have E : zC p n * ∑ i, c i * zC p (f₀ (x i)) = ∑ i, c i * zC p ((p : ℤ_[p]) ^ j * e i) := by
    simp only [← he, map_sub, map_mul, Function.comp_apply, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum] at k ⊢
    rw [sub_eq_zero.1 k, sub_self, sub_zero]
    exact Finset.sum_congr rfl fun i _ => by ring
  have B : ‖zC p n * ∑ i, c i * zC p (f₀ (x i))‖ ≤ (∑ i, ‖c i‖ + 1) * (p : ℝ)⁻¹ ^ j := by
    rw [E]
    refine (norm_sum_le _ _).trans ?_
    rw [add_mul, Finset.sum_mul]
    refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun i _ => ?_) (by positivity)
    rw [norm_mul, norm_zC, norm_mul, norm_pow, PadicInt.norm_p]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (e i).norm_le_one) (norm_nonneg _)
  rw [lt_div_iff₀ C0] at hj
  linarith
end ProPGrothendieck.SO.A.B
