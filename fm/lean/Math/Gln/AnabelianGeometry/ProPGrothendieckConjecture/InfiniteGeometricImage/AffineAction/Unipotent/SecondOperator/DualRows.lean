import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.SecondOperator.DualSums
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Weights.Coproduct
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.LimitsOfSolutions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.CocycleDerivative

noncomputable section
namespace ProPGrothendieck.SO.A.U
open PowerSeries ProPGrothendieck.SO.F ProPGrothendieck.SO.P ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Filter Topology Module Submodule
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SurfaceGroupOuterActions (IteratedDifference₂)
open ProPGrothendieck.HyperbolicCurves (lg)
open scoped Classical MvPowerSeries.WithPiTopology
theorem Jc_xt {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {U : Subgroup Y.Q} (o : IsOpen (U : Set Y.Q)) {E c : U → PolynomialPowerSeries ℂ_[p]⟦X⟧} (m : c ∈ PlaneCocycles E) (e1 : E 1 = 1) (e : ∀ y, HasOrderAtLeast 1 (E y - 1)) {i n j N} (h : i + j ≤ N) : IsLowDegreeFunction U (N + 2) (xt i n j c) := by
  have ⟨c1, c2⟩ := mem_planeCocycles_iff.1 m
  refine ⟨continuous_extension_by_zero o (continuous_iff_continuous_cf.1 c1 i n j), fun y => extendByZero_apply_of_not_mem₂ i n j, (extendByZero_apply_coe₂ i n j 1).trans (by rw [show c 1 = 0 by simpa [e1] using c2 1 1, polynomialPowerSeries_coeff_zero]), fun l a m => ?_⟩
  obtain ⟨f, g, s, r, q⟩ : ∃ f g : PolynomialPowerSeries ℂ_[p]⟦X⟧, HasOrderAtLeast (l.length - 1) f ∧ HasOrderAtLeast l.length g ∧ IteratedDifference₂ l (xt i n j c) = xt i n j fun y => f + g * c y := by
    clear a
    induction l with
    | nil => exact ⟨0, 1, nofun, nofun, by simp [IteratedDifference₂]⟩
    | cons u l ih =>
      obtain ⟨f, g, -, s, a⟩ := ih fun y a => m y (by simp [a])
      have u1 := m u (by simp)
      refine ⟨g * c ⟨u, u1⟩, g * (E ⟨u, u1⟩ - 1), (oI _ _).mul_mem_right _ s, s.mul (e _), funext fun y => ?_⟩
      simp only [IteratedDifference₂, a]
      by_cases v : y ∈ U
      · lift y to U using v
        rw [extendByZero_apply_coe₂, extendByZero_apply_coe₂, show u * y = ↑(⟨u, u1⟩ * y : U) from rfl, extendByZero_apply_coe₂, ← polynomialPowerSeries_coeff_sub, c2]
        congr 1; ring
      · rw [extendByZero_apply_of_not_mem₂ _ _ _ v, extendByZero_apply_of_not_mem₂ _ _ _ v, extendByZero_apply_of_not_mem₂ _ _ _ (mt (mul_mem_cancel_left u1).1 v), sub_zero]
  rw [q]
  exact lex_ext _ (fun y => (polynomialPowerSeries_coeff_add.trans ((congrArg₂ (· + ·) (s i n j (by omega)) ((oI _ _).mul_mem_right (c y) r i n j (by omega))).trans (add_zero _))).symm) fun _ _ => rfl
theorem exists_dual_projection_killing_high_weights {K X L : Type} [Field K] [AddCommGroup X] [Module K X] [Fintype L] {φ : K →+ ℝ} {Θ : End K X} {g : L → X} (li : LinearIndependent K g) {ω : L → K} {r} (h : ∀ b, φ (ω b) < r) (m : ∀ b, g b ∈ Θ.maxGenEigenspace (ω b)) :
    ∃ π : X →ₗ[K] L → K, (∀ b, π (g b) = Pi.single b 1) ∧ ∀ w, r ≤ φ w → ∀ x ∈ Θ.maxGenEigenspace w, π x = 0 := by
  have d : Disjoint (span K (Set.range g)) (weightAtLeastSubmodule φ Θ r).mkQ.ker := by
    rw [ker_mkQ]
    exact (Θ.independent_maxGenEigenspace.disjoint_biSup_biSup (s := {w | φ w < r}) (t := {w | r ≤ φ w}) (Set.disjoint_left.2 fun w (a : φ w < r) (b : r ≤ φ w) => a.not_ge b)).mono (span_le.2 (by
      rintro _ ⟨b, rfl⟩; exact mem_iSup_of_mem (ω b) (mem_iSup_of_mem (h b) (m b)))) (iSup_le fun w => le_iSup₂_of_le w.1 w.2 le_rfl)
  obtain ⟨π, e⟩ := (Fintype.linearCombination K _).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (linearIndependent_iff_injective_fintypeLinearCombination.1 (li.map d)))
  exact ⟨π ∘ₗ mkQ _, fun b => by simpa using LinearMap.congr_fun e (Pi.single b 1), fun w o x u => by
    rw [LinearMap.comp_apply, mkQ_apply, (Quotient.mk_eq_zero _).2 (show x ∈ weightAtLeastSubmodule φ Θ r from mem_iSup_of_mem (⟨w, o⟩ : {w // r ≤ φ w}) u), map_zero]⟩
set_option maxHeartbeats 800000 in
theorem dualSumRows_holds : DualSumRows := by
  rintro p hp Y G s q U mo ju sm ss hq nm fl cr φ κ - gc - φκ k _ x a _ h z χ - ek mv ⟨⟨hx, -, sx, -, ⟨D, hD⟩, ha⟩, -, -, τ, -, -, -, -, -, -, rfl, -⟩ rfl v J L _ _ c ν u ω N hc hu li
  replace gc := highCochainsStayHigh_holds p Y G s q U mo ju sm ss hq nm fl cr φ (N + 2) (φ (lm p (zC p q))) {f | ∃ i n j, i + j ≤ N ∧ f = xt i n j (PlaneCharacter x a (1 : U →* _) - 1)} {f | ∃ b i n j, i + j ≤ N ∧ f = xt i n j (c b)}
    ((gc _).imp fun _ m => ⟨fun κ o => (m.1 κ o).2.elim (·.trans_le zero_le_one) Eq.le, m.2⟩)
  generalize lm p (zC p q) = e at *
  have φn : ∀ n : ℤ, φ (n * κ) = n := fun n => by rw [← zsmul_eq_mul, map_zsmul, φκ]; simp
  have h1 : (1 : U →* ℂ_[p]) ∈ FiniteOrderCharacters₂ p U := IsLocallyConstant.const 1
  have hA := fun n => (ha n _ rfl).1
  have pp := C.proP_surfaceGroup Y
  obtain ⟨ev, e1, e2, e3⟩ := ev_ex hx hA h1 hD (ub_of_uv pp v)
  have em := Ex_mul (1 : U →* ℂ_[p]) hx hA
  have eo := Ex_one (1 : U →* ℂ_[p]) hx hA
  have ze : PlaneCocycles (PlaneCharacter x a 1) = ContinuousTwistedCocycles (ev.toMonoidHom.comp χ) := congrArg (Submodule.span _) (Set.ext fun c => and_congr continuous_iff_continuous_cf.symm (forall_congr' fun y => e1 y ▸ .rfl))
  choose B hB using fun y : U => show ∃ α, IsSurfaceFoxVector z χ y α from ((t_conj_range_of_uv foxVectorStatement_holds Y.odd pp v).1 ⟨y, trivial⟩).imp fun α o R _ _ _ _ ev c d m => o.1 R ev c (fun y => d y.1) (Submodule.subset_span ⟨(continuous_and_cocycle_of_mem_Zc₂ m).1.comp continuous_subtype_val, fun a b => (continuous_and_cocycle_of_mem_Zc₂ m).2 a.1 b.1⟩)
  let ε : PolynomialPowerSeries ℂ_[p]⟦X⟧ →+* ℂ_[p] := ⟨⟨⟨cf 0 0 0, by simp [cf]⟩, fun _ _ => by simp [polynomialPowerSeries_coeff_mul]⟩, polynomialPowerSeries_coeff_zero, fun _ _ => polynomialPowerSeries_coeff_add⟩
  have f0 : ∀ b (y : U), u b y = ∑ i, cf 0 0 0 (ev (B y i)) * u b (z i) := fun b y => hB y _ (ε.comp ev) ((continuous_cf₂ 0 0 0).comp e2) (fun y => u b y) (subset_span ⟨(hu b).1.1.comp continuous_subtype_val, fun y w => by
    rw [show (ε.comp ev).toMonoidHom.comp χ y = 1 from (congrArg (cf 0 0 0) (e1 y)).trans (by simp [cf_Ex_eq]), one_mul]; exact (hu b).1.2.2 _ y.2 _ w.2⟩)
  replace hB := fun c m y => hB y _ ev e2 c (ze.le m)
  have o1 : ∀ y, HasOrderAtLeast 1 (PlaneCharacter x a (1 : U →* _) y - 1) := fun y i n j l => by
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    rw [polynomialPowerSeries_coeff_sub, cf_Ex_eq]; simp [cf, Polynomial.coeff_one, apply_ite constantCoeff]
  have mE : PlaneCharacter x a (1 : U →* _) - 1 ∈ PlaneCocycles (PlaneCharacter x a 1) := mem_planeCocycles_iff.2 ⟨((e2.comp v.2.2.1).congr e1).sub continuous_const, fun y w => by simp only [Pi.sub_apply, em, Pi.one_apply]; ring⟩
  obtain ⟨d, F, T, iF, hF, td, -⟩ := exists_logarithms_on_level_span_nilpotent (E := Unit) (κ := 1) pp Y.sf continuous_snd (fun _ => (sm 1 G.one_mem).1) (sm 1 G.one_mem).1 (one_mem _) cr (N + 2) fun _ => ⟨1, one_ne_zero, 1, fun f _ => sub_self f⟩
  replace td := td s ss
  generalize T s = Θ at td
  have lF : ∀ x, lg s (F x) = F (Θ x) := fun x => funext fun y => (td x y).limUnder_eq
  have gw : ∀ ω x, x ∈ Θ.maxGenEigenspace ω ↔ HasGeneralizedWeight s ω (F x) := fun ω x => (End.mem_maxGenEigenspace ..).trans (exists_congr fun m => by
    rw [← (Function.Semiconj.iterate_right (f := F) (ga := (Θ - ω • 1 : End ℂ_[p] _)) (gb := fun f => lg s f - ω • f) (fun x => by simp [lF]) m x), map_eq_zero_iff F iF, Module.End.pow_apply])
  have ku : ∀ n y, (s ^ p ^ n) y ∈ U ↔ y ∈ U := fun n => (C.Ke_of_Cr cr (continuous_mulAut_pow ss.1 _)).2
  have ho : ∀ l, IsZeroExtendedHom U l → ∃ x, F x = l := fun l m => (hF l).1 (logarithmCondition_mono (matrixLog_ho m) le_rfl le_add_self)
  have aE : ActsOnCoefficients (lg s) (PlaneCharacter x a (1 : U →* _) - 1) (D0 κ (2 * κ) ∘ (PlaneCharacter x a (1 : U →* _) - 1) - (0 : ℂ_[p]) • (PlaneCharacter x a (1 : U →* _) - 1)) := fun i n j y => by
    have w : ∀ l, IsZeroExtendedHom U l → Tendsto (fun n => ((p : ℂ_[p]) ^ n)⁻¹ * l (y⁻¹ * ⟨_, (ku n y).2 y.2⟩ : U)) atTop (𝓝 (lg s l y)) := fun l m => by
      obtain ⟨w, rfl⟩ := ho l m
      exact lF w ▸ (td w y).congr fun n => congrArg _ (sub_eq_of_eq_add' (by simpa using m.2.2 _ y.2 _ (y⁻¹ * ⟨_, (ku n y).2 y.2⟩ : U).2))
    have := (tendsto_iff_tendsto_cf.1 ((tendsto_inv_smul_Ex_sub_one (t := 1) (A := a) (η := (2 * κ) • a y + (a y).derivative) (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one))
      (fun _ => pow_ne_zero _ (NeZero.ne _)) (.of_forall fun _ => rfl) (w x hx) fun n => by simpa [← twistedBracket_single_one, (ha n _ rfl).2.2] using w _ (hA n)).mul_const (PlaneCharacter x a 1 y)) i n j).congr (f₂ := fun m => ((p : ℂ_[p]) ^ m)⁻¹ *
        (xt i n j (PlaneCharacter x a (1 : U →* _) - 1) ((s ^ p ^ m) y) - xt i n j (PlaneCharacter x a (1 : U →* _) - 1) y.1)) fun m => by
      rw [extendByZero_apply_coe₂, show xt (U := U) i n j _ ((s ^ p ^ m) y) = _ from extendByZero_apply_coe₂ i n j ⟨_, (ku m y).2 y.2⟩, smul_mul_assoc, polynomialPowerSeries_coeff_smul, ← polynomialPowerSeries_coeff_sub, mul_comm (_ - 1), mul_sub, ← em, mul_inv_cancel_left]; simp
    refine .trans ?_ this.limUnder_eq.symm
    rw [← twistedBracket_single_one, sx, Pi.smul_apply, smul_eq_mul, ← (derivations_planeCharacter y).1, zero_smul, sub_zero, Function.comp_apply, ← a0_eq_D0, Pi.sub_apply, map_sub, Pi.one_apply, show a0 κ (2 * κ) 1 = 0 by simpa using a0_mul₂ (α := κ) (β := 2 * κ) 1 1, sub_zero]
  have hi : ∀ b ∈ PlaneCocycles (PlaneCharacter x a 1), ∀ μ, ActsOnCoefficients (lg s) b (D0 κ (2 * κ) ∘ b - μ • b) → ∀ ρ i n j, i + j ≤ N → ρ ≤ i + 2 * j + φ (-μ) → xt i n j b ∈ HighWeightSpan s U (N + 2) φ ρ := fun b m μ w ρ i n j l r => by
    have jc := fun n => Jc_xt (n := n) cr.1 m eo o1 l
    choose g hg using fun n => (hF _).1 ⟨(jc n).1, (jc n).2.2.2⟩
    choose δ hδ using fun i => exists_bound_cf_eq_zero (b (z i)) (j + 1)
    refine subset_span ⟨jc n, ((i + 2 * j : ℤ) * κ + -μ), by rw [map_add, φn]; exact_mod_cast r, hg n ▸ (gw _ _).1 ?_⟩
    refine Nat.decreasingInduction (motive := fun n _ => g n ∈ Θ.maxGenEigenspace _) (fun n _ ih => ?_) ?_ (n.le_add_right (j * D + Finset.univ.sup δ))
    · rw [End.mem_maxGenEigenspace] at *
      refine ih.elim fun M ih => ⟨M + 1, ?_⟩
      rw [pow_succ, End.mul_apply, show (Θ - ((i + 2 * j : ℤ) * κ + -μ) • 1 : End ℂ_[p] _) (g n) = (n + 1 : ℂ_[p]) • g (n + 1) from iF (funext fun y => ?_), map_smul, ih, smul_zero]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, End.one_apply, map_sub, map_smul, ← lF, hg, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      by_cases t : y ∈ U
      · lift y to U using t
        rw [extendByZero_apply_coe₂, extendByZero_apply_coe₂, extendByZero_eq_extend, ← w i n j y]; simp [polynomialPowerSeries_coeff_sub, polynomialPowerSeries_coeff_smul]; ring
      simp [lg, extendByZero_apply_of_not_mem₂ _ _ _ t, fun M => extendByZero_apply_of_not_mem₂ (c := b) i n j (mt (ku M y).1 t), tendsto_const_nhds.limUnder_eq]
    rw [show g _ = 0 from iF ((hg _).trans ((lex_ext _ (fun y => Eq.symm (by
      show cf _ _ _ (b y) = 0
      rw [hB b m, polynomialPowerSeries_coeff_sum]
      refine Finset.sum_eq_zero fun i _ => polynomialPowerSeries_coeff_mul.trans (Finset.sum_eq_zero fun β β1 => Finset.sum_eq_zero fun γ γ1 => Finset.sum_eq_zero fun _ _ => mul_eq_zero.2 ?_)
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at β1 γ1
      have := Finset.le_sup (f := δ) (Finset.mem_univ i)
      have := Nat.mul_le_mul_right D (show β.1 ≤ j by omega)
      exact (lt_or_ge (β.1 * D) γ.1).imp (e3 _ _ _ _) fun _ => hδ i _ (by omega) _ _ (by omega))) fun _ _ => rfl).trans F.map_zero.symm))]
    exact zero_mem _
  have hV := fun b i n j l => hi _ (hc b).1 _ (hc b).2.1 (φ e) i n j l (le_add_of_nonneg_of_le (by positivity) (hc b).2.2)
  have cp : ∀ b ∈ PlaneCocycles (PlaneCharacter x a 1), ∀ W : Set (Y.Q → ℂ_[p]), (∀ i n j, i + j ≤ N → xt (U := U) i n j b ∈ W) → ∀ i n j, i + j ≤ N → (fun w : U × U => xt i n j b (w.1 * w.2) - xt i n j b w.1.1 - xt i n j b w.2.1) ∈
      span ℂ_[p] {g | ∃ h ∈ {f : Y.Q → ℂ_[p] | ∃ i n j, i + j ≤ N ∧ f = xt (U := U) i n j (PlaneCharacter x a (1 : U →* _) - 1)}, ∃ v ∈ W, g = fun z : U × U => h z.1 * v z.2} := fun b m W w i n j l => by
    simp only [← Subgroup.coe_mul, extendByZero_apply_coe₂, ← polynomialPowerSeries_coeff_sub, show ∀ y w, b (y * w) - b y - b w = (PlaneCharacter x a 1 y - 1) * b w from fun y w => by rw [(mem_planeCocycles_iff.1 m).2]; ring, polynomialPowerSeries_coeff_mul]
    rw [← Finset.sum_fn]
    refine sum_mem fun β β1 => ?_
    rw [← Finset.sum_fn]
    refine sum_mem fun γ _ => ?_
    rw [← Finset.sum_fn]
    refine sum_mem fun α α1 => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at β1 α1
    exact subset_span ⟨_, ⟨α.1, γ.1, β.1, by omega, rfl⟩, _, w α.2 γ.2 β.2 (by omega), funext fun _ => by simp [extendByZero_apply_coe₂]⟩
  replace gc := gc (fun t m β l b1 b2 b3 => by
      obtain ⟨n, ⟨n1, n2⟩, rfl⟩ := mv t m β l b1 b2 b3
      rw [φn, ek, show (k + 2 : ℂ_[p]) = (k + 2 : ℤ) by simp, φn]; exact ⟨by exact_mod_cast n1, Int.cast_lt.2 (by omega)⟩) (by
      rintro _ ⟨i, n, j, l, rfl⟩
      by_cases w : i + j < 1
      · exact Set.mem_of_eq_of_mem (lex_ext _ (fun y => (o1 y i n j w).symm) fun _ _ => rfl) (zero_mem (HighWeightSpan s U (N + 2) φ 1))
      exact hi _ mE 0 aE 1 i n j l (by rw [neg_zero, map_zero, add_zero]; exact_mod_cast (by omega : 1 ≤ i + 2 * j))) (by rintro _ ⟨b, i, n, j, l, rfl⟩; exact hV b i n j l)
    (by rintro _ ⟨i, n, j, l, rfl⟩; exact cp _ mE _ (fun i n j l => by exact ⟨i, n, j, l, rfl⟩) i n j l) (by rintro _ ⟨b, i, n, j, l, rfl⟩; exact cp _ (hc b).1 _ (fun i n j l => by exact ⟨b, i, n, j, l, rfl⟩) i n j l)
    (by rintro _ ⟨i, n, j, -, rfl⟩ y w; simp only [← Subgroup.coe_mul, extendByZero_apply_coe₂, Pi.sub_apply, em, mul_comm, Pi.one_apply]) _ (τ (.ofAdd 1)).2
  choose g hg using fun b => ho _ (hu b).1
  obtain ⟨-, -, -, sv, -⟩ := weightCoproduct_ev F iF
  obtain ⟨π, hπ, π0⟩ := exists_dual_projection_killing_high_weights (φ := φ) (LinearIndependent.of_comp F (show LinearIndependent ℂ_[p] (F ∘ g) by rwa [show F ∘ g = u from funext hg])) (fun b => (hu b).2.2) fun b => (gw _ _).2 (hg b ▸ (hu b).2.1)
  choose A hA' using fun b => show ∃ A : U →₀ ℂ_[p], ∀ x, (∀ y ∉ U, F x y = 0) → π x b = A.sum fun y w => w * F x y by
    obtain ⟨A, w⟩ := sv (.proj b ∘ₗ π)
    exact ⟨A.subtypeDomain (· ∈ U), fun x o => (w x).trans (((Finset.sum_subtype_eq_sum_filter (p := (· ∈ U)) fun y => A y * F x y).trans (Finset.sum_filter_of_ne fun y _ t => by_contra fun r => t (by simp [o y r]))).symm)⟩
  have k0 : ∀ b, ∀ f ∈ HighWeightSpan s U (N + 2) φ (φ e), ((A b).sum fun y w => w * f y) = 0 := fun b f m => by
    induction m using span_induction with
    | mem f m =>
      obtain ⟨m, w, w1, w2⟩ := m
      obtain ⟨x, rfl⟩ := (hF f).1 ⟨m.1, m.2.2.2⟩
      rw [← hA' b x m.2.1, π0 w w1 x ((gw _ _).2 w2)]; rfl
    | zero => simp
    | add _ _ _ _ u v => simp [mul_add, u, v]
    | smul r _ _ u => simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ r, ← Finsupp.mul_sum, u, mul_zero]
  have rw1 : ∀ b, ∀ d ∈ PlaneCocycles (PlaneCharacter x a 1), ∑ i, ((A b).sum fun y w => w • ev (B y i)) * d (z i) = (A b).sum fun y w => w • d y := fun b d m => by
    simp only [Finsupp.sum, Finset.sum_mul, smul_mul_assoc]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun y _ => by rw [← Finset.smul_sum, ← hB d m])
  have k1 : ∀ b b', HasOrderAtLeast (N + 1) ((A b).sum fun y w => w • c b' y) := fun b b' i n j l => by simpa [Finsupp.sum, polynomialPowerSeries_coeff_sum, polynomialPowerSeries_coeff_smul, extendByZero_apply_coe₂] using k0 b _ (hV b' i n j (by omega))
  refine ⟨fun b i => (A b).sum fun y w => w • ev (B y i), fun b n i => by simp [Finsupp.sum, polynomialPowerSeries_coeff_sum, polynomialPowerSeries_coeff_smul, e3], fun b b' => ?_, fun b b' i n j l => rw1 b _ (hc b').1 ▸ k1 b b' i n j (by omega), fun b d m w b1 b2 => ?_⟩
  · have := hA' b (g b') (hg b' ▸ (hu b').1.2.1)
    rw [hπ, hg, Pi.single_apply] at this
    simp only [this, Finsupp.sum, polynomialPowerSeries_coeff_sum, polynomialPowerSeries_coeff_smul, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun y _ => by rw [← Finset.mul_sum, ← f0])
  have mi : ∀ d ∈ PlaneCocycles (PlaneCharacter x a 1), ((A b1).sum fun y w => w • (PlaneCharacter x a 1 y - 1)) * ((A b2).sum fun y w => w • d y) - ((A b2).sum fun y w => w • (PlaneCharacter x a 1 y - 1)) * ((A b1).sum fun y w => w • d y) =
      (A b1).sum fun y r => (A b2).sum fun w t => (r * t) • (d (y * w) - d (w * y)) := fun d m => by
    rw [mul_comm ((A b2).sum _)]
    simp only [Finsupp.sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib, smul_mul_smul_comm, ← smul_sub, (mem_planeCocycles_iff.1 m).2]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => congrArg _ (by ring)
  have r := fun b => rw1 b _ mE
  simp only [Pi.sub_apply, Pi.one_apply] at r
  simp only [r, rw1 _ d m, mi d m]
  intro i n j l
  have s1 := gc _ ⟨b, i, n, j, l.le, rfl⟩ (A b1) (A b2) fun f o => ⟨k0 _ f o, k0 _ f o⟩
  have s2 : cf i n j (aw ((A b1).sum fun y r => (A b2).sum fun w t => (r * t) • (c b (y * w) - c b (w * y)))) = 0 := by
    rw [← mi _ (hc b).1]
    have := fun f g => (oI _ _).sub_mem ((oI _ _).mul_mem_left f (k1 b2 b)) ((oI _ _).mul_mem_left g (k1 b1 b))
    rcases j with _ | j
    exacts [(cf_aw i n 0).2, (cf_aw i n j).1.trans (mul_eq_zero_of_right _ (this _ _ _ _ _ (by omega)))]
  simp only [← Subgroup.coe_mul, extendByZero_eq_extend, ← w i n j, Pi.sub_apply, ← aw_eq_X_mul_dw, Finsupp.sum, map_sum, map_smul, map_sub, polynomialPowerSeries_coeff_sum, polynomialPowerSeries_coeff_smul, polynomialPowerSeries_coeff_sub, mul_sub, Finset.sum_sub_distrib] at s1 s2 ⊢
  linear_combination s2 - s1
end ProPGrothendieck.SO.A.U
