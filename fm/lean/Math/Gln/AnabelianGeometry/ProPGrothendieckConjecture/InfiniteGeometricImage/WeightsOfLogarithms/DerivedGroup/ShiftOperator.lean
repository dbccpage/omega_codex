import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.UniversalCocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.LinearForm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Steps.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.MatrixLogarithm.LieAlgebra

noncomputable section
namespace ProPGrothendieck.SO.F
open PowerSeries Matrix ProPGrothendieck.SO.P ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions (IteratedDifference₂)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical
attribute [local instance 2000] tR
theorem shift_vanishes_of_character (l3 : L3) : VirtuallySolubleAction.ForAllFrattiniTrivialCompactGroups fun p _ Q _ _ _ G => ∀ (U : Subgroup Q) (x : Q → ℂ_[p]) (d : MulAut Q →₀ ℂ_[p]) (n : ℕ) (a : Q → Polynomial ℂ_[p]) (y : U), IsOpen (U : Set Q) → IsZeroExtendedHom U x → (∀ k ∈ d.support, k ∈ G) → (∃ N, ∀ y, (a y).natDegree ≤ N) →
    (∀ i, IsZeroExtendedHom U fun y => (a y).coeff i) → (∀ c ∈ PlaneCocycles (PlaneCharacter x a (1 : U →* ℂ_[p])), ∀ i m, ∀ j < n, lw d (xt i m j c) y = 0) → ∀ t ∈ FiniteOrderCharacters₂ p U, (∀ y : U, x y = 0 → t y = 1) → ∀ c ∈ PlaneCocycles (PlaneCharacter x a t), ∀ i m, ∀ j < n, lw d (xt i m j c) y = 0 := by
  intro p _ Q _ _ _ _ _ _ g a' b' G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 U x d n a y op hx hd hN ha o t ht tx c m
  have H := ad_k nodalCurveReduction_holds₇ p Q g a' b' G₀ h1 h2 h3 h4 h5 E κ h6 h7
  have lo := lo_lw_of_support_subset H op hd
  obtain ⟨Ω, _, _, j, j', j0, j1, k⟩ := l3 p Q g a' b' G₀ h1 h2 h3 h4 h5 E κ h6 h7 d d U (by simpa using hd) op x hx t ht tx
  obtain ⟨-, S, s1, s2⟩ := k a hN ha
  obtain ⟨N, hN⟩ := hN
  obtain ⟨h, z, χ, u⟩ := universalStatement_holds p Q g a' b' G₀ h1 h2 h3 h4 h5 U op
  have ea : ∀ t ∈ FiniteOrderCharacters₂ p U, ∀ c ∈ PlaneCocycles (PlaneCharacter x a t), ∃ b, IsCoefficientwiseImage (lw d) c b := fun t ht c m => by
    obtain ⟨-, -, e1, e2⟩ := ev_main nodalCurveReduction_holds₇ p Q g a' b' G₀ h1 h2 h3 h4 h5 E κ h6 h7 U x a N hx ha hN h z χ u t ht _ rfl
    choose! A _ _ hA using e2
    refine ⟨fun y => ∑ k ∈ d.support, d k • ∑ e, A k y e * c (z e), lo.ax (e1 c m).2 fun i l j y => ?_⟩
    rw [lw, Finsupp.sum, Finset.sum_apply, polynomialPowerSeries_coeff_sum]
    exact Finset.sum_congr rfl fun k q => (polynomialPowerSeries_coeff_smul _).trans (congrArg (d k * ·) (hA k (hd k q) y c m i l j).symm)
  have ji : Function.Injective j' := (injective_iff_map_eq_zero j').2 fun f w => by_contra fun f0 => by
    rw [← X_pow_order_mul_divXPowOrder (f := f), map_mul, map_pow, j1] at w
    exact mul_ne_zero (pow_ne_zero _ j0) ((isUnit_divided_by_X_pow_order f0).map j').ne_zero w
  obtain w | rfl := s1 c m
  swap
  · exact o c m
  obtain ⟨b, b1, b2⟩ : ∃ b, IsCoefficientwiseImage (lw d) c b ∧ X ^ n ∣ b y := by
    clear m
    induction w using Submodule.span_induction with
    | zero => exact ⟨0, fun i n j => by rw [map_zero]; exact (lo.g (adP H).zero_mem).zero_mem, dvd_zero _⟩
    | add _ _ _ _ v w => exact v.elim fun b v => w.elim fun b' w => ⟨_, v.1.add lo w.1, v.2.add w.2⟩
    | smul f _ _ v => exact v.elim fun b v => ⟨_, v.1.mul lo f, v.2.mul_left f⟩
    | mem c w =>
      obtain ⟨c, w, rfl⟩ := w
      obtain ⟨c1, c2, -, c3⟩ := s2 c w
      obtain ⟨b, v⟩ := ea 1 (IsLocallyConstant.const 1) _ c1
      refine (ea t ht _ c2).imp fun b' v' => ⟨v', X_pow_dvd_iff.2 fun l q => (Polynomial.map_eq_zero_iff (f := j'.toRingHom) ji).1 ?_⟩
      have : coeff l (b y) = 0 := Polynomial.ext fun m => PowerSeries.ext fun i => ((v.ac i m l y).trans (o _ c1 i m l q)).trans (by simp)
      simpa [mp, this] using congrArg (coeff l) (congrFun (c3 d (.inl rfl) b b' v.ac v'.ac) y).symm
  exact fun i l j q => (b1.ac i l j y).symm.trans (by rw [cf, X_pow_dvd_iff.1 b2 j q]; simp)
theorem fd_tr (l3 : L3) : ForallSurfaceGroups fun p _ Y => ∀ (D : Subgroup (MulAut Y.Q)) (U : Subgroup Y.Q) (x : Y.Q → ℂ_[p]) (d : MulAut Y.Q →₀ ℂ_[p]) (n : ℕ) (a : Y.Q → Polynomial ℂ_[p]), IsCompactOverInner (D ⊔ In Y) → (∀ k ∈ D, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k) → IsOpenCharacteristicSubgroup U → IsZeroExtendedHom U x → (∀ k ∈ d.support, k ∈ D) → (∃ N, ∀ y, (a y).natDegree ≤ N) → (∀ i, IsZeroExtendedHom U fun y => (a y).coeff i) →
    (∀ c ∈ PlaneCocycles (PlaneCharacter x a (1 : U →* ℂ_[p])), ∀ i m, ∀ j < n, ∀ y ∈ (⁅U, U⁆ : Subgroup Y.Q), lw d (xt i m j c) y = 0) → ∀ t ∈ FiniteOrderCharacters₂ p U, (∀ y : U, x y = 0 → t y = 1) → ∀ c ∈ PlaneCocycles (PlaneCharacter x a t), ∀ i m, ∀ j < n, ∀ y ∈ (⁅U, U⁆ : Subgroup Y.Q), lw d (xt i m j c) y = 0 :=
  fun p _ Y _ U x d n a cp sm cr hx hd hN ha o t ht tx c m i l j q y w => (((cg_holds p Y).2.2 _ ((cg_holds p Y).2.2 _ cp).1).2.1 inf_le_right).1 _ (shift_vanishes_of_character l3) U x d n a ⟨y, U.commutator_le_self w⟩ cr.1 hx
    (fun k v => ⟨Subgroup.mem_sup_left (hd k v), Subgroup.subset_closure (sm k (hd k v))⟩) hN ha (fun c m i l j q => o c m i l j q y w) t ht tx c m i l j q
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] {U : Subgroup Q} {x : Q → ℂ_[p]} {a : Q → Polynomial ℂ_[p]}
theorem order_one_exp_sub_one (u : U) : P.HasOrderAtLeast 1 (PlaneCharacter x a 1 u - 1) := fun i n j l => by
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
  rw [polynomialPowerSeries_coeff_sub, cf_Ex_eq]; simp [cf, Polynomial.coeff_one, apply_ite constantCoeff]
theorem mem_commutator_subgroup_iff {y : U} : y.1 ∈ (⁅U, U⁆ : Subgroup Q) ↔ y ∈ commutator U := by rw [← Subgroup.map_subtype_commutator]; exact Subgroup.mem_map_iff_mem U.subtype_injective
theorem logarithmic_degree_coefficient [TopologicalSpace Q] [IsTopologicalGroup Q] (o : IsOpen (U : Set Q)) {c} (m : c ∈ PlaneCocycles (PlaneCharacter x a (1 : U →* ℂ_[p]))) (i n j) : lgP U (i + j + 2) (xt i n j c) := by
  have ⟨c1, c2⟩ := mem_planeCocycles_iff.1 m
  refine ⟨continuous_extension_by_zero o (continuous_iff_continuous_cf.1 c1 i n j), fun l e m => ?_⟩
  obtain ⟨f, g, s, r, q⟩ : ∃ f g : PolynomialPowerSeries ℂ_[p]⟦X⟧, P.HasOrderAtLeast (l.length - 1) f ∧ P.HasOrderAtLeast l.length g ∧ IteratedDifference₂ l (xt i n j c) = xt i n j fun y => f + g * c y := by
    clear e
    induction l with
    | nil => exact ⟨0, 1, nofun, nofun, by simp [IteratedDifference₂]⟩
    | cons u l ih =>
      obtain ⟨f, g, -, s, e⟩ := ih fun y a => m y (by simp [a])
      have u1 := m u (by simp)
      refine ⟨g * c ⟨u, u1⟩, g * (PlaneCharacter x a 1 ⟨u, u1⟩ - 1), (oI _ _).mul_mem_right _ s, s.mul (order_one_exp_sub_one _), funext fun y => ?_⟩
      simp only [IteratedDifference₂, e]
      by_cases v : y ∈ U
      · lift y to U using v
        rw [extendByZero_apply_coe₂, extendByZero_apply_coe₂, show u * y = ↑(⟨u, u1⟩ * y : U) from rfl, extendByZero_apply_coe₂, ← polynomialPowerSeries_coeff_sub, c2]
        congr 1; ring
      · rw [extendByZero_apply_of_not_mem₂ _ _ _ v, extendByZero_apply_of_not_mem₂ _ _ _ v, extendByZero_apply_of_not_mem₂ _ _ _ (mt (mul_mem_cancel_left u1).1 v), sub_zero]
  rw [q]
  exact lex_ext _ (fun y => (polynomialPowerSeries_coeff_add.trans ((congrArg₂ (· + ·) (s i n j (by omega)) ((oI _ _).mul_mem_right (c y) r i n j (by omega))).trans (add_zero _))).symm) fun _ _ => rfl
end
theorem fd_one : ForallSurfaceGroups fun p _ Y => ∀ (U : Subgroup Y.Q) (x : Y.Q → ℂ_[p]) (a : Y.Q → Polynomial ℂ_[p]), IsOpenCharacteristicSubgroup U → IsZeroExtendedHom U x → (∀ i, IsZeroExtendedHom U fun y => (a y).coeff i) → ∀ c ∈ PlaneCocycles (PlaneCharacter x a (1 : U →* ℂ_[p])),
    (∀ i m j, lgP U (i + j + 2) (xt i m j c) ∧ (∀ y ∈ (⁅U, U⁆ : Subgroup Y.Q), ∀ z ∈ (⁅U, U⁆ : Subgroup Y.Q), xt i m j c (y * z) = xt i m j c y + xt i m j c z) ∧ ((⁅U, U⁆ : Subgroup Y.Q) : Set Y.Q).indicator (xt i m j c) ∈ Fn p (U.map MulAut.conj) (i + j + 1)) ∧
    ∀ (I : Type) [Fintype I] (b : I → ℂ_[p]) (z : I → U), ∑ e, b e * x (z e) = 0 → ∃ c' ∈ PlaneCocycles (PlaneCharacter x a (1 : U →* ℂ_[p])), ∀ i m j, ∀ y ∈ (⁅U, U⁆ : Subgroup Y.Q), ∑ e, b e * lg (MulAut.conj (z e).1) (xt i m j c) y = if j = 0 then 0 else xt i m (j - 1) c' y := by
  intro p _ Y U x a cr hx ha c m
  have c2 := (mem_planeCocycles_iff.1 m).2
  have e1 : ∀ y ∈ commutator U, PlaneCharacter x a 1 y = 1 := fun y => in_1 (⟨⟨PlaneCharacter x a 1, Ex_one 1 hx ha⟩, Ex_mul 1 hx ha⟩ : U →* _)
  have cj : ∀ u, ∀ y ∈ commutator U, c (u * y * u⁻¹) = PlaneCharacter x a 1 u * c y := fun u y w => by
    have := c2 (u * y * u⁻¹) u
    rw [inv_mul_cancel_right, c2, e1 _ (Subgroup.Normal.conj_mem inferInstance y w u), one_mul, add_comm] at this
    exact (add_right_cancel this).symm
  refine ⟨fun i l j => ⟨logarithmic_degree_coefficient cr.1 m i l j, fun y v z w => ?_, ?_⟩, fun I _ b z o => ⟨_, Submodule.smul_mem _ (∑ e, b e • C ((a (z e)).map C)) m, fun i l j y w => ?_⟩⟩
  · lift y to U using U.commutator_le_self v
    lift z to U using U.commutator_le_self w
    rw [← Subgroup.coe_mul, extendByZero_apply_coe₂, extendByZero_apply_coe₂, extendByZero_apply_coe₂, c2, e1 y (mem_commutator_subgroup_iff.1 v), one_mul, polynomialPowerSeries_coeff_add]
  · suffices ∀ s r (g : PolynomialPowerSeries ℂ_[p]⟦X⟧), i + j < r + s → P.HasOrderAtLeast r g → ((⁅U, U⁆ : Subgroup Y.Q) : Set Y.Q).indicator (xt i l j (g • c)) ∈ Fn p (U.map MulAut.conj) s by simpa using this _ 0 1 (by omega : _ < 0 + (i + j + 1)) nofun
    intro s
    induction s with
    | zero => exact fun r g q o => funext fun y => Set.indicator_apply_eq_zero.2 fun w => (extendByZero_apply_coe₂ i l j (⟨y, U.commutator_le_self w⟩ : U)).trans ((oI _ _).mul_mem_right _ o i l j q)
    | succ s ih =>
      refine fun r g q o => mem_differenceFiltration_succ.2 ?_
      rintro _ ⟨u, v, rfl⟩
      lift u to U using v
      refine Set.mem_of_eq_of_mem (funext fun y => ?_) (ih _ _ (by omega) (o.mul (order_one_exp_sub_one (x := x) (a := a) u)))
      by_cases w : y ∈ (⁅U, U⁆ : Subgroup Y.Q)
      · lift y to U using U.commutator_le_self w
        rw [Pi.sub_apply, Function.comp_apply, show MulAut.conj u.1 y.1 = (u * y * u⁻¹ : U) from rfl, Set.indicator_of_mem (mem_commutator_subgroup_iff.2 (Subgroup.Normal.conj_mem inferInstance y (mem_commutator_subgroup_iff.1 w) u)), Set.indicator_of_mem w, Set.indicator_of_mem w,
          extendByZero_apply_coe₂, extendByZero_apply_coe₂, extendByZero_apply_coe₂, ← polynomialPowerSeries_coeff_sub]
        simp only [Pi.smul_apply, smul_eq_mul, cj u y (mem_commutator_subgroup_iff.1 w)]
        congr 1; ring
      · have : MulAut.conj u.1 y ∉ (⁅U, U⁆ : Subgroup Y.Q) := fun v => w (by
          simpa [mul_assoc] using mem_commutator_subgroup_iff.2 (Subgroup.Normal.conj_mem inferInstance _ ((mem_commutator_subgroup_iff (y := ⟨_, U.commutator_le_self v⟩)).1 v) u⁻¹))
        rw [Pi.sub_apply, Function.comp_apply, Set.indicator_of_notMem w, Set.indicator_of_notMem w, Set.indicator_of_notMem this, sub_zero]
  lift y to U using U.commutator_le_self w
  have : ∀ u : U, lg (MulAut.conj u.1) (xt i l j c) y = cf i l j ((x u • C (.C X) + X * C ((a u).map C)) * c y) := fun u => by
    rw [show x u • C (.C X) + X * C ((a u).map C) = mp Polynomial.coeToPowerSeries.ringHom (lf (x u, a u)) by
      simp [lf, mp, Polynomial.map_map, Algebra.smul_def, PowerSeries.algebraMap_apply, ← Polynomial.C_mul_X_eq_monomial, show Polynomial.coeToPowerSeries.ringHom.comp Polynomial.C = C (R := ℂ_[p]) from RingHom.ext Polynomial.coe_C]]
    refine Tendsto.limUnder_eq ((tendsto_iff_tendsto_cf.1 ((tendsto_planeCharacter_pow_linearForm (t := 1) hx ha u (.of_forall fun _ => rfl)).mul_const (c y)) i l j).congr fun N => ?_)
    rw [← map_pow, show MulAut.conj (u.1 ^ p ^ N) y.1 = (u ^ p ^ N * y * (u ^ p ^ N)⁻¹ : U) from rfl, extendByZero_apply_coe₂, extendByZero_apply_coe₂, cj _ y (mem_commutator_subgroup_iff.1 w), smul_mul_assoc, polynomialPowerSeries_coeff_smul, sub_mul, one_mul, polynomialPowerSeries_coeff_sub]
  simp only [this, add_mul, smul_mul_assoc, polynomialPowerSeries_coeff_add, polynomialPowerSeries_coeff_smul, mul_add, Finset.sum_add_distrib, ← mul_assoc (b _), ← Finset.sum_mul, o, zero_mul, zero_add, extendByZero_apply_coe₂, Pi.smul_apply, smul_eq_mul, mul_assoc X]
  cases j <;> simp [Finset.sum_mul]
end ProPGrothendieck.SO.F
