import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Rows.LinePoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.CocycleTraces.GermFilter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.SenOperator.FixedRing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisGroups

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence NormedSpace
section
variable {p : ℕ} [Fact p.Prime]
theorem rw_root {u : ℂ_[p]} (m : ℕ) (H : ‖u ^ p ^ m - 1‖ < 1) : ‖u - 1‖ < 1 := by
  have p1 : ‖(p : ℂ_[p])‖ < 1 := by rw [padicComplex_norm_prime₆]; exact inv_lt_one_of_one_lt₀ rw_p1
  have h1 : ‖u‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (u ^ p ^ m - 1) 1
    rw [sub_add_cancel, norm_pow, norm_one, max_eq_right H.le] at this
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)).1 this
  let R : Subring ℂ_[p] := (NormedField.valuation (K := ℂ_[p])).integer
  have hu : u ∈ R := h1
  obtain ⟨r, hr⟩ := (Commute.all (⟨u, hu⟩ - 1 : R) 1).exists_add_pow_prime_pow_eq (Fact.out : p.Prime) m
  have e : (u - 1) ^ p ^ m = (u ^ p ^ m - 1) + -(p * (((⟨u, hu⟩ - 1 : R) * r : R) : ℂ_[p])) := by
    have := congrArg R.subtype hr
    simp at this
    simp [this]; ring
  have b : ‖(((⟨u, hu⟩ - 1 : R) * r : R) : ℂ_[p])‖ ≤ 1 := ((⟨u, hu⟩ - 1 : R) * r : R).2
  have : ‖u - 1‖ ^ p ^ m < 1 := by
    rw [← norm_pow, e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt H ?_)
    rw [norm_neg, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) p1 b
  exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)).1 this
variable (ex : PadicExponential) (hp : p ≠ 2) {h : ℕ} {α : Ix h → ℂ_[p]} (hα : ‖α‖ ≤ 1)
include ex hp
theorem rw_exp_pow {x : ℂ_[p]} (hx : ‖x‖ ≤ (p : ℝ)⁻¹) (k : ℕ) : exp x ^ k = exp (k * x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : ‖(k : ℂ_[p]) * x‖ ≤ (p : ℝ)⁻¹ := by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ k)).trans hx
    rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, ((ex p ℂ_[p] hp norm_one.le).1 _ _ this hx).2.2 (Commute.all _ _)]
include hα
theorem norm_sub_one_lt_one_of_liesOver {n z u} (H : IsExponentialRootPoint α n z u) : ‖u - 1‖ < 1 := by
  have p0 := zero_lt_one.trans (rw_p1 (p := p))
  refine (pi_norm_lt_iff zero_lt_one).2 fun i => rw_root (n + 2) ?_
  have b : ‖(p : ℂ_[p]) ^ (n + 2) * z * α i‖ ≤ (p : ℝ)⁻¹ := by
    rw [norm_mul, norm_mul, norm_pow, padicComplex_norm_prime₆]
    calc _ ≤ (p : ℝ)⁻¹ ^ (n + 2) * p ^ n * 1 := by gcongr; exacts [H.1, (norm_le_pi_norm α i).trans hα]
      _ = (p : ℝ)⁻¹ * (p : ℝ)⁻¹ := by rw [pow_add, inv_pow]; field_simp
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ rw_p1.le)
  rw [H.2 i, exp_norm ex hp norm_one.le b]
  exact b.trans_lt (inv_lt_one_of_one_lt₀ rw_p1)
theorem exponentialLinePoint_liesOver [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]] {m ζ} (hζ : ζ ∈ PrimePowerTorsionTuples p m) {z : ℂ_[p]} (hz : ‖z‖ < (p : ℝ)⁻¹) : IsExponentialRootPoint α m z (exponentialLinePoint α ζ z) := by
  refine ⟨hz.le.trans ((inv_le_one_of_one_le₀ rw_p1.le).trans (one_le_pow₀ rw_p1.le)), fun i => ?_⟩
  have b : ‖z * α i‖ ≤ (p : ℝ)⁻¹ := by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) ((norm_le_pi_norm α i).trans hα)).trans hz.le
  rw [exponentialLinePoint, mul_pow, ← map_pow, pow_add p m, pow_mul, hζ i, rw_exp_pow ex hp b]
  simp [mul_assoc, pow_add]
end
theorem norm_koszulVector_le_one {p h : ℕ} [Fact p.Prime] (i j : Ix h) {d : Ix h → ℂ_[p]} (H : ‖d‖ ≤ 1) : ‖kv i j d‖ ≤ 1 := by
  have a : ∀ i j l, ‖d i * (standardSymplecticMatrix₃ j : Ix h → ℂ_[p]) l‖ ≤ 1 := fun i j l => by
    rw [norm_mul]
    refine mul_le_one₀ ((norm_le_pi_norm d i).trans H) (norm_nonneg _) ?_
    rcases j with j | j <;> simp only [standardSymplecticMatrix₃, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Pi.single_apply] <;> split_ifs <;> simp
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun l => ?_
  have := IsUltrametricDist.norm_add_le_max (d i * standardSymplecticMatrix₃ j l) (-(d j * standardSymplecticMatrix₃ i l))
  rw [norm_neg, ← sub_eq_add_neg] at this
  exact this.trans (max_le (a _ _ _) (a _ _ _))
theorem rw_gr {p h : ℕ} [Fact p.Prime] [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]] {α : Ix h → ℂ_[p]} {n M F} (a : ℂ_[p]) (H : GermsBoundedOnDisc p α 1 n M F) : GermsBoundedOnDisc p α 1 n (‖a‖ * M) fun ζ => PowerSeries.C a * F ζ := fun b k => by
  have : tr p α n b ((fun ζ => PowerSeries.C a * F ζ) ^ k) = a ^ k • tr p α n b (F ^ k) := by
    rw [tr, tr, finsum_mem_eq_finite_toFinset_sum _ (torsion_tuples_finite Fact.out _), finsum_mem_eq_finite_toFinset_sum _ (torsion_tuples_finite Fact.out _), Finset.smul_sum]
    exact Finset.sum_congr rfl fun ζ _ => by simp only [Pi.pow_apply, mul_pow, PowerSeries.smul_eq_C_mul, map_pow]; ring
  rw [this]
  convert series_bounded_smul (a ^ k) (H b k) using 1
  rw [norm_pow, mul_pow]; ring
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {ψ c c' : Q → ℂ_[p]}
theorem twistedCocycle_apply_one₂ (H : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) : c 1 = 0 := by
  have := (H.2.2.2 1 O.one_mem 1 O.one_mem).2
  rw [mul_one, H.2.2.1, one_mul] at this
  exact left_eq_add.1 this
theorem twistedCocycle_smul_add (H : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (H' : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c') (a : ℂ_[p]) : NodalCurveWithGroup.IsCharacterCocyclePair O ψ (a • c + c') :=
  ⟨H.1, (H.2.1.const_smul a).add H'.2.1, H.2.2.1, fun x hx y hy => ⟨(H.2.2.2 x hx y hy).1, by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, (H.2.2.2 x hx y hy).2, (H'.2.2.2 x hx y hy).2]; ring⟩⟩
theorem twistedCocycle_character_sub_one (H : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) : NodalCurveWithGroup.IsCharacterCocyclePair O ψ (ψ - 1) :=
  ⟨H.1, H.1.sub continuousOn_const, H.2.2.1, fun x hx y hy => ⟨(H.2.2.2 x hx y hy).1, by
    simp only [Pi.sub_apply, Pi.one_apply, (H.2.2.2 x hx y hy).1]; ring⟩⟩
theorem twistedCocycle_of_character_eq {ψ'} (H : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (H' : NodalCurveWithGroup.IsCharacterCocyclePair O ψ' c') (e : ∀ a ∈ O, ψ' a = ψ a) : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c' :=
  ⟨H.1, H'.2.1, H.2.2.1, fun x hx y hy => ⟨(H.2.2.2 x hx y hy).1, e x hx ▸ (H'.2.2.2 x hx y hy).2⟩⟩
theorem twistedCocycle_upperTriangular_rep (H : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) : ContinuousOn (fun a => !![ψ a, c a; 0, 1]) O ∧ !![ψ 1, c 1; 0, 1] = 1 ∧ ∀ a ∈ O, ∀ b ∈ O, !![ψ (a * b), c (a * b); 0, 1] = !![ψ a, c a; 0, 1] * !![ψ b, c b; 0, 1] := by
  refine ⟨continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_, by rw [twistedCocycle_apply_one₂ H, H.2.2.1, Matrix.one_fin_two], fun a ha b hb => ?_⟩
  · fin_cases i <;> fin_cases j
    exacts [H.1, H.2.1, continuousOn_const, continuousOn_const]
  · simp [(H.2.2.2 a ha b hb).1, (H.2.2.2 a ha b hb).2, add_comm]
theorem twistedCocycle_character_rep (H : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) : ContinuousOn (fun a => !![ψ a]) O ∧ !![ψ 1] = 1 ∧ ∀ a ∈ O, ∀ b ∈ O, !![ψ (a * b)] = !![ψ a] * !![ψ b] := by
  refine ⟨continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_, ?_, fun a ha b hb => ?_⟩
  · fin_cases i; fin_cases j; exact H.1
  · ext i j; fin_cases i; fin_cases j; simp [H.2.2.1]
  · simp [(H.2.2.2 a ha b hb).1]
theorem rw_exp1 (l z : ℂ_[p]) : !![exp (z * l)] = exp (l • !![z]) := by
  have : l • !![z] = Matrix.diagonal fun _ => z * l := by ext i j; fin_cases i; fin_cases j; simp [mul_comm]
  rw [this, Matrix.exp_diagonal]
  ext i j; fin_cases i; fin_cases j; simp [exp_fin_one_apply]
theorem rw_gm {X : ClosedCurveField p} {t B J n} {ρ : _ → Matrix (Fin n) (Fin n) ℂ_[p]} (H : IsUnramifiedContinuousRep X t B J ρ) {P : X.Au → Prop} (e : ∀ s ∈ J, P s) : AutomorphismCondition X P :=
  (H.2.2.2.2.2.1 1 zero_lt_one).imp fun _ h => ⟨h.1, fun s hs => e s (h.2 s hs).1⟩
end
end ProPGrothendieck.PadicSimpsonCocycles
end
noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence NormedSpace
theorem rw_num {P r z k a : ℝ} (n e : ℕ) (P1 : 1 < P) (r0 : 0 < r) (_k0 : 0 ≤ k) (z0 : 0 ≤ z) (a0 : 0 ≤ a) (hz : z ≤ P ^ n) (ha : a ≤ P⁻¹ ^ (n / (e + 1) + 25) * r)
    (hk : k * r ^ (e + 1) ≤ P ^ 12 * a ^ e) : P⁻¹ ^ (n / (e + 1) + 25) * r * (k * z) * P ^ 12 ≤ 1 := by
  have P0 := zero_lt_one.trans P1
  set m := n / (e + 1) + 25 with hm
  have hn : n + 24 ≤ m * (e + 1) := by
    have := Nat.lt_div_mul_add (a := n) (Nat.succ_pos e)
    rw [hm]; simp only [Nat.succ_eq_add_one] at this; nlinarith
  have h1 : k * r ≤ P ^ 12 * (P⁻¹ ^ m) ^ e := by
    refine le_of_mul_le_mul_right ?_ (pow_pos r0 e)
    calc k * r * r ^ e = k * r ^ (e + 1) := by ring
      _ ≤ P ^ 12 * (P⁻¹ ^ m * r) ^ e := hk.trans (by gcongr)
      _ = _ := by rw [mul_pow]; ring
  calc _ = P⁻¹ ^ m * (k * r) * z * P ^ 12 := by ring
    _ ≤ P⁻¹ ^ m * (P ^ 12 * (P⁻¹ ^ m) ^ e) * P ^ n * P ^ 12 := by gcongr
    _ = P ^ (n + 24) / P ^ (m * (e + 1)) := by rw [pow_mul, div_eq_mul_inv, ← inv_pow, ← inv_pow]; ring
    _ ≤ 1 := div_le_one_of_le₀ (pow_le_pow_right₀ P1.le hn) (by positivity)
theorem mul_le_pow_mul_rpow_of_inv_pow_mul_le {P r k : ℝ} (n e : ℕ) (P1 : 1 < P) (H : P⁻¹ ^ (n / (e + 1) + 25) * r * k ≤ P ^ 12) : r * k ≤ P ^ 37 * P ^ ((n : ℝ) * (1 / (e + 1))) := by
  have P0 := zero_lt_one.trans P1
  rw [mul_assoc, inv_pow, inv_mul_le_iff₀ (by positivity)] at H
  refine H.trans ?_
  have : P ^ (n / (e + 1)) ≤ P ^ ((n : ℝ) * (1 / (e + 1))) := by
    rw [← Real.rpow_natCast, mul_one_div]
    exact Real.rpow_le_rpow_of_exponent_le P1.le (by exact_mod_cast Nat.cast_div_le (α := ℝ) (m := n) (n := e + 1))
  calc _ = P ^ 37 * P ^ (n / (e + 1)) := by ring
    _ ≤ _ := by gcongr
theorem rw_of (w0 : W0) (mp : PowerSeriesValueBounds) (hm : HomomorphismsWithGivenValues) (ks : SeriesCocycleProperties) (kf : KoszulCocycleTraces) (sb : LayerRepresentations) (cr' : CornerRules) (re : RestrictionSmallCharts) (hf : FieldNaturality) (gg : GG) (rg : GermFamilyStatement) (ra : GermFamilyExists) (lk : CornerJetsAlongTrivialCharacterLine) : ReductionRowsStatement := by
  intro p _ _ hp
  obtain ⟨_, hm⟩ := hm p hp; obtain ⟨_, ks⟩ := ks p hp; obtain ⟨_, kf⟩ := kf p hp; obtain ⟨_, sb⟩ := sb p hp; obtain ⟨_, ra⟩ := ra p hp; obtain ⟨_, lk⟩ := lk p hp
  refine ⟨p ^ 37, fun Q _ _ _ _ _ g h S O x h1 h2 h3 U α y e hα h0 hy hb he => ?_⟩
  replace hm := hm Q g h S O x h1 h2 h3; replace ks := ks Q g h S O x h1 h2 h3; replace kf := kf Q g h S O x h1 h2 h3
  replace sb := sb Q g h S O x h1 h2 h3; replace ra := ra Q g h S O x h1 h2 h3; replace lk := lk Q g h S O x h1 h2 h3
  generalize (fun i => (x i : Q)) = x at *
  have key : ∀ N : OpenNormalSubgroup Q, N.toSubgroup ≤ O.toSubgroup → ∃ J : Subgroup S.X.Au, (J : Set _) = S.J N.toSubgroup U.v ∧ J ≤ S.X.PointwiseFixingSubgroup {S.t} ∧ (∀ s ∈ J, U.f * S.π U.v s * U.f⁻¹ ∈ N) ∧
      ∀ n (ρ : Q → Matrix (Fin n) (Fin n) ℂ_[p]), (ContinuousOn ρ N ∧ ρ 1 = 1 ∧ ∀ a ∈ N, ∀ b ∈ N, ρ (a * b) = ρ a * ρ b) → IsUnramifiedContinuousRep S.X S.t S.B J fun s => ρ (U.f * S.π U.v s * U.f⁻¹) := fun N hN => by
    obtain ⟨L, a, b, -, -, c⟩ := sb U.v N hN
    refine ⟨_, b, pointwiseFixer_antitone (Set.singleton_subset_iff.2 (a (S.curveCondition _).1)), fun s hs => N.isNormal'.conj_mem _ (b.le hs).2 _, fun n ρ k => (c n ρ U.f k.1 k.2.1 k.2.2).1⟩
  obtain ⟨J, hJ, hJt, hJO, hR⟩ := key O le_rfl
  have ok := U.ok
  rw [← hJ] at ok
  have pp : ∀ W ∈ U.P, W ∈ S.X.PP S.t S.Bᶜ := fun W hW => ⟨hW.1.1, hW.1.2.1, (ok.2.2.2.1 _ hW.1.2.2).1⟩
  have hV := pp _ ok.2.1
  have cr := cr' p S.X hp S.t S.B J
  have r2 := fun ψ c (H : NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ψ c) => hR 2 _ (twistedCocycle_upperTriangular_rep H)
  have uq : ∀ ψ c ψ' c', NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ψ c → NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ψ' c' → ψ ∘ x = ψ' ∘ x → c ∘ x = c' ∘ x → S.cv ψ c U.f U.v U.V = S.cv ψ' c' U.f U.v U.V := fun ψ c ψ' c' a b d e =>
    congrFun (congrFun ((cr _ hV).1 2 _ _ |>.1 (rw_gm (r2 _ _ a) fun s hs => by beta_reduce; rw [(hm.2.1 _ _ _ _ a b d e _ (hJO s hs)).1, (hm.2.1 _ _ _ _ a b d e _ (hJO s hs)).2])) 0) 1
  have same : ∀ ψ c ψ' c', NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ψ c → NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ψ' c' → ψ ∘ x = ψ' ∘ x → ∀ a ∈ O.toSubgroup, ψ a = ψ' a := fun ψ c ψ' c' a b d γ hγ =>
    (hm.2.1 _ _ _ _ (twistedCocycle_character_sub_one a) (twistedCocycle_character_sub_one b) d (funext fun i => by simpa using congrFun d i) γ hγ).1
  have ex3 : ∀ u w, ‖u - 1‖ < 1 → sy (u - 1) w = 0 → ∃ ψ c : Q → ℂ_[p], NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ψ c ∧ ψ ∘ x = u ∧ c ∘ x = w ∧ ∀ a ∈ O.toSubgroup, ‖c a‖ ≤ ‖w‖ := fun u w a b => by
    obtain ⟨ψ, c, d, e, f, k⟩ := hm.2.2.1 _ _ a b
    exact ⟨ψ, c, d, by rw [e, sub_add_cancel], f, fun a ha => (k a ha).2⟩
  have hY : ∀ u, ∃ Y, ‖u - 1‖ < 1 → ∀ ψ c, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ψ c → ψ ∘ x = u → U.ρ * S.cv ψ c U.f U.v U.V = sy Y (c ∘ x) := fun u => by
    by_cases hu : ‖u - 1‖ < 1
    swap
    · exact ⟨0, fun k => absurd k hu⟩
    choose! ψ c a b d _ using ex3 u
    obtain ⟨Y, hY⟩ := rw_ext (u - 1) (fun w => U.ρ * S.cv (ψ w) (c w) U.f U.v U.V) fun k v w hv hw => by
      have hs : sy (u - 1) (k • v + w) = 0 := by rw [symplecticForm_add_right₂, symplecticForm_smul_right₂, hv, hw]; simp
      have z := twistedCocycle_of_character_eq (a v hu hv) (a w hu hw) (same _ _ _ _ (a w hu hw) (a v hu hv) (by rw [b v hu hv, b w hu hw]))
      rw [uq _ _ _ _ (a _ hu hs) (twistedCocycle_smul_add (a v hu hv) z k) (by rw [b _ hu hs, b v hu hv]) (by rw [d _ hu hs, ← d v hu hv, ← d w hu hw, d v hu hv, d w hu hw]; ext i; simp [← congrFun (d v hu hv) i, ← congrFun (d w hu hw) i]),
        uq _ _ _ _ (a w hu hw) z (by rw [b v hu hv, b w hu hw]) rfl]
      have := ((((cr _ hV).2 _ _ _).1 (r2 _ _ (a v hu hv)) (r2 _ _ z)).2 k)
      exact (congrArg _ this).trans (by simp only [NodalCurveWithGroup.cv]; ring)
    refine ⟨Y, fun _ ψ' c' z k => ?_⟩
    have hs := k ▸ ks.2.1 _ _ z
    rw [← hY _ hs, uq _ _ _ _ z (a _ hu hs) (by rw [k, b _ hu hs]) (d _ hu hs).symm]
  choose Y hY using hY
  have sk : ∀ i j (d : Ix h → ℂ_[p]), sy d (kv i j d) = 0 := fun i j d => by rw [symplecticForm_koszulVector]; ring
  have hl := (hm.1 α).1
  have t1 : ∀ n z ψ c, IsExponentialRootPoint α n z (ψ ∘ x) → NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ψ c → ∀ W ∈ S.X.PP S.t S.Bᶜ,
      th S.X S.t (fun s => !![ψ (U.f * S.π U.v s * U.f⁻¹)]) W 0 0 = S.cv 1 (NodalCurveWithGroup.hm O.toSubgroup x α) U.f U.v W * z := fun n z ψ c ov a W hW => by
    obtain ⟨i, -⟩ := Function.ne_iff.1 h0
    obtain ⟨c0, k⟩ := kf α i i hα
    obtain ⟨N, hN, -, k⟩ := k n
    obtain ⟨J', -, -, b, d⟩ := key N hN
    have z0 : NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ψ 0 := by simpa using twistedCocycle_smul_add a a (-1)
    rw [(hf p S.X hp _ _ _ _ _ (hR 1 _ (twistedCocycle_character_rep a)) W hW).2.2 _ !![z] (r2 _ _ hl) (rw_gm (d 0 1 ⟨continuousOn_const, rfl, fun _ _ _ _ => Subsingleton.elim _ _⟩) fun s hs => by
      rw [((k _ (b s hs)).2.2.2 z ψ 0 ov z0 (by simp [kv])).1, rw_exp1])]
    rfl
  have r0 : 0 < ‖U.ρ‖ := norm_pos_iff.2 ok.1
  have nr : ‖(U.ρ : ℂ_[p])‖ = ‖U.ρ‖ := UniformSpace.Completion.norm_coe _
  have c0 : S.cv 1 (NodalCurveWithGroup.hm O.toSubgroup x α) U.f U.v U.V = 0 := by
    have := hb _ ok.2.1
    rw [sub_self, norm_zero, zero_pow he.ne', mul_zero] at this
    exact norm_le_zero_iff.1 (le_of_mul_le_mul_right (this.trans_eq (zero_mul _).symm) (by positivity))
  have gb : ∀ n z ψ c, IsExponentialRootPoint α n z (ψ ∘ x) → NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ψ c → (∀ a ∈ O.toSubgroup, ‖c a‖ ≤ 1) → ‖U.ρ‖ * ‖S.cv ψ c U.f U.v U.V‖ ≤ p ^ 37 * p ^ ((n : ℝ) * (1 / (e + 1))) := fun n z ψ c ov a b => by
    have np : ‖(p : Qb p)‖ = (p : ℝ)⁻¹ := by
      rw [← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap']; exact Padic.norm_p
    have nm : ‖(p : Qb p) ^ (n / (e + 1) + 25) * U.ρ‖ = (p : ℝ)⁻¹ ^ (n / (e + 1) + 25) * ‖U.ρ‖ := by rw [norm_mul, norm_pow, np]
    have p0 := zero_lt_one.trans (rw_p1 (p := p))
    have le : ‖(p : Qb p) ^ (n / (e + 1) + 25) * U.ρ‖ ≤ ‖U.ρ‖ := nm ▸ mul_le_of_le_one_left r0.le (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ rw_p1.le))
    have sh := (re p S.X hp).2.2 _ _ _ _ _ _ ok _ ok.2.1 _ (norm_pos_iff.1 (nm ▸ by positivity)) le
    refine mul_le_pow_mul_rpow_of_inv_pow_mul_le n e rw_p1 (nm ▸ gg p S.X hp _ _ J _ _ _ _ _ sh hJt (r2 _ _ a) (fun s hs => b _ (hJO s hs)) (fun W hW => ?_) _ sh.2.1)
    have hW' : W ∈ U.P := ⟨⟨hW.1.1, hW.1.2.1, Metric.closedBall_subset_closedBall le hW.1.2.2⟩, hW.2⟩
    rw [t1 n z ψ c ov a W (pp W hW'), norm_mul _ z, nm]
    exact rw_num n e rw_p1 r0 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) ov.1 (nm ▸ mem_closedBall_iff_norm.1 hW.1.2.2) (hb W hW')
  choose F φ hA hφ using fun i j => ra α i j U.f U.v hα U.V hV
  have lt := fun n z u => norm_sub_one_lt_one_of_liesOver (n := n) (z := z) (u := u) w0.1 hp hα
  have ov := fun m ζ hζ z hz => exponentialLinePoint_liesOver (m := m) (ζ := ζ) w0.1 hp hα hζ (z := z) hz
  have z0 : ‖(0 : ℂ_[p])‖ < (p : ℝ)⁻¹ := by simpa using zero_lt_one.trans (rw_p1 (p := p))
  have hF : ∀ m, ∀ ζ ∈ PrimePowerTorsionTuples p m, ∀ i j, HasSeriesValuesNearZero (PowerSeries.C (U.ρ : ℂ_[p]) * F i j ζ) fun z => sy (Y (exponentialLinePoint α ζ z)) (kv i j (exponentialLinePoint α ζ z - 1)) := fun m ζ hζ i j => by
    refine ((rw_C _).mul mp hp ((rg p h α _ _ hp hα (hA i j)).2 m ζ hζ)).congr fun z hz => ?_
    obtain ⟨ψ, c, a, b, d, -⟩ := ex3 _ _ (lt _ _ _ (ov m ζ hζ z hz)) (sk i j _)
    rw [← d, ← hY _ (lt _ _ _ (ov m ζ hζ z hz)) ψ c a b, ← hφ i j ψ c a (by rw [b, d]), b]; rfl
  have o1 : (1 : Ix h → SeriesGrowthTranscendence.Ab) ∈ PrimePowerTorsionTuples p 0 := fun _ => one_pow _
  have hE : ∀ w, (∀ i, HasSeriesValuesNearZero (w i) (sv (w i))) → sy (dd α 1) w = 0 → ∃ E, HasSeriesValuesNearZero E (fun z => sy (Y (exponentialLinePoint α 1 z)) fun i => sv (w i) z) ∧ ∀ c₀ c₁, Z2 O.toSubgroup (NodalCurveWithGroup.hm O.toSubgroup x α) c₀ c₁ →
      (∀ i, c₀ (x i) = (w i).coeff 0 ∧ c₁ (x i) = (w i).coeff 1) → E.coeff 0 = jb U (NodalCurveWithGroup.hm O.toSubgroup x α) c₀ c₁ 0 ∧ E.coeff 1 = jb U (NodalCurveWithGroup.hm O.toSubgroup x α) c₀ c₁ 1 := fun w a b => by
    obtain ⟨M, hM⟩ := rw_unif a
    obtain ⟨E, d, f, k⟩ := lk α U w M hα hM b
    refine ⟨E, ⟨d, fun z hz => ?_⟩, k⟩
    have s0 := (hasSeriesValuesNearZero_symplecticForm mp hp (g := fun z => exponentialLinePoint α 1 z - 1) (g' := fun z i => sv (w i) z) (hasSeriesValuesNearZero_mul_exp_sub_one mp hp hα 1) a).2 z hz
    obtain ⟨ψ, c, a, b', d, -⟩ := ex3 _ _ (lt _ _ _ (ov 0 1 o1 z hz)) (s0.symm.trans (by simp [b, sv]))
    rw [← f z hz ψ c a fun i => ⟨by simpa [exponentialLinePoint] using congrFun b' i, congrFun d i⟩, hY _ (lt _ _ _ (ov 0 1 o1 z hz)) ψ c a b', d]
  refine ⟨fun i j ζ => PowerSeries.C (U.ρ : ℂ_[p]) * F i j ζ, rw_rows mp hp hα hF (fun i j n => ?_) (fun m ζ hζ z hz => ?_) (fun m ζ hζ v hv => ?_) (fun w => ?_) fun w a b => (hE w a b).imp fun _ k => k.1, fun v c₀ c₁ hv a b i => ?_⟩
  · have := rw_gr (U.ρ : ℂ_[p]) ((rg p h α _ _ hp hα (hA i j)).1 n (p ^ 37 * p ^ ((n : ℝ) * (1 / (e + 1))) / ‖U.ρ‖) fun z u o => by
      obtain ⟨ψ, c, a, rfl, d, k⟩ := ex3 _ _ (lt _ _ _ o) (sk i j _)
      rw [hφ i j ψ c a d, le_div_iff₀' r0]
      exact gb n z ψ c o a fun γ hγ => (k γ hγ).trans (norm_koszulVector_le_one i j (lt _ _ _ o).le))
    rwa [nr, mul_div_cancel₀ _ r0.ne'] at this
  · obtain ⟨ψ, c, a, b, -, -⟩ := ex3 _ _ (lt _ _ _ (ov m ζ hζ z hz)) (symplecticForm_self₃ _)
    have := hY _ (lt _ _ _ (ov m ζ hζ z hz)) ψ _ (twistedCocycle_character_sub_one a) b
    have k := (((cr _ hV).2 _ _ _).1 (r2 _ _ a) (r2 _ _ a)).1.trans (t1 m z ψ c (b ▸ ov m ζ hζ z hz) a _ hV)
    rw [c0, zero_mul] at k
    rw [show S.cv ψ (ψ - 1) U.f U.v U.V = 0 from k, mul_zero] at this
    rw [this, ← b]; rfl
  · induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨ψ, c, a, b, rfl, d⟩ := hw
      have b' : ψ ∘ x = exponentialLinePoint α ζ 0 := b.trans (funext fun i => by simp [exponentialLinePoint])
      exact ⟨b' ▸ ks.2.1 _ _ a, by rw [← hY _ (lt _ _ _ (ov m ζ hζ 0 z0)) ψ c a b', d _ _ _ hV, mul_zero]⟩
    | zero => simp [sy]
    | add _ _ _ _ a b => simp [symplecticForm_add_right₂, a, b]
    | smul _ _ _ a => simp [symplecticForm_smul_right₂, a]
  · rw [hy w, hY _ (lt _ _ _ (ov 0 1 o1 0 z0)) _ _ (hm.1 w).1 (funext fun i => by simp [exponentialLinePoint]), (hm.1 w).2.1]
  · obtain ⟨w, E, k, l⟩ := rw_link mp hp hα hF h0 _ hE v hv
    have := k c₀ c₁ a fun i => by rw [(l i).1.1, (l i).1.2]; exact b i
    rw [← this.1, ← this.2]; exact (l i).2
end ProPGrothendieck.PadicSimpsonCocycles
