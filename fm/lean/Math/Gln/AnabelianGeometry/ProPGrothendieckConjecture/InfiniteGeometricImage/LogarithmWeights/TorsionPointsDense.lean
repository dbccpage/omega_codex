import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.IntegralCombinations

noncomputable section
namespace ProPGrothendieck.SO.P
open PowerSeries Matrix
open scoped Classical
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SurfaceGroupOuterActions (IteratedDifference₂)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology
attribute [local instance 2000] tR
theorem exists_generators_map_det_ne_zero {R S I J : Type} [CommRing R] [CommRing S] [Fintype I] [Fintype J] [DecidableEq I] (φ : R →+* S) {T : Set (J → R)} (M : Matrix J I R) (v : I → J → R) (m : ∀ i, v i ∈ Submodule.span R T) (h : φ (of v * M).det ≠ 0) : ∃ w : I → T, φ ((of fun i => (w i).1) * M).det ≠ 0 := by
  choose c hc using fun i => Finsupp.mem_span_range_iff_exists_finsupp.1 ((congrArg (Submodule.span R) Subtype.range_coe).ge (m i))
  by_contra! o
  rw [show (of v * M).det = (detRowAlternating.compLinearMap M.vecMulLinear).toMultilinearMap fun i => ∑ t ∈ (c i).support, c i t • t.1 from congrArg (fun v => (of v * M).det) (funext hc).symm, MultilinearMap.map_sum_finset, map_sum] at h
  exact h (Finset.sum_eq_zero fun w _ => by rw [MultilinearMap.map_smul_univ, smul_eq_mul, map_mul]; exact mul_eq_zero_of_right _ (o w))
theorem exists_det_mul_transpose_map_ne_zero {R S S' T I J : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [CommRing S'] [Fintype I] [Fintype J] (φ : R →+* S) (ψ : R →+* S') {ξ ϖ δ : R} (x1 : Prime ξ) (x2 : ∀ f, ξ ∣ f → φ f = 0) (w0 : φ ϖ ≠ 0) (d0 : φ δ ≠ 0) {t : ℕ} {ω : T → J → R}
    {q : Matrix (Fin t) J R} {L : Matrix J (Fin t) R} (q2 : q * L = ϖ • 1) (q3 : ∀ ν, ∃ y, ω ν = y ᵥ* q) (q4 : ∀ b, ∃ f ≠ (0 : R), f • q b ∈ Submodule.span R (Set.range ω)) (M : I → J → R) (d1 : ∀ x, δ • x ∈ Submodule.span R (Set.range M))
    (Δ : ∀ ρ, (Fin ρ → T) × (Fin ρ → I) → R) (hΔ : ∀ ρ w, Δ ρ w = (of fun a b => ω (w.1 a) ⬝ᵥ M (w.2 b)).det) (o : ∀ ρ ≤ Fintype.card I, (∀ w, Δ ρ w = 0) ∨ ∃ s w D, Δ ρ w = ξ ^ s * D ∧ ψ D ≠ 0 ∧ ∀ w, ξ ^ s ∣ Δ ρ w) :
    ∃ Y : Matrix (Fin t) J S', (Y * (q.map ψ)ᵀ).det ≠ 0 := by
  choose Y hY using q3
  choose f f0 f1 using q4
  have fa : ∀ w, Δ t w = (of (Y ∘ w.1)).det * (of (M ∘ w.2) * qᵀ).det := fun w => by
    rw [hΔ, ← det_transpose (_ * _), ← det_mul, transpose_mul, transpose_transpose]
    exact congrArg det (Matrix.ext fun a b => (congrArg (· ⬝ᵥ _) (hY _)).trans (dotProduct_mulVec _ _ _).symm)
  obtain ⟨g, g0⟩ : ∃ g : Fin t → I, φ (of (M ∘ g) * qᵀ).det ≠ 0 := (exists_generators_map_det_ne_zero φ qᵀ (δ • Lᵀ) (fun i => d1 _) (by
    rw [show of (δ • Lᵀ) * qᵀ = δ • (q * L)ᵀ from (Matrix.smul_mul δ Lᵀ qᵀ).trans (congrArg (δ • ·) (transpose_mul q L).symm), q2]; simp [d0, w0])).elim fun w u => by
      choose g hg using fun i => (w i).2
      exact ⟨g, (show M ∘ g = _ from funext hg) ▸ u⟩
  have g1 : (of (M ∘ g) * qᵀ).det ≠ 0 := fun z => g0 (by rw [z, map_zero])
  obtain ⟨s, w, D, u1, u2, u3⟩ := (o t (Fintype.card_fin t ▸ Fintype.card_le_of_injective g fun a b u => by_contra fun n => g1 (det_zero_of_row_eq n (congrArg (M · ᵥ* qᵀ) u)))).resolve_left fun z =>
    (exists_generators_map_det_ne_zero (.id _) (of (M ∘ g))ᵀ _ f1 (by
      rw [show (of fun b => f b • q b) = diagonal f * q from Matrix.ext fun a b => (diagonal_mul f q a b).symm, Matrix.mul_assoc, det_mul, det_diagonal, ← det_transpose, transpose_mul]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun b _ => f0 b) g1)).elim fun w u => by
      choose ν hν using fun i => (w i).2
      exact u ((funext hν : ω ∘ ν = _) ▸ (hΔ t (ν, g)).symm.trans (z _))
  obtain ⟨y, hy⟩ := x1.pow_dvd_of_dvd_mul_right s (mt (x2 _) g0) (fa _ ▸ u3 (w.1, g))
  rw [fa, show (of (Y ∘ w.1)).det = _ from hy, mul_assoc, mul_right_inj' (pow_ne_zero s x1.ne_zero)] at u1
  rw [← u1, map_mul, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul] at u2
  exact ⟨_, right_ne_zero_of_mul u2⟩
abbrev gK {k : Type} [Field k] : PolynomialPowerSeries k⟦X⟧ →+* Polynomial k := (Polynomial.mapRingHom constantCoeff).comp constantCoeff
theorem exists_isCompl_of_minor_order {k T I : Type} [Field k] [CharZero k] [IsAlgClosed k] [Fintype I] {α β : k} (a0 : α ≠ 0) {r : ℕ} {μ : Fin r → k} {S} (h : IsSaturatedStable α β μ S) (ω : T → Fin r → PolynomialPowerSeries k⟦X⟧) (e : ∀ x, x ∈ S ↔ ∀ ν, ω ν ⬝ᵥ x = 0) (M : I → Fin r → PolynomialPowerSeries k⟦X⟧) {δ : PolynomialPowerSeries k⟦X⟧} (d0 : constantCoeff δ ≠ 0)
    (d1 : ∀ x, δ • x ∈ Submodule.span (PolynomialPowerSeries k⟦X⟧) (Set.range M)) (Δ : ∀ ρ, (Fin ρ → T) × (Fin ρ → I) → PolynomialPowerSeries k⟦X⟧) (hΔ : ∀ ρ w, Δ ρ w = (of fun a b => ω (w.1 a) ⬝ᵥ M (w.2 b)).det)
    (o : ∀ ρ ≤ Fintype.card I, (∀ w, Δ ρ w = 0) ∨ ∃ s w D, Δ ρ w = X ^ s * D ∧ gK D ≠ 0 ∧ ∀ w, X ^ s ∣ Δ ρ w) : ∃ S', IsCompl S S' := by
  obtain ⟨t, N, q, L, q0, q1, q2, q3, q4⟩ := l2_st a0 h ω e
  obtain ⟨Y, u2⟩ := exists_det_mul_transpose_map_ne_zero (R := PolynomialPowerSeries k⟦X⟧) constantCoeff gK X_prime (fun _ => X_dvd_iff.1) (by simp [X_ne_zero]) d0 q2 q3 q4 M d1 Δ hΔ o
  obtain ⟨P, hP⟩ := exists_det_mul_ne_zero_of_vecMul_injective (q.map (constantCoeff.comp (constantCoeff.comp ev))) fun v o => funext fun a => Polynomial.C_injective ((congrFun (eq_zero_of_mulVec_eq_zero u2 (v := Polynomial.C ∘ v) (by
    rw [← mulVec_mulVec, mulVec_transpose, show q.map gK = (q.map (constantCoeff.comp (constantCoeff.comp ev))).map Polynomial.C from Matrix.ext fun a b => (congrArg gK (congrFun₂ q0 a b)).symm.trans (Polynomial.map_C _),
      show _ ᵥ* _ = 0 from funext fun b => (RingHom.map_vecMul _ _ _ b).symm.trans (by rw [o]; exact map_zero _), mulVec_zero])) a).trans (map_zero _).symm)
  have iu : IsUnit (q * (P.map (C.comp C)).map io) := by
    rw [← q0, ← Matrix.map_mul]
    refine ((isUnit_iff_isUnit_det _).2 (isUnit_iff_constantCoeff.2 (isUnit_iff_constantCoeff.2 (Ne.isUnit ?_)))).map io.mapMatrix
    rw [← RingHom.comp_apply, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul]
    exact hP
  generalize (P.map (C.comp C)).map io = P at iu
  refine ⟨LinearMap.range P.mulVecLin, Submodule.disjoint_def.2 ?_, codisjoint_iff_le_sup.2 fun x _ => (mulVec_surjective_iff_isUnit.2 iu (q *ᵥ x)).elim fun y u =>
    Submodule.mem_sup.2 ⟨_, (q1 _).2 (by rw [mulVec_sub, mulVec_mulVec, u, sub_self]), _, ⟨y, rfl⟩, sub_add_cancel x (P *ᵥ y)⟩⟩
  rintro _ m ⟨y, rfl⟩
  rw [mulVec_injective_of_isUnit iu ((mulVec_mulVec _ _ _).symm.trans (((q1 _).1 m).trans (mulVec_zero _).symm)), map_zero]
theorem eval_eq_zero_of_torsion_points_dense {p : ℕ} [Fact p.Prime] {V I : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [Fintype I] {z : I → V} {χ : V →* MvPowerSeries I ℤ_[p]} (u : IsUniversalCharacterBasis z χ) {x : V → ℂ_[p]} (cx : Continuous x) (hx : ∀ a b, x (a * b) = x a + x b)
    {φ : V → ℂ_[p]} (cφ : Continuous φ) {F} (h : ∀ s ∈ FiniteOrderCharacters₂ p V, (∀ t, x t = 0 → s t = 1) → ∃ e : MvPowerSeries I ℤ_[p] →+ ℂ_[p], Continuous e ∧ (∀ t, e (χ t) = s t * φ t) ∧ e F = 0) (d : ℕ)
    {ev : MvPowerSeries I ℤ_[p] →+ ℂ_[p]} (c : Continuous ev) (q : ∀ t, ev (χ t) = x t ^ d / d.factorial * φ t) : ev F = 0 := by
  have := u.1
  obtain ⟨K, K0, hK⟩ := (isCompact_range cφ).isBounded.exists_pos_norm_le
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε ε0 => ?_)
  obtain ⟨δ, δ0, w⟩ := Metric.uniformContinuousOn_iff_le.1 ((isCompact_range cx).uniformContinuousOn_of_continuous (f := fun a : ℂ_[p] => a ^ d / d.factorial) (by fun_prop)) _ (div_pos ε0 K0)
  let B := IsUltrametricDist.ball_openAddSubgroup ℂ_[p] δ0
  let π : V →* Multiplicative (ℂ_[p] ⧸ B.toAddSubgroup) := .mk' (fun t => .ofAdd (x t)) fun a b => by rw [hx]; rfl
  have := QuotientAddGroup.discreteTopology (N := B.toAddSubgroup) B.isOpen
  have lc : IsLocallyConstant π.rangeRestrict := .desc _ Subtype.val ((IsLocallyConstant.iff_continuous fun t => (x t : ℂ_[p] ⧸ B.toAddSubgroup)).2 (QuotientAddGroup.continuous_mk.comp cx)) Subtype.val_injective
  have : Finite π.range := Set.finite_univ_iff.1 (π.rangeRestrict_surjective.range_eq ▸ lc.range_finite)
  choose r hr using π.rangeRestrict_surjective
  obtain ⟨a, ha⟩ := le_four (p := p) fun γ : π.range => x (r γ) ^ d / d.factorial
  let S (σ : π.range →* ℂ_[p]ˣ) := ((Units.coeHom _).comp σ).comp π.rangeRestrict
  have s1 σ : S σ ∈ FiniteOrderCharacters₂ p V := lc.comp ((Units.coeHom _).comp σ)
  choose E k1 k2 k3 using fun σ => h _ (s1 σ) fun t o => by rw [MonoidHom.comp_apply, show π.rangeRestrict t = 1 from Subtype.ext (by simp [π, o]), map_one]
  let Λ : MvPowerSeries I ℤ_[p] →+ ℂ_[p] := .mk' (fun f => ev f - ∑ σ ∈ a.support, a σ * E σ f) fun f g => by simp only [map_add, mul_add, Finset.sum_add_distrib]; ring
  have : Λ F ∈ (IsUltrametricDist.closedBall_openAddSubgroup ℂ_[p] ε0).toAddSubgroup := (denseRange_linearCombination_character u).induction_on (p := fun f => Λ f ∈ _) F
    (Metric.isClosed_closedBall.preimage (c.sub (continuous_finsetSum _ fun σ _ => (k1 σ).const_mul _))) fun b => by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine sum_mem fun t _ => ?_
    rw [map_zsmul]
    refine AddSubgroup.zsmul_mem _ (mem_closedBall_zero_iff.2 ?_) _
    rw [show Λ (χ t) = (x t ^ d / d.factorial - x (r (π.rangeRestrict t)) ^ d / d.factorial) * φ t by
      simp only [Λ, AddMonoidHom.mk'_apply, q, k2, ← ha, Finsupp.sum, sub_mul, Finset.sum_mul, mul_assoc]; rfl, ← div_mul_cancel₀ ε K0.ne']
    refine norm_mul_le_of_le ((dist_eq_norm _ _).symm.trans_le (w _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ ?_)) (hK _ ⟨t, rfl⟩)
    rw [dist_eq_norm, sub_eq_neg_add]
    exact (mem_ball_zero_iff.1 (QuotientAddGroup.eq.1 (congrArg Subtype.val (hr (π.rangeRestrict t))))).le
  simpa [Λ, k3] using mem_closedBall_zero_iff.1 this
set_option maxHeartbeats 400000 in
theorem existsComplementedPoint_of_gradedBasesMoments (hl : LogarithmsOnPolynomialFunctions) (ba : GradedBasesMoments) : ExistsComplementedPoint := by
  intro p _ Q _ _ _ _ _ _ g a' b' G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 θ d U hs op α β x a a0 pn K le nm un
  obtain ⟨r, ba⟩ := ba p Q g a' b' G₀ h1 h2 h3 h4 h5 E κ h6 h7 θ d U hs op α β x a a0 pn
  obtain ⟨hx, x0, -, -, ⟨D, hD⟩, ha⟩ := pn
  replace ha := fun m => (ha m _ rfl).1
  have H := ad_k hl p Q g a' b' G₀ h1 h2 h3 h4 h5 E κ h6 h7
  obtain ⟨h, z, χ, u⟩ := universalStatement_holds p Q g a' b' G₀ h1 h2 h3 h4 h5 U op
  obtain ⟨i, x0⟩ := l2_x (ub_of_uv h2 u) hx x0
  obtain ⟨c, c1, c2⟩ := l2_u h1 h2 u i
  choose T hT using l2_w le
  have o1 : (1 : U →* ℂ_[p]) ∈ FiniteOrderCharacters₂ p U := IsLocallyConstant.const 1
  have : Nonempty (SurfacePowerSeriesRing p h →+* PolynomialPowerSeries ℂ_[p]⟦X⟧) := (ev_ex hx ha o1 hD (ub_of_uv h2 u)).nonempty
  choose! ev e1 e2 e3 using fun t (ht : t ∈ FiniteOrderCharacters₂ p U) => ev_ex hx ha ht hD (ub_of_uv h2 u)
  have d0 : ∀ t, constantCoeff (PlaneCharacter x a t (z i) - 1) ≠ 0 := fun t => l2_c t (z i) ▸ Polynomial.C_ne_zero.2 (x0 t)
  have ed : ∀ t ∈ FiniteOrderCharacters₂ p U, ev t (χ (z i) - 1) = PlaneCharacter x a t (z i) - 1 := fun t m => by rw [map_sub, map_one, e1 t m]
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ∀ n ρ, (Fin ρ → T n) × (Fin ρ → Fin h ⊕ Fin h) → SurfacePowerSeriesRing p h, ∀ n ρ w, Δ n ρ w = (of fun a b => Finsupp.linearCombination ℤ (c (w.2 b)) (w.1 a)).det := ⟨_, fun _ _ _ => rfl⟩
  choose s F G f1 f2 f3 using fun n ρ => show ∃ s F G, ev 1 F = X ^ s * G ∧ constantCoeff G ≠ 0 ∧ ((∀ w, ev 1 (Δ n ρ w) = 0) ∨ (∃ w, Δ n ρ w = F) ∧ ∀ w, X ^ s ∣ ev 1 (Δ n ρ w)) by
    by_cases o : ∃ s w, coeff s (ev 1 (Δ n ρ w)) ≠ 0
    · obtain ⟨w, v⟩ := Nat.find_spec o
      have := fun w => X_pow_dvd_iff.2 fun m l => not_not.1 (not_exists.1 (Nat.find_min o l) w)
      exact (this w).elim fun G e => ⟨_, _, G, e, by rwa [e, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff] at v, .inr ⟨⟨w, rfl⟩, this⟩⟩
    exact ⟨0, 1, 1, by simp, by simp, .inl fun w => PowerSeries.ext fun m => not_not.1 fun v => o ⟨m, w, v⟩⟩
  obtain ⟨A, hA⟩ : ∃ A : Finset (ℕ × ℕ), ∀ n ≤ 2 * h, ∀ ρ ≤ 2 * h, (n, ρ) ∈ A := ⟨Finset.Iic (2 * h, 2 * h), fun n a ρ b => Finset.mem_Iic.2 ⟨a, b⟩⟩
  have pr : ∀ t ∈ FiniteOrderCharacters₂ p U, ∀ G : ℕ → ℕ → _, (∀ n ρ, ev t (F n ρ) = X ^ s n ρ * G n ρ) → coeff (∑ y ∈ A, s y.1 y.2) (ev t ((∏ y ∈ A, F y.1 y.2) * (χ (z i) - 1))) = constantCoeff ((∏ y ∈ A, G y.1 y.2) * (PlaneCharacter x a t (z i) - 1)) := fun t m G o => by
    simp only [map_mul (ev t), map_prod (ev t), o, ed t m, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_assoc, coeff_X_pow_mul', le_refl, if_true, Nat.sub_self, coeff_zero_eq_constantCoeff]
  obtain ⟨t, ht, t1, n, t2⟩ : ∃ t ∈ FiniteOrderCharacters₂ p U, (∀ y : U, x y = 0 → t y = 1) ∧ ∃ n, cf 0 n (∑ y ∈ A, s y.1 y.2) (ev t ((∏ y ∈ A, F y.1 y.2) * (χ (z i) - 1))) ≠ 0 := by
    by_contra! o
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun y (_ : y ∈ A) => f2 y.1 y.2) (d0 1) (Eq.trans (by rw [map_mul, map_prod]) ((pr 1 o1 G f1).symm.trans (Polynomial.ext fun n => PowerSeries.ext fun l => ?_)))
    exact eval_eq_zero_of_torsion_points_dense (ub_of_uv h2 u) (hx.1.comp continuous_subtype_val) (fun a b => hx.2.2 _ a.2 _ b.2) (φ := fun y => cf 0 n _ (ev 1 (χ y))) ((continuous_cf₂ ..).comp ((e2 1 o1).comp u.2.2.1)) (fun t m v => ⟨(kc 0 n _).toAddMonoidHom.comp (ev t), (continuous_cf₂ ..).comp (e2 t m),
      fun y => show cf _ _ _ (ev t _) = _ by rw [e1 t m, e1 1 o1, cf_Ex_eq, cf_Ex_eq, MonoidHom.one_apply]; ring, o t m v n⟩) l (ev := (kc l n _).toAddMonoidHom.comp (ev 1)) ((continuous_cf₂ ..).comp (e2 1 o1))
      fun y => show cf _ _ _ (ev 1 _) = _ by rw [e1 1 o1, cf_Ex_eq, cf_Ex_eq]; simp; ring
  obtain ⟨Ω, _, _, j, j', -, i', -, k⟩ := exists_common_field_on_leaf h2 h3 u hx o1 ht t1
  obtain ⟨k1, k2⟩ := one_mul t ▸ k a D ha hD
  have tr : ∀ f m, coeff m (ev 1 f) = 0 → coeff m (ev t f) = 0 := fun f m o => by
    have := congrFun (k2 _ _ (e2 1 o1) (e2 t ht) (e1 1 o1) (e1 t ht) _ (Submodule.smul_mem _ f (Submodule.subset_span (show (fun y => χ y - 1) ∈ _ from ⟨u.2.2.1.sub continuous_const, fun y w => by simp only [map_mul]; ring⟩)))).1 (z i)
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, ed 1 o1, ed t ht] at this
    rw [map_sub, show mp j.toRingHom _ = mp j'.toRingHom _ from congrFun k1 _, map_one, ← map_one (mp j'.toRingHom), ← map_sub] at this
    refine (Polynomial.map_eq_zero_iff (f := j'.toRingHom) i').1 ?_
    simpa [mp, o] using congrArg (coeff m) (mul_right_cancel₀ ((map_ne_zero_iff _ (l2_i i')).2 fun e => d0 t (by rw [e, map_zero])) this).symm
  have td : ∀ f m, X ^ m ∣ ev 1 f → X ^ m ∣ ev t f := fun f m o => X_pow_dvd_iff.2 fun l v => tr f l (X_pow_dvd_iff.1 o l v)
  choose G' g1 using fun n ρ => td _ _ ⟨_, f1 n ρ⟩
  replace t2 : gK ((∏ y ∈ A, G' y.1 y.2) * (PlaneCharacter x a t (z i) - 1)) ≠ 0 := fun o => t2 (by rw [cf, pr t ht G' g1, coeff_zero_eq_constantCoeff, ← Polynomial.coeff_map]; exact congrArg (·.coeff n) o)
  rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at t2
  refine ⟨t, ht, fun o => t2.2 ((congrArg _ (l2_c t _)).trans ((Polynomial.map_C _).trans (by rw [← coeff_zero_eq_constantCoeff_apply, map_sub, coeff_smul_rescale_exp]; simp [o]))), t1, fun n => ?_⟩
  have fz : WordKilledCocycles K (PlaneCharacter x a t) n ≤ PlaneCocycles (PlaneCharacter x a t) := fun c m => ((hT n _ c).1 m).1
  have kp := fun k m => (preserves_and_fixes_forms_of_trivial_on_homology (le (x := k) m)).1
  obtain l | l := le_total (2 * h) n
  · refine ⟨⊥, inf_bot_eq _, (sup_bot_eq _).trans (fz.antisymm fun c m => (mem_Fk_iff kp).2 ⟨m, fun _ _ _ => monotone_differenceFiltration l (((mem_Fk_iff kp).1 (long_words_kill_cocycles h1 h2 u le (fun k m => (le m).1.elim fun g e => e ▸ (h7 g).1) un (e2 t ht) (i := i) (fun o => d0 t ?_)
      ((show ev t ∘ χ = PlaneCharacter x a t from funext (e1 t ht)).symm ▸ m))).2 ..)⟩)⟩
    rw [← ed t ht, u.2.2.2, add_sub_cancel_left, o, map_zero]
  obtain ⟨b, μ, B, -, -, sb, -⟩ := ba t ht
  obtain ⟨M, m1, m2⟩ := l2_b sb.1 sb.2.1 (c2 _ _ (e2 t ht) (e1 t ht)).1 (c2 _ _ (e2 t ht) (e1 t ht)).2
  obtain ⟨d1, d2⟩ := l2_sd le H (log_pow_eq_smul hl p Q g a' b' G₀ h1 h2 h3 h4 h5 E κ h6 h7) op hs nm (fun c => coeff_planeCocycle_polynomial ht op fun O o => (H.2 O o).1) sb (hT n)
  obtain ⟨S, o⟩ := exists_isCompl_of_minor_order a0 d1 _ d2 Mᵀ (d0 t) (fun y => (range_mulVecLin M).le ⟨_, (mulVec_mulVec y M (of fun e a => b a (z e))).trans (by rw [m2, smul_mulVec, one_mulVec])⟩) (fun ρ w => ev t (Δ n ρ w)) (fun ρ w => by
    rw [hΔ, RingHom.map_det]
    exact congrArg det (Matrix.ext fun a b => (Finsupp.apply_linearCombination ℤ (ev t).toAddMonoidHom.toIntLinearMap _ _).trans ((congrArg (Finsupp.linearCombination ℤ · _) (m1 _).symm).trans (l2_l ..)))) fun ρ v => (f3 n ρ).imp
      (fun o w => PowerSeries.ext fun m => tr _ m (congrArg _ (o w))) fun ⟨⟨w, e⟩, o⟩ => ⟨_, w, _, e ▸ g1 n ρ, t2.1 _ (hA n l ρ (by simpa [two_mul] using v)), fun w => td _ _ (o w)⟩
  have rg := (Fintype.range_linearCombination _ b).trans sb.2.1
  rw [← Submodule.map_comap_eq_self (fz.trans rg.ge)]
  exact ⟨S.map _, by rw [← Submodule.map_inf _ sb.1.fintypeLinearCombination_injective, o.inf_eq_bot, Submodule.map_bot], by rw [← Submodule.map_sup, o.sup_eq_top, Submodule.map_top, rg]⟩
end ProPGrothendieck.SO.P
