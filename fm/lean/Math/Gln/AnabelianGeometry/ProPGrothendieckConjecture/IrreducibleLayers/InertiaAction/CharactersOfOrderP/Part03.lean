import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.CharactersOfOrderP.Part02

noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses
open Matrix MvPowerSeries MvPowerSeries.WithPiTopology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
abbrev ttR (p : ℕ) [Fact p.Prime] (h : ℕ) : Type := MvPowerSeries (Option (FreeGeneratorIndex h)) ℤ_[p]
theorem t3_holds : T3 := by
  intro p _ Q _ _ _ _ _ _ g a G hp pp sf inn hG E _ _ _ _ κ _ _ M O O' h x χ _ _ _ cr _ _ u _ _ nt l ho kd
  classical
  obtain ⟨f1, f2, f3, f4⟩ := foxVectorStatement_holds p Q g a G hp pp sf inn hG O h x χ cr u
  obtain ⟨h2, k1, -⟩ := freeFoxMatrixProducts_of foxVectorStatement_holds p Q g a G hp pp sf inn hG O h x χ cr u
  have jm := foxMatrixStatement_of_foxVector foxVectorStatement_holds p Q g a G hp pp sf inn hG O h x χ cr u
  by_contra l0
  have c1 : ∀ y, constantCoeff (χ y) = 1 := fun y => by
    obtain ⟨α, -, k⟩ := f1 y
    simpa [sub_eq_zero] using congrArg constantCoeff k.symm
  have zs : ∀ (z : ℤ_[p]) (w : ℂ_[p]), zC p z * w = (z : ℚ_[p]) • w := fun z w => (Algebra.smul_def (z : ℚ_[p]) w).symm
  have := FiniteDimensional.span_of_finite ℚ_[p] (Set.finite_range fun i => l (x i))
  obtain ⟨Λ, m, y, cm, m1, m4⟩ := exists_surjective_rational_part ho l0 (Submodule.span ℚ_[p] (Set.range fun i => l (x i))) fun y o => by
    obtain ⟨α, k, -⟩ := f1 ⟨y, o⟩
    rw [show l y = _ from k ℂ_[p] ((zC p).comp constantCoeff) (SurfaceActionWeightCriterion.continuous_zC.comp (continuous_constantCoeff _)) (fun v => l v)
      (mem_continuousTwistedCocycles_iff₂.2 ⟨ho.1.comp continuous_subtype_val, fun v w => by simpa [c1] using ho.2.2 _ v.2 _ w.2⟩)]
    exact sum_mem fun i _ => zs _ _ ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let i0 : FreeGeneratorIndex h := 0
  have r0 : h ≠ 0 := by omega
  have kl := ((kl_of foxVectorStatement_holds (foxMatrixStatement_of_foxVector foxVectorStatement_holds) seriesVanishingAtTorsionPoints_holds p Q g a G hp pp sf inn hG O h x χ cr u (x i0) l (by simpa [u.2.2.2] using tt_x0 i0) (by
    rwa [Set.indicator_eq_self.2 fun v n => by_contra fun o => n (ho.2.1 v o)])).2.1).1 kd
  obtain ⟨ι, cι, eι⟩ := exists_continuous_eval_mvPowerSeries (p := p) (fun i : FreeGeneratorIndex h => X (some i)) (by simp)
  have kι := tt_cc cι (by simp [eι])
  obtain ⟨f, cf, ef⟩ := exists_padic_power_one_add_X (p := p) (none : Option (FreeGeneratorIndex h))
  have kf : ∀ v, constantCoeff (f v) = 1 := fun v => by simpa [sub_eq_zero] using X_dvd_iff.1 (tt_pow cf ef v.toAdd).2.1 0 rfl
  obtain ⟨φ, ⟨cφ, eφ⟩, -⟩ := f4 _ (ι.toMonoidHom.comp χ * f.comp m) ((cι.comp u.2.2.1).mul (cf.comp cm)) fun v => by simp [kι, c1, kf]
  replace eφ : ∀ v, φ (χ v) = ι (χ v) * f (m v) := DFunLike.congr_fun eφ
  have xφ : ∀ i, φ (1 + X i) = (1 + X (some i)) * f (.ofAdd (m (x i)).toAdd) := fun i => by
    rw [← u.2.2.2, eφ, u.2.2.2, map_add, map_one, eι]
    rfl
  have kφ := tt_cc cφ fun i => by simpa [kf] using congrArg constantCoeff (xφ i)
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] p
  have ev : ∀ w : FreeGeneratorIndex h → ℂ_[p], (∀ i, ‖w i‖ < 1) → ∃ e : ttR p h →+* ℂ_[p], Continuous e ∧ (∀ i, e (X (some i)) = w i) ∧ e.toMonoidHom.comp f (.ofAdd 1) = ω := fun w hw => by
    obtain ⟨e, c, k⟩ := exists_continuous_eval_X_eq (zC p) SurfaceActionWeightCriterion.continuous_zC (fun z => (SenTheoryCharts.norm_zC₂ z).trans_le z.norm_le_one) (fun j : Option _ => j.elim (ω - 1) w) (by
      rintro (_ | j)
      · exact HyperbolicCurves.norm_sub_one_lt_one_of_pow_prime_pow₃ (show ‖ω ^ p ^ 1 - 1‖ < 1 by simp [hω.pow_eq_one])
      · exact hw j)
    exact ⟨e, c, fun i => k _, by simp [ef, k]⟩
  obtain ⟨e₀, c₀, -, k₀⟩ := ev 0 (by simp)
  obtain ⟨ψ, N, A, B, cψ, n1, n2, hN, k, hk, oA, oB, ne⟩ := nt ((e₀.toMonoidHom.comp f).comp m) ((c₀.comp cf).comp cm)
    (fun o => hω.ne_one (Fact.out : p.Prime).one_lt (by rw [← k₀, ← m4]; exact DFunLike.congr_fun o y))
    (MonoidHom.ext fun v => DFunLike.congr_fun (t3_eq (F := e₀.toMonoidHom.comp f ^ p) (F' := 1) ((c₀.comp cf).pow p) continuous_const (by rw [MonoidHom.pow_apply, k₀, hω.pow_eq_one]; rfl)) (m v))
  obtain ⟨e₁, c₁, k₁⟩ := f3 ((TrivSqZeroExt.inlHom ℂ_[p] ℂ_[p]).toMonoidHom.comp ψ) (TrivSqZeroExt.continuous_inl.comp cψ)
  obtain ⟨e, c, s1, s2⟩ := ev _ (t3_lt (continuous_fst_eval c₁))
  have e1 : ψ = (e.comp ι).toMonoidHom.comp χ := by
    rw [continuous_eval_mvPowerSeries_ext (e := e.comp ι) (c.comp cι) (continuous_fst_eval c₁) fun i => by rw [RingHom.comp_apply, eι, s1]]
    exact MonoidHom.ext fun v => (congrArg TrivSqZeroExt.fst (DFunLike.congr_fun k₁ v).symm).trans (kl_F _ _).symm
  have e2 : ψ * (e₀.toMonoidHom.comp f).comp m = (e.comp φ).toMonoidHom.comp χ := by
    rw [t3_eq (c₀.comp cf) (c.comp cf) (k₀.trans s2.symm), e1]
    exact MonoidHom.ext fun v => by simp [eφ]
  have kN : k ∈ N := Subgroup.commutator_le_self N hk
  obtain ⟨⟨J, t, δ, j⟩, jk⟩ := jm k (hN k kN)
  have tr : ∀ (s : FreePowerSeriesRing p h →+* ℂ_[p]) ξ A, Continuous s → ξ = s.toMonoidHom.comp χ → ξ ≠ 1 → IsActionOnCohomology ξ k A → LinearMap.trace _ _ A = s t := fun s ξ A cs es n o => by
    obtain ⟨-, B, o', w, -⟩ := jk J t δ j _ s ξ cs es (by
      by_contra! z
      exact n (es.trans (MonoidHom.ext (kl_one f1 s fun i => by simpa using z i))))
    rwa [(induced_cohomology_map_unique o o' : A = B)]
  rw [tr _ _ _ (c.comp cι) e1 n1 oA, tr _ _ _ (c.comp cφ) e2 n2 oB] at ne
  let T : Submonoid (Function.End O) :=
    { carrier := {k | ∃ e ∈ N, ⇑e = k}
      one_mem' := ⟨1, N.one_mem, rfl⟩
      mul_mem' := by
        rintro _ _ ⟨c, c1, rfl⟩ ⟨d, d1, rfl⟩
        exact ⟨c * d, mul_mem c1 d1, rfl⟩ }
  have hT : ∀ k ∈ T, Continuous k ∧ (∀ u v, k (u * v) = k u * k v) ∧ ∀ y, χ (k y) = χ y := by
    rintro _ ⟨k, o, rfl⟩
    obtain ⟨⟨_, ⟨c, c1, rfl⟩, c2⟩, c3⟩ := hN k o
    refine ⟨continuous_induced_rng.2 (((hG c c1).comp continuous_subtype_val).congr fun v => (c2 v).symm), fun v w => Subtype.ext (by simp [c2]), fun v => ?_⟩
    rw [← inv_mul_cancel_right (k v) v, map_mul, (k1 _).2.1.2 fun l o => by simp [c3 l o], one_mul]
  obtain ⟨ρ, -, a1, -⟩ := tt_rep (R := FreePowerSeriesRing p h) (K := FractionRing (FreePowerSeriesRing p h)) u (fun y => (f1 y).imp fun _ k => k.1) T hT (g := 1) continuous_id (σ := .id _) continuous_id (τ := .id _) (fun _ => rfl) (n := 0) (y := 1)
    (fun _ => rfl) (by simp) (ev := .id _) continuous_id rfl (f2 _ _ continuous_id) ⟨i0, tt_x0 _⟩ fun _ => rfl
  let D : N →* FractionRing (FreePowerSeriesRing p h) := (detMonoidHom.comp ρ).comp ⟨⟨fun e => ⟨⇑e.1, e.1, e.2, rfl⟩, rfl⟩, fun _ _ => rfl⟩
  obtain rfl : δ = 1 := by
    rw [← Subgroup.map_subtype_commutator] at hk
    obtain ⟨k, hk, rfl⟩ := hk
    refine IsFractionRing.injective _ (FractionRing (FreePowerSeriesRing p h)) ((a1 ⟨_, _, kN, rfl⟩ _ _ _ j).2.symm.trans ?_)
    rw [map_one]
    exact congrArg Units.val (Abelianization.commutator_subset_ker D.toHomUnits hk)
  have ct : constantCoeff t = (h : ℕ) := by
    obtain ⟨-, j1, w2, -⟩ := j
    rw [w2, map_sub, AddMonoidHom.map_trace, j1]
    simp
  refine ne (congrArg e (eq_of_pow_eq_of_constantCoeff_eq r0 ?_ (by rw [kι, kφ]) (by simpa [kφ, ct] using r0)))
  rw [← map_pow, ← map_pow, tt_gam cι eι cf ef cφ xφ fun d => Subtype.ext ?_]
  have := congrArg Λ (kl k (hN k kN) _ _ _ _ d j (mul_one _))
  simp only [map_sum, mul_comm (l _), zs, map_smul, m1, map_zero, smul_eq_mul] at this
  exact (map_sum PadicInt.Coe.ringHom _ _).trans ((Finset.sum_congr rfl fun i _ => (PadicInt.coe_mul _ _).trans (mul_comm _ _)).trans this)
end ProPGrothendieck.IR.LogKillsPowerClasses
end
noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses
open MvPowerSeries TrivSqZeroExt
open scoped MvPowerSeries.WithPiTopology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
theorem foxMatrixStatement_holds : FreeFoxMatrixStatement := foxMatrixStatement_of_foxVector foxVectorStatement_holds
theorem y_KL : FreeDirectionsInSeriesRing := kl_of foxVectorStatement_holds foxMatrixStatement_holds seriesVanishingAtTorsionPoints_holds
theorem snd_dualNumberDeformedCharacter_eq : ForallFreeLayer fun p _ _ _ _ G O _ x _ => (∀ ψ ψ' : O →* DualNumber ℂ_[p], Continuous ψ → Continuous ψ' → (∀ i, ψ (x i) = ψ' (x i)) → ψ = ψ') ∧ ∀ ψ : O →* ℂ_[p], ∀ k, ∃ φ : continuousAdditiveHoms p O →ₗ[ℂ_[p]] ℂ_[p],
    Continuous ψ → ψ ≠ 1 → k ∈ HomologyTrivialStabilizer₂ p G O → ∀ l, (∃ γ, IsTracePowerOverDet (dualNumberDeformedCharacter ψ l) k γ) ∧ ∀ γ, IsTracePowerOverDet (dualNumberDeformedCharacter ψ l) k γ → γ.snd = φ l := by
  intro p _ Q _ _ _ _ _ _ g a G hp pp sf inn hG O h x χ hO hx
  obtain ⟨f1, -, f3, -⟩ := foxVectorStatement_holds p Q g a G hp pp sf inn hG O h x χ hO hx
  have j := foxMatrixStatement_holds p Q g a G hp pp sf inn hG O h x χ hO hx
  have ex : ∀ (ev : FreePowerSeriesRing p h →+* DualNumber ℂ_[p]) ψ, ev.toMonoidHom.comp χ = ψ → ∀ i, ev (X i) = ψ (x i) - 1 := fun ev ψ e i => by
    rw [← e, eq_sub_iff_add_eq', ← map_one ev, ← map_add, ← hx.2.2.2]; rfl
  refine ⟨fun ψ ψ' c c' e => ?_, fun ψ k => ?_⟩
  · obtain ⟨ev, u, v⟩ := f3 ψ c
    obtain ⟨ev', u', v'⟩ := f3 ψ' c'
    rw [← v, ← v', continuous_eval_mvPowerSeries_ext u u' fun i => by rw [ex _ _ v, ex _ _ v', e]]
  by_cases hh : Continuous ψ ∧ k ∈ HomologyTrivialStabilizer₂ p ((↑) '' (G : Set (MulAut Q))) O
  swap
  · exact ⟨0, fun c _ m => absurd ⟨c, m⟩ hh⟩
  obtain ⟨c, hk⟩ := hh
  obtain ⟨J, t, δ, hJ⟩ := (j k hk).1
  obtain ⟨u, hu⟩ := (isUnit_of_isFreeFoxMatrix hJ).exists_left_inv
  have e' : t ^ h * u * δ = t ^ h := by rw [mul_assoc, hu, mul_one]
  obtain ⟨e0, c0, v0⟩ := f3 _ (continuous_dualNumberDeformedCharacter c 0)
  refine ⟨∑ i, (ψ (x i) * klF e0 (pderiv (R := ℤ_[p]) i (t ^ h * u))) • (LinearMap.proj (x i)).comp (continuousAdditiveHoms p O).subtype, fun _ n _ l => ?_⟩
  obtain ⟨ev, hev, v⟩ := f3 _ (continuous_dualNumberDeformedCharacter c l)
  obtain ⟨⟨B⟩, A, A1, A2, A3⟩ := (j k hk).2 J t δ hJ _ ev _ hev v.symm (by
    by_contra! o
    refine n (MonoidHom.ext fun y => ?_)
    rw [← dualNumberDeformedCharacter_fst ψ l, ← v]
    exact kl_one f1 (klF ev) (fun i => by simpa [isUnit_iff_isUnit_fst, kl_F] using o i) y)
  have A4 : ev (t ^ h * u) * LinearMap.det A = LinearMap.trace _ _ A ^ Module.finrank (DualNumber ℂ_[p]) (TwistedFirstCohomology (dualNumberDeformedCharacter ψ l)) := by
    rw [A2, A3, ← map_mul, e', Module.finrank_eq_card_basis B, Fintype.card_fin, map_pow]
  refine ⟨⟨_, A, A1, A4⟩, ?_⟩
  rintro γ ⟨A', B1, B2⟩
  obtain rfl : A' = A := induced_cohomology_map_unique B1 A1
  rw [← A4, A3, ((isUnit_of_isFreeFoxMatrix hJ).map ev).mul_left_inj] at B2
  rw [B2, snd_eval_eq_sum_pderiv ev hev, continuous_eval_mvPowerSeries_ext (continuous_fst_eval hev) (continuous_fst_eval c0) fun i => by rw [kl_F, kl_F, ex _ _ v, ex _ _ v0, fst_sub, fst_sub, dualNumberDeformedCharacter_fst, dualNumberDeformedCharacter_fst], LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ex _ _ v, snd_sub, dualNumberDeformedCharacter_snd, snd_one, sub_zero]
  exact mul_right_comm _ _ _
theorem r3_of (t3 : T3) : R3 := by
  intro p pp Q _ _ _ _ _ _ g a G hp pr sf inn hG E _ _ _ _ κ _ τ M O O' h x χ cτ ck eG hO hO' le hx hM ir nt va
  have t := t3 p Q g a G hp pr sf inn hG E κ _ τ M O O' h x χ cτ ck eG hO hO' le hx hM ir nt
  obtain ⟨uq, gr⟩ := snd_dualNumberDeformedCharacter_eq p Q g a G hp pr sf inn hG O h x χ hO hx
  choose φ gr using gr
  by_contra nr
  apply va
  have : FiniteDimensional ℂ_[p] (continuousAdditiveHoms p O) := Module.Finite.of_injective ((LinearMap.funLeft ℂ_[p] ℂ_[p] x).comp (continuousAdditiveHoms p O).subtype) fun l m e => Subtype.ext (funext fun v => by
    have := uq _ _ (continuous_dualNumberDeformedCharacter (ψ := 1) continuous_const l) (continuous_dualNumberDeformedCharacter (ψ := 1) continuous_const m) fun i => by
      ext
      · rw [dualNumberDeformedCharacter_fst, dualNumberDeformedCharacter_fst]
      · rw [dualNumberDeformedCharacter_snd, dualNumberDeformedCharacter_snd]; exact congrArg _ (congrFun e i)
    simpa [dualNumberDeformedCharacter_snd] using congrArg (fun ψ => (ψ v).snd) this)
  let S : ℕ → Type := fun n => {ψ : O →* ℂ_[p] // Continuous ψ ∧ ∀ v, ψ v ^ p ^ n = 1}
  let K : ℕ → Submodule ℂ_[p] (continuousAdditiveHoms p O) := fun n => ⨅ ψ : S n, ⨅ _ : ψ.1 ≠ 1, ⨅ k ∈ HomologyTrivialStabilizer₂ p (cs G) O, (φ ψ.1 k).ker
  have mK : ∀ n l, l ∈ K n ↔ ∀ ψ : S n, ψ.1 ≠ 1 → ∀ k ∈ HomologyTrivialStabilizer₂ p (cs G) O, φ ψ.1 k l = 0 := fun n l => by simp only [K, Submodule.mem_iInf, LinearMap.mem_ker]
  have an : Antitone K := fun n m l z o => (mK _ _).2 fun ψ => (mK _ _).1 o ⟨ψ.1, ψ.2.1, fun v => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
    rw [pow_add, pow_mul, ψ.2.2, one_pow]⟩
  obtain ⟨N, hN⟩ := IsArtinian.monotone_stabilizes ⟨fun n => OrderDual.toDual (K n), an⟩
  obtain ⟨y, hy⟩ : ∃ y, χ y ≠ 1 := by
    obtain ⟨ψ, c, n, -⟩ := ir
    obtain ⟨ev, -, e⟩ := (foxVectorStatement_holds p Q g a G hp pr sf inn hG O h x χ hO hx).2.2.1 _ (continuous_dualNumberDeformedCharacter c 0)
    by_contra! o
    refine n (MonoidHom.ext fun v => ?_)
    rw [← dualNumberDeformedCharacter_fst ψ 0, ← e, MonoidHom.comp_apply, o, map_one]; rfl
  have bot : ∀ l ∈ K N, l = 0 := fun l m => by
    have e0 : ∀ v : O, Function.extend Subtype.val l.1 0 v.1 = l.1 v := Subtype.val_injective.extend_apply _ _
    have ho := additive_indicator_of_continuousAdditiveOn hO.1 (f := Function.extend Subtype.val l.1 0) ⟨continuousOn_iff_continuous_domRestrict.2 (l.2.1.congr fun v => (e0 v).symm), fun u a v b =>
      (e0 (⟨u, a⟩ * ⟨v, b⟩)).trans ((l.2.2 _ _).trans (congrArg₂ _ (e0 _).symm (e0 _).symm))⟩
    have e1 : ∀ v : O, (O : Set Q).indicator (Function.extend Subtype.val l.1 0) v.1 = l.1 v := fun v => (Set.indicator_of_mem v.2 _).trans (e0 v)
    have := t _ ho ((y_KL p Q g a G hp pr sf inn hG O h x χ hO hx y _ hy (by rwa [Set.indicator_indicator, Set.inter_self])).1.1 ?_)
    · exact Subtype.ext (funext fun v => (e1 v).symm.trans (congrFun this v))
    rintro ψ c - ⟨n1, n, n2⟩ s k hk A γ hA e
    let ψ0 : O →* ℂ_[p] := (fstHom ℂ_[p] ℂ_[p] ℂ_[p]).toMonoidHom.comp ψ
    have c0 : Continuous ψ0 := TrivSqZeroExt.continuous_fst.comp c
    have n0 : ψ0 ≠ 1 := fun o => n1 (DFunLike.congr_fun o y)
    have q : ψ = dualNumberDeformedCharacter ψ0 l := MonoidHom.ext fun v => by
      ext
      · exact (dualNumberDeformedCharacter_fst ψ0 l v).symm
      · rw [dualNumberDeformedCharacter_snd, s, e1]; rfl
    rw [(gr ψ0 k c0 n0 hk l).2 γ (q ▸ ⟨A, hA, e⟩)]
    exact (mK n l).1 (an (le_max_left n N) ((show K N = K _ from hN _ (le_max_right n N)) ▸ m)) ⟨ψ0, c0, n2⟩ n0 k hk
  let r : G →* MulAut O :=
    { toFun := fun c =>
        { toFun := fun v => ⟨c.1 v, hO.2 _ ⟨_, c.2, rfl⟩ _ v.2⟩
          invFun := fun v => ⟨c⁻¹.1 v, hO.2 _ ⟨_, c⁻¹.2, rfl⟩ _ v.2⟩
          left_inv := fun v => Subtype.ext (by simp)
          right_inv := fun v => Subtype.ext (by simp)
          map_mul' := fun u v => Subtype.ext (by simp) }
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have rc : ∀ c, Continuous (r c) := fun c => ((hG c c.2).comp continuous_subtype_val).subtype_mk _
  have fin : Finite (S N) := by
    have : Finite {z : ℂ_[p] | z ^ p ^ N = 1} := ((Polynomial.nthRootsFinset (p ^ N) (1 : ℂ_[p])).finite_toSet.subset fun z o =>
      (Polynomial.mem_nthRootsFinset (pow_pos pp.out.pos N) 1).2 o).to_subtype
    refine Finite.of_injective (fun ψ i => (⟨ψ.1 (x i), ψ.2.2 _⟩ : {z : ℂ_[p] | z ^ p ^ N = 1})) fun ψ ψ' e => Subtype.ext (MonoidHom.ext fun v => ?_)
    rw [← dualNumberDeformedCharacter_fst ψ.1 0, uq _ _ (continuous_dualNumberDeformedCharacter ψ.2.1 0) (continuous_dualNumberDeformedCharacter ψ'.2.1 0) fun i => ?_, dualNumberDeformedCharacter_fst]
    have : ψ.1 (x i) = ψ'.1 (x i) := congrArg Subtype.val (congrFun e i)
    ext
    · rw [dualNumberDeformedCharacter_fst, dualNumberDeformedCharacter_fst, this]
    · rw [dualNumberDeformedCharacter_snd, dualNumberDeformedCharacter_snd, this]
  let _ : MulAction G (S N) :=
    { smul := fun c ψ => ⟨ψ.1.comp (r c⁻¹).toMonoidHom, ψ.2.1.comp (rc _), fun v => ψ.2.2 _⟩
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  have fx : ∀ (c : G) (ψ : S N) v, ψ.1 ((r (c ^ Nat.card (Equiv.Perm (S N)))).symm v) = ψ.1 v := fun c ψ v => by
    have := DFunLike.congr_fun ((map_pow (MulAction.toPermHom G (S N)) c _).trans pow_card_eq_one') ψ
    exact DFunLike.congr_fun (congrArg Subtype.val this) v
  have pr : ∀ (c : G) (ψ : S N), (∀ v, ψ.1 ((r c).symm v) = ψ.1 v) → ψ.1 ≠ 1 → ∀ k ∈ HomologyTrivialStabilizer₂ p (cs G) O, ∀ l m, φ ψ.1 k l * φ ψ.1 k (continuousAdditiveHomComp (r c) (rc c) m) = φ ψ.1 k (continuousAdditiveHomComp (r c) (rc c) l) * φ ψ.1 k m := by
    rintro c ψ f n k hk l m
    have hk' : r c ∘ k ∘ (r c).symm ∈ HomologyTrivialStabilizer₂ p (cs G) O := by
      obtain ⟨⟨_, ⟨c', hc', rfl⟩, k1⟩, k2⟩ := hk
      exact ⟨⟨_, ⟨c.1 * c' * c.1⁻¹, G.mul_mem (G.mul_mem c.2 hc') (G.inv_mem c.2), rfl⟩, fun u => congrArg c.1 (k1 _)⟩, fun w cw u =>
        (k2 (w.comp (r c).toMonoidHom) (cw.comp (rc c)) ((r c).symm u)).trans (congrArg w ((r c).apply_symm_apply u))⟩
    have e : ∀ l, φ ψ.1 k (continuousAdditiveHomComp (r c) (rc c) l) = φ ψ.1 (r c ∘ k ∘ (r c).symm) l := fun l => by
      obtain ⟨⟨γ, A, A1, A2⟩, u⟩ := gr ψ.1 k ψ.2.1 n hk (continuousAdditiveHomComp (r c) (rc c) l)
      obtain ⟨A', B1, B2, B3⟩ := kl_cj' (ψ' := dualNumberDeformedCharacter ψ.1 l) (r c) (rc c) (rc c⁻¹) (fun v => by
        ext
        · rw [dualNumberDeformedCharacter_fst, dualNumberDeformedCharacter_fst, f]
        · rw [dualNumberDeformedCharacter_snd, dualNumberDeformedCharacter_snd, f]; simp [continuousAdditiveHomComp]) A1
      rw [← u γ ⟨A, A1, A2⟩, (gr ψ.1 _ ψ.2.1 n hk' l).2 γ ⟨A', B1, by rw [B2, B3, A2]⟩]
    rw [e, e, ← sub_eq_zero]
    by_contra o
    have hj : ∀ j, ![k, r c ∘ k ∘ (r c).symm] j ∈ HomologyTrivialStabilizer₂ p (cs G) O := fun j => by fin_cases j; exacts [hk, hk']
    choose γ hγ using fun i j : Fin 2 => (gr ψ.1 _ ψ.2.1 n (hj j) (![l, m] i)).1
    refine nr ⟨fun i => dualNumberDeformedCharacter ψ.1 (![l, m] i), _, .of γ, fun i => ⟨continuous_dualNumberDeformedCharacter ψ.2.1 _, hj i, hγ i⟩, fun v => by rw [dualNumberDeformedCharacter_fst, dualNumberDeformedCharacter_fst], (DFunLike.ne_iff.1 n).imp fun v o => by rwa [dualNumberDeformedCharacter_fst], ?_⟩
    rw [Matrix.det_fin_two]
    simp only [Matrix.map_apply, Matrix.of_apply, fun i j => (gr ψ.1 _ ψ.2.1 n (hj j) (![l, m] i)).2 _ (hγ i j)]
    exact o
  rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩
  lift c to G using hc
  lift c' to G using hc'
  refine ⟨Nat.card (Equiv.Perm (S N)), Nat.card_pos.ne', fun l cl v z z' e e' => ?_⟩
  let L : continuousAdditiveHoms p O := ⟨fun u => zC p (l u).toAdd, continuous_padicInt_to_padicComplex₂.comp cl, fun u w => by simp⟩
  have := bot _ ((mK N _).2 fun ψ n k hk => (map_sub _ _ _).trans (sub_eq_zero.2 (apply_comp_comm_of_mul_eq_mul (φ ψ.1 k) _ _ (pr _ ψ (fx c' ψ) n k hk) (pr _ ψ (fx c ψ) n k hk) L)))
  have := congrFun (congrArg Subtype.val (sub_eq_zero.1 this)) v
  have it : ∀ (c : G) n (u : O), (r (c ^ n) u : Q) = c.1^[n] u := fun c n u => by
    have := congrFun (Equiv.Perm.coe_pow (MulAut.toPerm Q c.1) n) u
    rw [← map_pow] at this
    exact this
  rw [Subtype.ext (e.trans (by rw [it, it]) : _ = (r (c ^ _) (r (c' ^ _) v) : Q)), Subtype.ext (e'.trans (by rw [it, it]) : _ = (r (c' ^ _) (r (c ^ _) v) : Q))]
  exact (AddMonoidHomClass.isometry_of_norm _ SenTheoryCharts.norm_zC₂).injective this
end ProPGrothendieck.IR.LogKillsPowerClasses
end
noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries Multiplicative
open scoped MvPowerSeries.WithPiTopology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {O : Subgroup Q}
theorem exists_stable_subgroup_killing_orderP_homs {I : Type} [Finite I] (x : I → O) (cr : IsOpen (O : Set Q)) (dn : ∀ D : Subgroup O, IsClosed (D : Set O) → (∀ i, x i ∈ D) → ∀ y, y ∈ D) {n : ℕ} (h : 1 ≤ n) :
    ∃ O' : Subgroup Q, (∀ y, y ∈ O' ↔ y ∈ O ∧ ∀ f : Q → ZMod (p ^ n), IsZeroExtendedHom O f → f y = 0) ∧ (IsOpen (O' : Set Q) ∧ ∀ κ : MulAut Q, Continuous κ → (∀ u ∈ O, κ u ∈ O) → ∀ u ∈ O', κ u ∈ O') ∧
      ∀ (H : Type) [Group H] (t : O →* H), Nat.card H = p → IsLocallyConstant t → ∀ y : O, y.1 ∈ O' → t y = 1 := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let T : {f : Q → ZMod (p ^ n) // IsZeroExtendedHom O f} → O →* Multiplicative (ZMod (p ^ n)) := fun f => .mk' (fun x => ofAdd (f.1 x)) fun u v => congrArg ofAdd (f.2.2.2 _ u.2 _ v.2)
  have cT : ∀ f, Continuous (T f) := fun f => continuous_ofAdd.comp (f.2.1.comp continuous_subtype_val)
  have : Finite {f : Q → ZMod (p ^ n) // IsZeroExtendedHom O f} := .of_injective (fun f i => T f (x i)) fun f f' e => Subtype.ext (funext fun y => by
    by_cases m : y ∈ O
    · exact dn ((T f).eqLocus (T f')) (isClosed_eq (cT f) (cT f')) (congrFun e) ⟨y, m⟩
    · exact (f.2.2.1 y m).trans (f'.2.2.1 y m).symm)
  have mem : ∀ y, y ∈ (⨅ f, (T f).ker).map O.subtype ↔ y ∈ O ∧ ∀ f : Q → ZMod (p ^ n), IsZeroExtendedHom O f → f y = 0 := fun y =>
    ⟨by rintro ⟨y, m, rfl⟩; exact ⟨y.2, fun f a => Subgroup.mem_iInf.1 m ⟨f, a⟩⟩, fun a => ⟨⟨y, a.1⟩, Subgroup.mem_iInf.2 fun f => a.2 _ f.2, rfl⟩⟩
  refine ⟨_, mem, ⟨cr.isOpenMap_subtype_val _ ?_, fun κ hκ s u hu => ?_⟩, fun H _ t c l y m => ?_⟩
  · rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun f => (isOpen_discrete {1}).preimage (cT f)
  · rw [mem] at hu ⊢
    refine ⟨s u hu.1, fun f hf => ?_⟩
    obtain ⟨f', hf', e⟩ := exists_extension_of_additive_on_open cr (fun x => f (κ x)) (hf.1.comp (hκ.comp continuous_subtype_val))
      fun x y => by rw [Subgroup.coe_mul, map_mul]; exact hf.2.2 _ (s _ x.2) _ (s _ y.2)
    exact (e ⟨u, hu.1⟩).symm.trans (hu.2 f' hf')
  · obtain ⟨ι, i⟩ := exists_injective_hom_zmod_prime_pow c h
    obtain ⟨f, hf, e⟩ := exists_extension_of_additive_on_open cr (fun x => (ι (t x)).toAdd) (l.comp fun v => (ι v).toAdd).continuous fun x y => by simp
    exact i (((e y).symm.trans (((mem _).1 m).2 f hf) : ι (t y) = 1).trans (map_one ι).symm)
theorem Va_of_le_of_St [CompactSpace Q] {G : Subgroup (MulAut Q)} {O' : Subgroup Q} (le : O' ≤ O) (s : IsOpenAndStable (cs G) O') (v : HasCommutingPowersOnHomology p (cs G) O') : HasCommutingPowersOnHomology p (cs G) O := by
  rintro _ ⟨k, m, rfl⟩ _ ⟨k', m', rfl⟩
  obtain ⟨n, n0, v⟩ := v _ ⟨k, m, rfl⟩ _ ⟨k', m', rfl⟩
  refine ⟨n, n0, fun l c y z z' e e' => ?_⟩
  have := O'.quotient_finite_of_isOpen s.1
  obtain ⟨N, N0, -, w⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.index_ne_zero_of_finite (H := O')) y.1
  have it : ∀ k ∈ G, ∀ u ∈ O', k^[n] u ∈ O' := fun k m => Set.MapsTo.iterate (s.2 _ ⟨k, m, rfl⟩) n
  have q : (z ^ N).1 = k^[n] (k'^[n] (y.1 ^ N)) ∧ (z' ^ N).1 = k'^[n] (k^[n] (y.1 ^ N)) := by simp only [iterate_map_pow, Subgroup.coe_pow, e, e', and_self]
  have := v (l.comp (Subgroup.inclusion le)) (c.comp (continuous_inclusion le)) ⟨_, w⟩ ⟨_, Set.mem_of_eq_of_mem q.1 (it k m _ (it k' m' _ w))⟩ ⟨_, Set.mem_of_eq_of_mem q.2 (it k' m' _ (it k m _ w))⟩ q.1 q.2
  exact pow_left_injective N0.ne' ((map_pow l z N).symm.trans (this.trans (map_pow l z' N)))
end
theorem detectsOrderPTranslations_of_freeLayerPair (t2 : T2) : ForallCompactFreeLayerPair fun p _ _ _ _ G _ O _ _ _ _ => LiesInFrattiniSubgroup p O → DetectsOrderPTranslations p (cs G) O := by
  intro p _ Q _ _ _ _ _ _ g a G hp pp sf inn hG E _ _ _ _ κ _ τ M O O' h x χ cτ ck eG cr cr' le u hM ir ph
  have : O.Normal := ⟨fun y m q => cr.2 _ ⟨_, inn ⟨q, rfl⟩, rfl⟩ y m⟩
  obtain ⟨e, ix⟩ := pp O cr.1 this
  refine t2 p Q g a G hp pp sf inn hG E κ _ τ M O O' h x χ cτ ck eG cr cr' le u hM ir Q MulAut.conj O.subtype inn (fun _ => rfl) (fun q => ⟨e, fun f o => funext fun y => ?_⟩) fun c k => MonoidHom.ext fun y =>
    ph c (continuous_of_continuousAt_one c ((continuousOn_iff_continuous_domRestrict.2 k).continuousAt (cr.1.mem_nhds O.one_mem))) y.2
  have m : q ^ p ^ e ∈ O := ix ▸ O.pow_index_mem q
  generalize q ^ p ^ e = v at m
  by_cases w : y ∈ O
  · have := o.2.2 _ (this.conj_mem y w v) _ m
    rw [inv_mul_cancel_right, o.2.2 _ m _ w, add_comm, add_left_inj] at this
    exact this.symm
  · exact (o.2.1 _ fun n => w (by simpa [mul_assoc] using this.conj_mem _ n v⁻¹)).trans (o.2.1 y w).symm
theorem freeLayerIrreducibility_of_steps (y1 : Y1) (y2 : Y2) (g3 : G3) (t2 : T2) (r3 : R3) : FreeLayerIrreducibilityStatement := by
  intro p _ Q _ _ _ _ _ _ g a G hp pp sf inn hG E _ _ _ _ κ _ τ M₀ O₀ O₁ h₀ x₀ χ₀ cτ ck eG c0 c1 l0 u0 m0 i0 n0 r0 B U cB s0
  suffices H : ∀ O, (IsOpenAndStable (cs G) O ∧ IsOpenAndStable ((↑) '' B) O ∧ ActsIrreduciblyOnLayer p (cs G) O ∧ DetectsOrderPTranslations p (cs G) O ∧ ¬ HasCommutingPowersOnHomology p (cs G) O) → ∃ O' ≤ O, ((IsOpenAndStable (cs G) O' ∧ IsOpenAndStable ((↑) '' B) O' ∧ ActsIrreduciblyOnLayer p (cs G) O' ∧ DetectsOrderPTranslations p (cs G) O' ∧ ¬ HasCommutingPowersOnHomology p (cs G) O') ∧ LiesInFrattiniSubgroup p O') ∧
      ∀ (H : Type) [Group H] (t : O →* H), Nat.card H = p → IsLocallyConstant t → ∀ y : O, y.1 ∈ O' → t y = 1 by
    obtain ⟨O, -, r, -⟩ := H O₀ ⟨c0, s0, i0, n0, r0⟩
    exact (exists_le_openSubgroup_of_frattini_descent pp _ (fun O r => H O r.1) r U).imp fun O o => ⟨o.1, o.2.1.1, o.2.1.2.1, o.2.2, o.2.1.2.2⟩
  rintro O ⟨cr, sB, ir, nt, va⟩
  obtain ⟨h, x, χ, uv⟩ := universalStatement_holds p Q g a G hp pp sf inn hG O cr.1
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen cr.1).isCompact
  have hO : ProP p O := fun N n _ => by
    obtain ⟨e, he⟩ := MarkedSurfaceGroups.exists_index_eq_pow_of_proP₂ pp ⟨N.map O.subtype, cr.1.isOpenMap_subtype_val _ n⟩
    exact ((Nat.dvd_prime_pow Fact.out).1 (show N.index ∣ p ^ e by rw [← he]; exact Dvd.intro _ (Subgroup.index_map_subtype _).symm)).imp fun _ => And.right
  have dn : ∀ D : Subgroup O, IsClosed (D : Set O) → (∀ i, x i ∈ D) → ∀ y, y ∈ D := fun D c m => mk_dense hO uv.2.1 D c m
  choose e ce he using fun s : Bool => exists_continuous_eval_mvPowerSeries (p := p) (fun i : FreeGeneratorIndex h => X (i, s)) fun i => by simp
  have hx : ∀ i, (e true).toMonoidHom.comp χ (x i) = 1 + X (i, true) ∧ (e false).toMonoidHom.comp χ (x i) = 1 + X (i, false) := fun i => by simp [uv.2.2.2, he]
  obtain ⟨M₁, h₁⟩ := exists_subgroup_fixing_additive_homs (p := p) (τ.ker.map κ) O
  have r2 := r3 p Q g a G hp pp sf inn hG E κ _ τ M₁ O O h x χ cτ ck eG cr cr le_rfl uv h₁ ir nt va
  obtain ⟨f, f0, hf⟩ := y2 p Q g a G hp pp sf inn hG O h x χ cr uv _ _ ((ce _).comp uv.2.2.1) ((ce _).comp uv.2.2.1) hx
    (y1 p Q g a G hp pp sf inn hG O h x χ cr uv _ _ ((ce _).comp uv.2.2.1) ((ce _).comp uv.2.2.1) hx ir r2)
  obtain ⟨n, n1, hn⟩ := ((Filter.eventually_ge_atTop 1).and (torsionPointsOffHypersurfaceGenerate_holds p _ f f0)).exists
  obtain ⟨O', mem, ⟨o', st⟩, k⟩ := exists_stable_subgroup_killing_orderP_homs (p := p) x cr.1 dn n1
  have cr' : IsOpenAndStable (cs G) O' := ⟨o', by rintro _ ⟨c, m, rfl⟩; exact st c (hG c m) (cr.2 _ ⟨c, m, rfl⟩)⟩
  have le : O' ≤ O := fun y m => ((mem y).1 m).1
  obtain ⟨M, hM⟩ := exists_subgroup_fixing_additive_homs (p := p) (τ.ker.map κ) O'
  have ph : LiesInFrattiniSubgroup p O' := fun t ct y m => k _ (t.comp O.subtype) (by simp) ((IsLocallyConstant.iff_continuous _).2 (ct.comp continuous_subtype_val)) ⟨y, le m⟩ m
  obtain ⟨h', x', χ', u'⟩ := universalStatement_holds p Q g a G hp pp sf inn hG O' o'
  suffices i' : ActsIrreduciblyOnLayer p (cs G) O' from ⟨O', le, ⟨⟨cr', ⟨o', by rintro _ ⟨c, m, rfl⟩; exact st c (cB c m) (sB.2 _ ⟨c, m, rfl⟩)⟩, i',
    detectsOrderPTranslations_of_freeLayerPair t2 p Q g a G hp pp sf inn hG E κ _ τ M O' O' h' x' χ' cτ ck eG cr' cr' le_rfl u' hM i' ph, mt (Va_of_le_of_St le cr') va⟩, ph⟩, k⟩
  refine g3 p Q g a G hp pp sf inn hG E κ _ τ M O O' h x χ cτ ck eG cr cr' le uv hM ir n mem nt r2 (top_unique (hn.ge.trans (Subgroup.closure_mono ?_)))
  rintro z ⟨ev, cv, v1, v2⟩ ψ' χ' ψ d1 d2 d3 d4
  refine hf ev ψ' χ' ψ n cv v2 d1 d3 (MonoidHom.ext (dn ((ψ ^ p ^ n).eqLocus 1) (isClosed_eq (d2.pow _) continuous_const) fun i => ?_)) (fun i => (d4 i).1)
    (dn (ψ.eqLocus ((C.comp ev).toMonoidHom.comp χ)) (isClosed_eq d2 (WithPiTopology.continuous_C.comp (cv.comp uv.2.2.1))) fun i => ?_)
  · change ψ (x i) ^ p ^ n = 1
    rw [(d4 i).2, ← map_pow, (mem_rootsOfUnity' _ _).1 (z i).2, map_one]
  · change ψ (x i) = C (ev (χ (x i)))
    rw [(d4 i).2, uv.2.2.2, map_add, map_one, v1]
theorem freeIrreducibleIffGram_holds : FreeIrreducibleIffGram := gi_of foxVectorStatement_holds foxMatrixStatement_holds seriesVanishingAtTorsionPoints_holds
theorem y_R1 : R1 := r1_of normalSubgroupsSpanEqually_holds
theorem freeTranslateGramDet_holds : FreeTranslateGramDetStatement := freeTranslateGramDet_of_first y_R1
theorem y_R3 : R3 := r3_of t3_holds
end ProPGrothendieck.IR.LogKillsPowerClasses
