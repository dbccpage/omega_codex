import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CommutingPowersStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.SemilinearAction.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.ChainRule
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.UniversalCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.FoxCalculus

noncomputable section
namespace ProPGrothendieck.IR
open Matrix MvPowerSeries MvPowerSeries.WithPiTopology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
theorem exists_surjective_rational_part {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [CompactSpace Q] {O : Subgroup Q} {l : Q → ℂ_[p]} (ho : IsZeroExtendedHom O l) (l0 : l ≠ 0)
    (W : Submodule ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] W] (hW : ∀ y ∈ O, l y ∈ W) : ∃ (Λ : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p]) (m : O →* Multiplicative ℤ_[p]) (y : O), Continuous m ∧
      (∀ y : O, Λ (l y) = (m y).toAdd) ∧ m y = .ofAdd 1 := by
  have hW' : ∀ u, l u ∈ W := fun u => by
    by_cases m : u ∈ O
    · exact hW _ m
    · exact ho.2.1 u m ▸ W.zero_mem
  obtain ⟨u, n⟩ := Function.ne_iff.1 l0
  obtain ⟨Λ, n⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff ℚ_[p] _).1 n)
  have c : Continuous fun u => Λ (l u) := (Λ.domRestrict W).continuous_of_finiteDimensional.comp (ho.1.subtype_mk hW')
  obtain ⟨q, -, hq⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty c.norm.continuousOn
  have q0 : Λ (l q) ≠ 0 := fun o => n (norm_le_zero_iff.1 (by simpa [o] using hq (Set.mem_univ u)))
  have qU : q ∈ O := by_contra fun m => q0 (by rw [ho.2.1 q m, map_zero])
  have nm : ∀ y : O, ‖(Λ (l q))⁻¹ * Λ (l y)‖ ≤ 1 := fun y => by
    rw [← div_eq_inv_mul, norm_div]
    exact div_le_one_of_le₀ (hq (Set.mem_univ y.1)) (norm_nonneg _)
  refine ⟨(Λ (l q))⁻¹ • Λ, .mk' (fun y => .ofAdd ⟨_, nm y⟩) fun y z => Subtype.ext ?_, ⟨q, qU⟩, continuous_ofAdd.comp ((continuous_const.mul (c.comp continuous_subtype_val)).subtype_mk _),
    fun _ => rfl, Subtype.ext (inv_mul_cancel₀ q0)⟩
  change _ * Λ (l (y * z)) = _ * _ + _ * _
  rw [ho.2.2 _ y.2 _ z.2, map_add, mul_add]
theorem t3_eq {p : ℕ} [Fact p.Prime] {F F' : Multiplicative ℤ_[p] →* ℂ_[p]} (c : Continuous F) (c' : Continuous F') (h : F (.ofAdd 1) = F' (.ofAdd 1)) : F = F' :=
  MonoidHom.ext fun a => PadicInt.denseRange_natCast.induction_on (p := fun a => F (.ofAdd a) = F' (.ofAdd a)) a.toAdd (isClosed_eq (c.comp continuous_ofAdd) (c'.comp continuous_ofAdd)) fun n => by
    rw [← nsmul_one, ofAdd_nsmul, map_pow, map_pow, h]
theorem t3_lt {p : ℕ} [Fact p.Prime] {I : Type} {e : MvPowerSeries I ℤ_[p] →+* ℂ_[p]} (c : Continuous e) (i : I) : ‖e (X i)‖ < 1 := by
  have k := (c.tendsto 0).comp (isTopologicallyNilpotent_of_constantCoeff_zero (R := ℤ_[p]) (constantCoeff_X i))
  exact tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 (by simpa [Function.comp_def] using k)
theorem t3_holds : T3 := by
  intro p _ Q _ _ _ _ _ _ g a b G hp pp sf inn hG E _ _ _ _ κ M O O' h x χ _ _ cr _ _ u _ _ nt l ho kd
  classical
  obtain ⟨f1, f2, f3, f4⟩ := foxVectorStatement_holds p Q g a b G hp pp sf inn hG O h x χ cr u
  obtain ⟨h2, k1, -⟩ := surfaceFoxMatrixProducts_of foxVectorStatement_holds p Q g a b G hp pp sf inn hG O h x χ cr u
  have jm := foxMatrixStatement_of_foxVector foxVectorStatement_holds p Q g a b G hp pp sf inn hG O h x χ cr u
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
  let i0 : Fin h ⊕ Fin h := .inl ⟨0, by omega⟩
  have r0 : 2 * h - 2 ≠ 0 := by omega
  have kl := ((kl_of foxVectorStatement_holds (foxMatrixStatement_of_foxVector foxVectorStatement_holds) seriesVanishingAtTorsionPoints_holds p Q g a _ G hp pp sf inn hG O h x χ cr u (x i0) l (by simpa [u.2.2.2] using tt_x0 i0) (by
    rwa [Set.indicator_eq_self.2 fun v n => by_contra fun o => n (ho.2.1 v o)])).2.1).1 kd
  obtain ⟨ι, cι, eι⟩ := exists_continuous_eval_mvPowerSeries (p := p) (fun i : Fin h ⊕ Fin h => X (some i)) (by simp)
  have kι := tt_cc cι (by simp [eι])
  obtain ⟨f, cf, ef⟩ := exists_padic_power_one_add_X (p := p) (none : Option (Fin h ⊕ Fin h))
  have kf : ∀ v, constantCoeff (f v) = 1 := fun v => by simpa [sub_eq_zero] using X_dvd_iff.1 (tt_pow cf ef v.toAdd).2.1 0 rfl
  obtain ⟨φ, ⟨cφ, eφ⟩, -⟩ := f4 _ (ι.toMonoidHom.comp χ * f.comp m) ((cι.comp u.2.2.1).mul (cf.comp cm)) fun v => by simp [kι, c1, kf]
  replace eφ : ∀ v, φ (χ v) = ι (χ v) * f (m v) := DFunLike.congr_fun eφ
  have xφ : ∀ i, φ (1 + X i) = (1 + X (some i)) * f (.ofAdd (m (x i)).toAdd) := fun i => by
    rw [← u.2.2.2, eφ, u.2.2.2, map_add, map_one, eι]
    rfl
  have kφ := tt_cc cφ fun i => by simpa [kf] using congrArg constantCoeff (xφ i)
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] p
  have ev : ∀ w : Fin h ⊕ Fin h → ℂ_[p], (∀ i, ‖w i‖ < 1) → ∃ e : ttR p h →+* ℂ_[p], Continuous e ∧ (∀ i, e (X (some i)) = w i) ∧ e.toMonoidHom.comp f (.ofAdd 1) = ω := fun w hw => by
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
  have tr : ∀ (s : SurfacePowerSeriesRing p h →+* ℂ_[p]) ξ A, Continuous s → ξ = s.toMonoidHom.comp χ → ξ ≠ 1 → IsActionOnCohomology ξ k A → LinearMap.trace _ _ A = s t := fun s ξ A cs es n o => by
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
    refine ⟨continuous_induced_rng.2 (((hG c c1).1.comp continuous_subtype_val).congr fun v => (c2 v).symm), fun v w => Subtype.ext (by simp [c2]), fun v => ?_⟩
    rw [← inv_mul_cancel_right (k v) v, map_mul, (k1 _).2.1.2 fun l o => by simp [c3 l o], one_mul]
  obtain ⟨ρ, -, a1, -⟩ := tt_rep (R := SurfacePowerSeriesRing p h) (K := FractionRing (SurfacePowerSeriesRing p h)) u (fun y => (f1 y).imp fun _ k => k.1) T hT (g := 1) continuous_id (σ := .id _) continuous_id (τ := .id _) (fun _ => rfl) (n := 0) (y := 1)
    (fun _ => rfl) (by simp) (ev := .id _) continuous_id rfl (f2 _ _ continuous_id) ⟨i0, tt_x0 _⟩ fun _ => rfl
  let D : N →* FractionRing (SurfacePowerSeriesRing p h) := (detMonoidHom.comp ρ).comp ⟨⟨fun e => ⟨⇑e.1, e.1, e.2, rfl⟩, rfl⟩, fun _ _ => rfl⟩
  obtain rfl : δ = 1 := by
    rw [← Subgroup.map_subtype_commutator] at hk
    obtain ⟨k, hk, rfl⟩ := hk
    refine IsFractionRing.injective _ (FractionRing (SurfacePowerSeriesRing p h)) ((a1 ⟨_, _, kN, rfl⟩ _ _ _ j).2.symm.trans ?_)
    rw [map_one]
    exact congrArg Units.val (Abelianization.commutator_subset_ker D.toHomUnits hk)
  have ct : constantCoeff t = (2 * h - 2 : ℕ) := by
    obtain ⟨-, j1, w, w1, -, w2, w3⟩ := j
    rw [w2, map_sub, map_sub, AddMonoidHom.map_trace, j1, w1, Nat.cast_sub (by omega)]
    simp; ring
  refine ne (congrArg e (eq_of_pow_eq_of_constantCoeff_eq r0 ?_ (by rw [kι, kφ]) (by simpa [kφ, ct] using r0)))
  rw [← map_pow, ← map_pow, tt_gam cι eι cf ef cφ xφ fun d => Subtype.ext ?_]
  have := congrArg Λ (kl k (hN k kN) _ _ _ _ d j (mul_one _))
  simp only [map_sum, mul_comm (l _), zs, map_smul, m1, map_zero, smul_eq_mul] at this
  exact (map_sum PadicInt.Coe.ringHom _ _).trans ((Finset.sum_congr rfl fun i _ => (PadicInt.coe_mul _ _).trans (mul_comm _ _)).trans this)
end ProPGrothendieck.IR
