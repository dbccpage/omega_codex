import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SenTheory.Lemmas.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SenTheory.Lemmas.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.FiniteOrbits.FrattiniQuotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part09

noncomputable section
namespace ProPGrothendieck.SO.G
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology Matrix
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac UnramifiedBaseExtension)
open scoped Pointwise
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
variable {p : ℕ} [Fact p.Prime]
section
variable {X : ClosedCurveField p} {t : X.Ω} {w : AbsoluteValue X.Ω ℝ}
def rimInertiaSubgroup (h : LiesOverDiscRim X t w) : Subgroup X.Au where
  carrier := AbsoluteValueInertiaSet X w
  one_mem' a _ := by simp
  mul_mem' {s s'} m m' a l := by
    have := (h.1 (s' a - a) a).trans (max_le (m' a l).le l)
    rw [sub_add_cancel] at this
    exact sub_add_sub_cancel (s (s' a)) (s' a) a ▸ (h.1 _ _).trans_lt (max_lt (m _ this) (m' a l))
  inv_mem' {s} m a l := by
    have : w (s⁻¹ a) ≤ 1 := not_lt.1 fun o => by
      have i : w (s⁻¹ a)⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ o
      have := (h.1 _ _).trans_lt (max_lt (m _ i.le) i)
      rw [sub_add_cancel, map_inv₀, automorphism_apply_inv_apply, map_inv₀] at this
      exact this.not_ge ((one_le_inv₀ (w.pos (by rintro rfl; norm_num at o))).2 l)
    have := m _ this
    rwa [automorphism_apply_inv_apply, w.map_sub] at this
theorem rim_comp_of_fixed (h : LiesOverDiscRim X t w) {s : X.Au} (f : s t = t) : LiesOverDiscRim X t (w.comp (f := (s : X.Ω →+* X.Ω)) s.injective) := by
  obtain ⟨a, b, z, r, r0, c⟩ := h
  refine ⟨fun x y => show w (s _) ≤ _ from map_add s x y ▸ a _ _, fun x => show w (s _) = _ by rw [← c_res_eq_apply_c, b, norm_padicAbsGaloisGroup_apply], (X.res s)⁻¹ z, r, r0, fun x => show w (s _) = _ from ?_⟩
  rw [map_sub, f, ← c_res_eq_apply_c, c, ← norm_padicAbsGaloisGroup_apply (X.res s) (x - _), map_sub]
  congr 3
  exact ((X.res s).apply_symm_apply z).symm
theorem s_ex (hp : p ≠ 2) (tr : Transcendental (Qb p) t) : ∃ w, LiesOverDiscRim X t w := by
  choose rt hrt using fun x : X.Ω => IsAlgClosed.exists_pow_nat_eq x (Fact.out : p.Prime).pos
  have n : ¬ (p : ℤ) ∣ (1 : Polynomial ℤ).coeff 0 := by simpa using mt Int.natCast_dvd_natCast.1 (Fact.out : p.Prime).not_dvd_one
  let c : AnnulusChart X := ⟨fun n => n.rec t fun _ x => rt x, tr, fun _ => hrt _, 1, le_rfl, 0, .inl rfl, 1, ⟨0, n⟩, fun _ => n⟩
  obtain ⟨g1, g2, -⟩ := chart_maximumPrinciple_holds p X hp c
  obtain ⟨v, v1, b, b0, b1, v2⟩ : ∃ v, c.LiesOverEnd v := by_contra fun o => one_ne_zero (g2 1 ((g1 1 0).1.2 ⟨fun _ _ => one_mem _, fun v e => (o ⟨v, e⟩).elim⟩))
  have na : ∀ x y, (v (x + y) : ℝ) ≤ max (v x : ℝ) (v y) := fun x y => by exact_mod_cast v.map_add x y
  exact ⟨⟨⟨fun x => v x, fun x y => by simp⟩, fun x => (v x).2, fun x => by simp, fun x y => (na x y).trans (max_le_add_of_nonneg (v x).2 (v y).2)⟩, na, fun a => congrArg NNReal.toReal (v1 a), 0, b, b0,
    fun a => (congrArg NNReal.toReal (v2 a)).trans (by simp)⟩
theorem s_in {σ : padicAbsGaloisGroup p} (h : σ ∈ padicInertiaSubgroup p) (c : Qb p) (l : ‖c‖ ≤ 1) : ‖σ c - c‖ < 1 := by
  obtain ⟨a, ⟨n, n0, e⟩, -, -, k⟩ := CurveTowers.C.exists_teichmuller_norm_sub_pow_lt_one l 0
  rw [pow_zero, pow_one] at k
  have q := Nat.one_lt_pow n0 (Fact.out : p.Prime).one_lt
  have : σ a = a := by
    rcases eq_or_ne a 0 with rfl | o
    · simp
    refine h ⟨a, IntermediateField.subset_adjoin _ _ ⟨p ^ n - 1, by omega, fun d => (Fact.out : p.Prime).not_dvd_one ?_, mul_right_cancel₀ o (by rw [← pow_succ, Nat.sub_add_cancel q.le, e, one_mul])⟩⟩
    exact (Nat.dvd_add_right d).1 (by rw [Nat.sub_add_cancel q.le]; exact dvd_pow_self p n0)
  rw [show σ c - c = σ (c - a) + -(c - a) by rw [map_sub, this]; ring]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (by rwa [norm_padicAbsGaloisGroup_apply, norm_neg, max_self])
theorem sen_quadratic_mulVec_eq_of_points (hp : p ≠ 2) {B S n} {ρ : _ → Matrix (Fin n) (Fin n) ℤ_[p]} (tr : Transcendental (Qb p) t) (fB : Set.Finite B) (m : t ∈ S) (r : X.IsFixingGroupRep S ρ) (u : X.IsUnramifiedAtPlaces S ρ t (X.PP t Bᶜ)) (a : ℂ_[p]) (A : Matrix (Fin n) (Fin n) ℂ_[p]) (y)
    (h : ∀ V ∈ X.PP t Bᶜ, ∀ T (β : ℂ_[p]) U, X.IsSenOperatorAt ρ V T → U = T + β • th X t (cx X ρ) V → a • U *ᵥ U *ᵥ y + A *ᵥ U *ᵥ y = a • T *ᵥ T *ᵥ y + A *ᵥ T *ᵥ y) {V W T U} (v : V ∈ X.PP t Bᶜ) (w : W ∈ X.PP t Bᶜ)
    (k : X.IsSenOperatorAt ρ V T) (l : X.IsSenOperatorAt ρ W U) : a • T *ᵥ T *ᵥ y + A *ᵥ T *ᵥ y = a • U *ᵥ U *ᵥ y + A *ᵥ U *ᵥ y := funext fun i => by
  have e : ∀ T : Matrix (Fin n) (Fin n) ℂ_[p], MvPolynomial.eval (fun i : Fin n × Fin n => T i.1 i.2) (.C a * ∑ j, .X (i, j) * ∑ k, .X (j, k) * .C (y k) + ∑ j, .C (A i j) * ∑ k, .X (j, k) * .C (y k)) =
    (a • T *ᵥ T *ᵥ y + A *ᵥ T *ᵥ y) i := fun T => by simp [mulVec, dotProduct, -mulVec_mulVec]
  exact (e _).symm.trans ((senTheory_second_statement_holds p X hp t B S n ρ tr fB m r u _ (fun V v T β k => (e _).trans ((congrFun (h V v T β _ k rfl) i).trans (e _).symm)) V v W w T U k l).trans (e _))
end
variable {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} (W : UnramifiedBaseExtension Z) {n : ℕ} {ρ : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p]}
theorem s_fin (K : Subgroup Z.E) (c : IsClosed (K : Set Z.E)) (h : ∀ᶠ e in 𝓝 1, e ∈ K → ρ e = 1) : (ρ '' K).Finite := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 c.isCompact
  rw [Set.image_eq_range]
  refine IsLocallyConstant.range_finite ((IsLocallyConstant.iff_eventually_eq _).2 fun q => ?_)
  filter_upwards [Continuous.tendsto' (f := fun y : K => q.1⁻¹ * y) (by fun_prop) q 1 (by simp) h] with y m
  simpa [← map_mul] using congrArg (ρ q * ·) (m (mul_mem (inv_mem q.2) y.2))
theorem s_cl {t w} (h : LiesOverDiscRim W.X t w) : IsClosed ((rimInertiaSubgroup h).comap W.π : Set Z.E) := by
  have : ((rimInertiaSubgroup h).comap W.π : Set Z.E) = ⋂ a, (fun e => W.π e a) ⁻¹' {b | w a ≤ 1 → w (b - a) < 1} := Set.ext fun e => by rw [Set.mem_iInter]; rfl
  exact this ▸ isClosed_iInter fun a => ⟨SurfaceActionWeightCriterion.isLocallyConstant_pi_apply W a {b | w a ≤ 1 → w (b - a) < 1}ᶜ⟩
variable {W} {U : OpenSubgroup Z.E} {T σ} (n1 : U.toSubgroup.Normal) (hT : U.toSubgroup.map W.π = W.X.PointwiseFixingSubgroup T) (fT : Set.Finite T) (d : ∀ e ∈ U, cx W.X σ (W.π e) = bc (ρ e))
include n1 hT fT d
theorem senOperator_conj_of_geometric {V Θ} (h : W.X.IsSenOperatorAt σ V Θ) {g} (g1 : Z.pr g = 1) : W.X.IsSenOperatorAt σ (W.π g • V) (bc (ρ g) * Θ * bc (ρ g⁻¹)) := by
  obtain ⟨P, S, fS, h⟩ := h
  let u : GL (Fin n) ℂ_[p] := ((algebraMap ℚ_[p] ℂ_[p]).mapMatrix.toMonoidHom.comp ρ).toHomUnits g
  refine ⟨u * P, W.π g '' S ∪ T, (fS.image _).union fT, fun s m k l l1 l2 => ?_⟩
  obtain ⟨y, a, rfl⟩ := hT.ge (Fx_le_Fx_of_subset Set.subset_union_right m)
  have r1 : W.X.res (W.π (g⁻¹ * y * g)) = W.X.res (W.π y) := by simp [← projection_eq_restriction_comp, g1]
  have := h (W.π (g⁻¹ * y * g)) (by rw [map_mul, map_mul, map_inv]; exact conj_mem_fixer_of_maps_to m fun x o => .inl ⟨x, o, rfl⟩) (by rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, k, inv_smul_smul]) l l1
    (by rw [l2, ClosedCurveField.χ, MonoidHom.comp_apply, MonoidHom.comp_apply, r1])
  have f := SurfaceGroupOuterActions.C.exp_conj_mul_eq_mul_exp u (zC p l • Θ)
  rw [mul_smul_comm, smul_mul_assoc] at f
  rw [r1] at this
  change cx W.X σ _ * _ = _ at this ⊢
  rw [d _ (n1.conj_mem' _ a g)] at this
  rw [d _ a, Units.val_mul, ← mul_assoc]
  erw [f, SurfaceGroupOuterActions.C.map_smul_bc_mul]
  rw [mul_assoc, ← this, ← mul_assoc, ← mul_assoc]
  congr 1
  change _ = bc (ρ g) * _
  simp [bc, ← Matrix.map_mul, ← map_mul, mul_assoc]
end ProPGrothendieck.SO.G
