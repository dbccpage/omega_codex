import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.Divisors.ZeroDivisor
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PairingCommuting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Pairs.AbelianStep
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.HomologyLemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.InversePoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.LinearAlgebra.UniversalCharacter

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.C MvPowerSeries Module Submodule
open scoped MvPowerSeries.WithPiTopology
theorem le_sup_and_inf_eq_of_finrank_complementary {K E : Type} [Field K] [AddCommGroup E] [Module K E] {A B Z L : Submodule K E} {d r : ℕ} (z : finrank K Z = d + 1) (l : finrank K L = 1) (a : L ≤ A ∧ A ≤ Z) (b : L ≤ B ∧ B ≤ Z) (rd : r ≤ d) :
    (finrank K A ≤ d - r + 1 → finrank K B ≤ r + 1 → Z ≤ A ⊔ B → A ⊓ B = L) ∧ (finrank K A = d - r + 1 → finrank K B = r + 1 → A ⊓ B = L → Z ≤ A ⊔ B) := by
  have : FiniteDimensional K Z := .of_finrank_eq_succ z
  have := finiteDimensional_of_le a.2
  have := finiteDimensional_of_le b.2
  have e := finrank_sup_add_finrank_inf_eq A B
  exact ⟨fun _ _ w => (eq_of_le_of_finrank_le (le_inf a.1 b.1) (by rw [(sup_le a.2 b.2).antisymm w] at e; omega)).symm, fun _ _ w => (eq_of_le_of_finrank_le (sup_le a.2 b.2) (by rw [w] at e; omega)).ge⟩
theorem g2_rk {A K J : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Field K] {e : A →+* K} (iv : Function.Injective e) {W Z : Submodule A (J → A)} [f : Module.Finite A Z] (l : W ≤ Z) (w : vs e Z ≤ vs e W) :
    ∃ a : A, a ≠ 0 ∧ ∀ c ∈ Z, a • c ∈ W := by
  have := finite_of_le_of_isNoetherianRing l
  have rk : ∀ (W : Submodule A (J → A)) [Module.Finite A W], finrank K (vs e W) = finrank A W := fun W _ =>
    let ⟨_, a, b⟩ := finrank_valueSpan_eq_off_hypersurface (C := K) (f := 0) (by simpa using Ideal.isPrime_bot) W (.inl rfl); b _ ((map_ne_zero_iff _ iv).2 fun z => a (z ▸ dvd_rfl))
  obtain ⟨T, hT⟩ := Module.Finite.iff_fg.1 f
  choose! a a0 a1 using fun s (m : s ∈ Z) => exists_smul_mem_of_le_of_finrank_le l (by rw [← rk, ← rk, (vs_mono₂ _ l).antisymm w]) m
  refine ⟨∏ s ∈ T, a s, Finset.prod_ne_zero_iff.2 fun s m => a0 s (hT.le (subset_span m)), fun c o => (span_le (p := comap (LinearMap.lsmul _ _ (∏ s ∈ T, a s)) _)).2 (fun s m => ?_) (hT.ge o)⟩
  obtain ⟨t, q⟩ := Finset.dvd_prod_of_mem a m
  rw [q, mul_comm]
  exact mem_comap.2 (by rw [LinearMap.lsmul_apply, mul_smul]; exact smul_mem _ _ (a1 s (hT.le (subset_span m))))
theorem g2_b1 {p : ℕ} [Fact p.Prime] {V : Type} [Group V] {ψ : Pt p V} (a : ψ ≠ 1) : finrank ℂ_[p] (TwistedCoboundaries ψ) = 1 := finrank_span_singleton fun z => a (MonoidHom.ext fun s => sub_eq_zero.1 (congrFun z s))
section
variable {V R : Type} [Group V] [TopologicalSpace V] [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] (F : Subgroup V) (y : V) (χ χ' : V →* R)
def divisorLinearMap : (V → R) →ₗ[R] F → R := .pi fun f => (χ y - 1) • .proj f.1 - (χ f - 1) • .proj y
abbrev boundariesOnSubmodule : Submodule R (V → R) := ContinuousTwistedCocycles χ ⊓ LinearMap.ker (divisorLinearMap F y χ)
def boundariesOrthogonal : Submodule R (V → R) := ContinuousTwistedCocycles χ ⊓ ⟨⟨⟨{c | ∀ v ∈ boundariesOnSubmodule F y χ', ∃ b : V → R, Continuous b ∧ ∀ s t, b (s * t) = b s + b t + v s * χ s * c t}, fun a b v m => let ⟨s, s1, s2⟩ := a v m; let ⟨t, t1, t2⟩ := b v m
  ⟨s + t, s1.add t1, fun _ _ => by simp only [Pi.add_apply, s2, t2]; ring⟩⟩, fun _ _ => ⟨0, continuous_const, by simp⟩⟩, fun r _ a v m => let ⟨s, s1, s2⟩ := a v m; ⟨r • s, s1.const_smul r, fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul, s2]; ring⟩⟩
variable {F y χ}
omit [TopologicalSpace V] [TopologicalSpace R] [IsTopologicalRing R] in
theorem g2_t {c} : c ∈ LinearMap.ker (divisorLinearMap F y χ) ↔ ∀ f ∈ F, (χ y - 1) * c f = (χ f - 1) * c y := by simp [divisorLinearMap, funext_iff, sub_eq_zero]
end
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {U F : Subgroup Y.Q} {h : ℕ} {x : Fin h ⊕ Fin h → U} {χ χ' : U →* SurfacePowerSeriesRing p h} {y : U}
theorem g2_kf {ψ : Pt p U} (m : y.1 ∈ F) (n : ψ y ≠ 1) : Kf F U ψ = boundariesOnSubmodule (F.subgroupOf U) y ψ := le_antisymm (span_le.2 (by exact fun c ⟨a, s, b⟩ => ⟨a, g2_t.2 fun f o => by rw [b f o, b y m]; ring⟩))
  fun c a => subset_span ⟨a.1, c y / (ψ y - 1), fun f o => by rw [div_mul_eq_mul_div, mul_comm, ← g2_t.1 a.2 f o, mul_div_cancel_left₀ _ (sub_ne_zero.2 n)]⟩
variable (u : IsUniversalSurfaceCharacter x χ)
include u
set_option maxHeartbeats 400000 in
theorem pairing_integral_series_eq_zero_iff (k : χ' * χ = 1) : ∃ κ : _ → _ → SurfacePowerSeriesRing p h, ∀ ev : SurfacePowerSeriesRing p h →+* ℂ_[p], Continuous ev → ∀ ψ ψ', ψ = ev.toMonoidHom.comp χ → ψ' = ev.toMonoidHom.comp χ' → ∀ v ∈ ContinuousTwistedCocycles ψ', ∀ c ∈ ContinuousTwistedCocycles ψ, ∀ z, z = ∑ i, ∑ j, ev (κ i j) * v (x i) * c (x j) →
    (z = 0 → ∃ b, VirtuallySolubleAction.IsCupProductPrimitive₂ ψ' ψ v c b ∧ b ∘ x = 0) ∧ ∀ b, VirtuallySolubleAction.IsCupProductPrimitive₂ ψ' ψ v c b → z = 0 := by
  classical
  let π : FreeGroup (Fin h ⊕ Fin h) →* U := FreeGroup.lift x
  let r : FreeGroup (Fin h ⊕ Fin h) := rel (.of ∘ .inl) (.of ∘ .inr)
  have πr : π r = 1 := (ProSigmaSurfaceGroups.rel_comp_map π _ _).symm.trans (by simpa [π, Function.comp_def] using u.2.1.2.1)
  choose δ d1 d2 using fun (φ : U →* SurfacePowerSeriesRing p h) i => exists_freeGroup_cochain_eq (φ.comp π) 1 (v := 0) (c := 0) (by simp) (by simp) (Pi.single i 1)
  simp only [MonoidHom.one_apply, mul_one, Pi.zero_apply, add_zero, mul_zero] at d2
  choose β b1 b2 using fun i j => exists_freeGroup_cochain_eq _ _ (d2 χ' i) (d2 χ j) 0
  refine ⟨fun i j => β i j r, fun ev c0 ψ ψ' e e' v hv c hc z ez => ?_⟩
  have k' : ∀ s, ψ' s * ψ s = 1 := fun s => by rw [e, e']; exact (map_mul ev _ _).symm.trans ((congrArg ev (DFunLike.congr_fun k s)).trans ev.map_one)
  have a1 : ∀ s t, v (π (s * t)) = v (π s) + ψ'.comp π s * v (π t) := fun s t => by rw [map_mul, (mem_Zc_iff_continuous_cocycle.1 hv).2]; rfl
  have a2 : ∀ s t, c (π (s * t)) = c (π s) + ψ.comp π s * c (π t) := fun s t => by rw [map_mul, (mem_Zc_iff_continuous_cocycle.1 hc).2]; rfl
  have key : ∀ B : _ → ℂ_[p], (∀ s t, B (s * t) = B s + ψ'.comp π s * ψ.comp π s * B t + v (π s) * ψ.comp π s * c (π t)) → B r = z := fun B hB => by
    rw [eq_add_of_sub_eq (twistedCocycle_rel (c := fun s => B s - ∑ i, ∑ j, ev (β i j s) * v (π (.of i)) * c (π (.of j))) (fox_derivative_aux_key ev (v := fun s => v (π s)) (c := fun s => c (π s)) (ψ := ψ'.comp π) (χ := ψ.comp π) (d1 χ') (d2 χ') (d1 χ) (d2 χ) b2 (by simp [e']) (by simp [e]) a1 a2 hB) (.of ∘ .inl) (.of ∘ .inr)), ez]
    simp [π, r, k', -Fintype.sum_sum_type]
  refine ⟨fun z0 => ?_, fun b w => (key (b ∘ π) fun s t => by simp [w.2]).symm.trans (by simpa [πr, twistedCocycle_one (mem_Zc_iff_continuous_cocycle.1 hv).2] using w.2 1 1)⟩
  obtain ⟨B, B1, B2⟩ := exists_freeGroup_cochain_eq (ψ'.comp π) (ψ.comp π) (v := fun s => v (π s)) (c := fun s => c (π s)) a1 a2 0
  obtain ⟨E, hE⟩ := exists_evaluation_universalCharacter (ub_of_uv (proP_surfaceGroup Y) u)
  obtain ⟨c2, e2⟩ := hE ψ' (continuous_of_mul_eq_one (MonoidHom.ext k') (e ▸ c0.comp u.2.2.1))
  obtain ⟨e₀, c1, e1⟩ := exists_continuous_eval_X_eq (zC p) SurfaceActionWeightCriterion.continuous_zC (fun z => (SenTheoryCharts.norm_zC₂ z).trans_le z.norm_le_one) (fun q : _ × Bool => bif q.2 then ev (X q.1) else E ψ' (X q.1)) (by rintro ⟨i, _ | _⟩; exacts [norm_map_X_lt_one c2 i, norm_map_X_lt_one c0 i])
  let M : _ →* Matrix (Fin 3) (Fin 3) ℂ_[p] := ⟨⟨fun s => !![ψ' (π s) * ψ (π s), v (π s) * ψ (π s), B s; 0, ψ (π s), c (π s); 0, 0, 1], by
    simp [Matrix.one_fin_three, twistedCocycle_one (mem_Zc_iff_continuous_cocycle.1 hv).2, twistedCocycle_one (mem_Zc_iff_continuous_cocycle.1 hc).2, show B 1 = 0 by simpa [twistedCocycle_one (mem_Zc_iff_continuous_cocycle.1 hv).2] using B2 1 1]⟩, fun s t => by
      dsimp only; rw [a1, a2, B2]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring⟩
  exact exists_pr_comp_eq_of_rel_eq_one Y.odd (proP_surfaceGroup Y) u c1 c0 c2 (fun i => ⟨e1 _, e1 _⟩) (MonoidHom.ext fun s => (e2 s).symm) e hv hc (M.toHomUnits ∘ .of) (fun i => by simp [M, π, B1]) ((ProSigmaSurfaceGroups.rel_comp_map M.toHomUnits _ _).trans (Units.ext (by
    show M r = 1
    simp [M, πr, key B B2, z0, Matrix.one_fin_three, twistedCocycle_one (mem_Zc_iff_continuous_cocycle.1 hv).2, twistedCocycle_one (mem_Zc_iff_continuous_cocycle.1 hc).2])))
theorem g2_n1 {f} (q : ∀ j, f ∣ (uc p U ∘ x - 1) j) : IsUnit f := by
  have rq := u_as' (characterFamilyRegularity_of boundedRingNoetherianFactorial_holds) Y U h x χ U u (fv_holds₂ (ub_of_uv (proP_surfaceGroup Y) u)) (uc p U) id (.id _) 1 one_mem_finiteOrderCharacters_point continuous_id continuous_id (fun _ => rfl) fun _ _ => (mul_one _).symm
  have i : Fin h := ⟨0, zero_lt_two.trans_le u.2.1.1⟩
  generalize uc p U ∘ x - 1 = ξ at rq q
  obtain ⟨s, hs⟩ := q (.inl i)
  obtain ⟨t, ht⟩ := q (.inr i)
  have := rq {Sum.inl i} (.inr i) (by simp) s
  rw [Set.image_singleton, Ideal.mem_span_singleton, Ideal.mem_span_singleton] at this
  obtain ⟨c, hc⟩ := this ⟨t, by rw [hs, ht]; ring⟩
  exact .of_mul_eq_one c (sub_eq_zero.1 (by simpa using rq ∅ (.inl i) (by simp) (f * c - 1) (by rw [show (f * c - 1) * _ = 0 by linear_combination -hs - f * hc]; exact zero_mem _)))
theorem g2_s {d} (pl : layerDualityProperties p U d) {M : Fa p U} (m : sat M = M) {S} (o : S ∈ ProjectorPolarDivisors M) {a : Br p U} (w : ∀ Ψ : ContinuousCharacterPoint p U, Ψ.1 ≠ 1 → vl Ψ a ≠ 0 → ContinuousTwistedCocycles Ψ.1 ≤ pp M Ψ.1 ⊔ M Ψ.1) : ∀ Ψ : ContinuousCharacterPoint p U, Ψ.1 ∈ S → vl Ψ a = 0 := by
  have ub := ub_of_uv (proP_surfaceGroup Y) u
  obtain ⟨-, ⟨_, -⟩, gp, -, pdq, -⟩ := boundedRingNoetherianFactorial_holds p U (fv_holds₂ ub)
  obtain ⟨-, p2, -, r, rd, -, p5, p6⟩ := pl.st _ m
  obtain ⟨-, -, -, r', -, q4, -, q6⟩ := pl.st _ p2
  obtain ⟨_, -, -, a1, a2⟩ := exists_point_of_holdsOffThinSubset (Th_and_of_isDomain q4 p5)
  obtain ⟨pd, ti⟩ := o
  obtain ⟨f, pf, rfl⟩ := (pdq S).1 pd
  obtain ⟨Ψ, kΨ⟩ := gp _ ((Ideal.span_singleton_prime pf.ne_zero).2 pf)
  have dv : ∀ b, vl Ψ b = 0 → ∀ Ψ' : ContinuousCharacterPoint p U, Ψ'.1 ∈ Subtype.val '' {Ψ | vl Ψ f = 0} → vl Ψ' b = 0 := fun b o Ψ' ⟨_, w, q⟩ => Ideal.mem_of_dvd (RingHom.ker _) (Ideal.mem_span_singleton.1 (kΨ.le o)) (Subtype.ext q ▸ w)
  obtain ⟨t, ⟨Ψ', t1, t2⟩, t3⟩ := Ti_iff_exists_nonvanishing_function.1 ti
  refine dv _ (by_contra fun a0 => t3 Ψ ⟨Ψ, kΨ.ge (Ideal.mem_span_singleton_self f), rfl⟩ (fun z => t2 (dv t z Ψ' t1)) ?_)
  have n1 : Ψ.1 ≠ 1 := fun z => pf.not_isUnit (g2_n1 u fun j => Ideal.mem_span_singleton.1 (kΨ.le (show Ψ.1 (x j) - 1 = 0 by simp [z])))
  exact (inf_comm _ _).trans ((le_sup_and_inf_eq_of_finrank_complementary (pl.dz _ Ψ.2 n1) (g2_b1 n1) (coboundaries_le_and_le_cocycles_of_sat_eq p2 Ψ.2) (coboundaries_le_and_le_cocycles_of_sat_eq m Ψ.2) rd).1 ((q6 _ Ψ.2 n1).1.trans_eq (a1.symm.trans a2)) (p6 _ Ψ.2 n1).1 (w Ψ n1 a0))
end ProPGrothendieck.SO.U
