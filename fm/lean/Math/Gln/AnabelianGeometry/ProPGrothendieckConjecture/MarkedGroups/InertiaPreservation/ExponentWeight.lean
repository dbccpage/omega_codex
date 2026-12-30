import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.MarkedProPGroupDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.LocalConverse
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.DoubleEquations.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AnalyticCharacters.Lemmas.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AnalyticCharacters.Lemmas.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AnalyticCharacters.Lemmas.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.CharacterLifting.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.KernelLemma.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.HyperplaneProjection.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.MaximalFamilyReduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ClassStabiliser

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Topology ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SenTheoryCharts
open ProPGrothendieck.SurfaceGroupOuterActions.K (HasWeightsZeroOneAlong)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [TotallyDisconnectedSpace E] {r : E →* padicAbsGaloisGroup p}
  (c : Continuous r) (o : IsOpen (r.range : Set (padicAbsGaloisGroup p)))
section
include c o
theorem exists_openSubgroup_lifts_of_eventually {R : E → Prop} (h : ∀ᶠ e in 𝓝 1, R e) : ∃ U : OpenSubgroup (padicAbsGaloisGroup p), ∀ σ ∈ U, ∃ e, R e ∧ r e = σ := by
  obtain ⟨O, a, b, d⟩ := mem_nhds_iff.1 h
  obtain ⟨N, n⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one b d
  exact ⟨⟨N.toSubgroup.map r, by have := (isOpen_image_inter_of_isOpen_map c (A := ⊤) isClosed_univ (r.range_eq_map ▸ o) N.isOpen'); rwa [Subgroup.coe_top, Set.univ_inter] at this⟩, fun _ ⟨e, m, q⟩ => ⟨e, a (n m), q⟩⟩
theorem relation_zero_of_other_weight (hp : p ≠ 2) {I : Type} [Fintype I] (w : I → ℕ) (R : (I → ℂ_[p]) → ℂ_[p] → Prop) (h0 : R 0 0) (hl : ∀ (s : ℂ_[p]) a t a' t', R a t → R a' t' → R (s • a + a') (s * t + t'))
    (hs : ∀ᶠ e in 𝓝 1, ∀ a t, R a t → R (fun i => (zC p (padicCyclotomicChar (r e) : ℤ_[p]ˣ) ^ w i)⁻¹ * r e • a i) (zC p (padicCyclotomicChar (r e) : ℤ_[p]ˣ) * r e • t)) {a t} (h : R a t) : R 0 t := by
  obtain ⟨U, hU⟩ := exists_openSubgroup_lifts_of_eventually c o hs
  let W : Submodule ℂ_[p] (Option I → ℂ_[p]) := ⟨⟨⟨{v | R (v ∘ some) (v none)}, fun a b => by have := hl 1 _ _ _ _ a b; rwa [one_smul, one_mul] at this⟩, h0⟩, fun s v a => by have := hl s _ _ _ _ a h0; rwa [add_zero, add_zero] at this⟩
  have := HyperbolicCurves.sl_of HyperbolicCurves.tt_holds HyperbolicCurves.kl_holds p _ U (fun i => i.elim 1 fun i => -w i) W hp (fun σ m v a => by
    obtain ⟨e, b, rfl⟩ := hU σ m
    simpa [W, Function.comp_def] using b _ _ a) 1 (fun i => i.elim t a) h
  have n : ∀ i, -(w i : ℤ) ≠ 1 := fun i => by omega
  simpa [W, Function.comp_def, n, Pi.zero_def] using this
theorem eventually_exponent_eq_cyclotomic_on_inertia (hp : p ≠ 2) {η : E → ℤ_[p]ˣ} {b : ℂ_[p]} (n : b ≠ 0) (h : ∀ᶠ e in 𝓝 1, zC p (η e) * b = zC p (padicCyclotomicChar (r e) : ℤ_[p]ˣ) * r e • b) :
    ∀ᶠ e in 𝓝 1, r e ∈ padicInertiaSubgroup p → η e = padicCyclotomicChar (r e) := by
  obtain ⟨U, hU⟩ := exists_openSubgroup_lifts_of_eventually c o h
  have : ∀ σ ∈ U, ∃ u : ℤ_[p], σ • b = zC p u * b := fun σ m => by
    obtain ⟨e, a, rfl⟩ := hU σ m
    exact ⟨(padicCyclotomicChar (r e))⁻¹.1 * η e, by rw [map_mul, mul_assoc, a, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]⟩
  choose! u hu using this
  obtain ⟨G, a, l, k⟩ := CharacterOnH2FromWeights.inertiaStableLineFixed_holds p hp (U.toSubgroup.comap (padicInertiaSubgroup p).subtype) (fun σ => u σ) b (U.isOpen.preimage continuous_subtype_val) n fun σ m => hu σ m
  obtain ⟨t, ot, e⟩ := isOpen_induced_iff.1 a
  filter_upwards [h, (ot.preimage c).mem_nhds (show r 1 ∈ t from map_one r ▸ e.ge G.one_mem)] with g q m z
  have y : (⟨r g, z⟩ : padicInertiaSubgroup p) ∈ G := e.le m
  rw [hu (r g) (l y), show u (r g) = 1 from k _ y, map_one, one_mul] at q
  exact Units.ext (((algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective : Function.Injective (zC p)) (mul_right_cancel₀ n q))
end
variable {M : MarkedGroupWithDouble p} {κ : E →* MulAut M.Q} {η : E → ℤ_[p]ˣ}
omit [IsTopologicalGroup E] [CompactSpace E] [TotallyDisconnectedSpace E] in
theorem exists_exponent_weight_le_one (ck : Continuous fun z : E × M.Q => κ z.1 z.2) (by' : ∀ e, ∃ τ, M.RaisesMarksToPower (κ e) (η e) τ) (wg : HasWeightsZeroOneAlong p (κ ·) r Set.univ) :
    ∃ m ≤ 1, ∃ b : ℂ_[p], b ≠ 0 ∧ ∀ᶠ e in 𝓝 1, zC p (η e) * b = zC p (padicCyclotomicChar (r e) : ℤ_[p]ˣ) ^ m * r e • b := by
  obtain ⟨h1, -, h3⟩ := CuspedSurfaceGroupWeights.cuspDifferenceLowersWeight_holds₂ p M.Y.odd M.Q _ _ M.a M.b M.x M.pro M.mk'
  obtain ⟨-, -, ci, -, -, ri, -⟩ := M.dbl
  obtain ⟨O', l, m, z, n⟩ := (HyperbolicCurves.gr_holds p M.Y (M.i (M.x 0)) 1).1 fun e => (h1 0).1 (by rw [← ri (M.x 0), e, map_one])
  let O := O'.comap M.i ci
  have le : Cyc (M.x 0) ≤ O.toSubgroup := cyc_le_of_isClosed_of_mem O.isClosed m
  have := wg O (.mk' (fun u => .ofAdd (l (M.i u))) fun a b => congrArg Multiplicative.ofAdd (by simpa using (z.2.2.2 _ a.2 _ b.2).2))
    (z.2.1.comp_continuous (ci.comp continuous_subtype_val) fun u => u.2)
  obtain ⟨ψ, ⟨c1, c2, k, k1, c3⟩, q⟩ := Set.not_subset.1 fun H => n ((Submodule.span_le (p := LinearMap.ker (LinearMap.proj (⟨_, m⟩ : O)))).2 H this)
  replace q : ψ ⟨_, m⟩ ≠ 0 := q
  have K : IsCompact ((fun w : M.Q × M.Q => w.1 * w.2 * w.1⁻¹) '' ((O : Set M.Q)ᶜ ×ˢ (Cyc (M.x 0) : Set M.Q))) := (O.isOpen.isClosed_compl.isCompact.prod (isClosed_cyc _).isCompact).image (by fun_prop)
  refine ⟨k, k1, _, q, ?_⟩
  filter_upwards [c3, (K.isClosed.isOpen_compl.preimage (ck.comp (Continuous.prodMk_left (M.x 0)))).mem_nhds (by
    rintro ⟨⟨t, y⟩, ⟨a, b⟩, d⟩
    replace d : t * y * t⁻¹ = M.x 0 := d.trans (by simp)
    exact a (inv_mem_iff.1 (le (h3 0 0 t⁻¹ _ (h1 0).1 (self_mem_cyc₇ _) (by nth_rw 2 [← d]; simpa [mul_assoc] using b)).2)))] with e a b
  obtain ⟨τ, -, d⟩ := by' e
  have t : τ 0 ∈ O := by_contra fun t => b ⟨(_, _), ⟨t, loop_power_mem_cyclic 0 _⟩, (d 0).symm⟩
  let f : O →* Multiplicative ℂ_[p] := .mk' (fun u => .ofAdd (ψ u)) c2
  let u := (M.u 0).codRestrict O.toSubgroup fun s => le (loop_power_mem_cyclic 0 s)
  rw [← a trivial ⟨_, m⟩ (⟨_, t⟩ * u (.ofAdd (η e)) * ⟨_, t⟩⁻¹) (d 0).symm]
  have : T2Space (Multiplicative ℂ_[p]) := inferInstanceAs (T2Space ℂ_[p])
  refine (CuspedSurfaceGroupWeights.ActionOnDouble.padicInt_continuous_hom_ext_one p (AddMonoidHom.toMultiplicative ((AddMonoidHom.mulRight (ψ ⟨_, m⟩)).comp (zC p).toAddMonoidHom)) (f.comp u) ((continuous_zC.comp continuous_id).mul continuous_const)
    (c1.comp ((M.lop 0).1.subtype_mk _)) ((show zC p 1 * ψ ⟨_, m⟩ = ψ ⟨_, m⟩ by simp).trans (congrArg ψ (Subtype.ext (M.lop 0).2.symm))) _).trans (show f _ = f _ by simp)
theorem cocycle_one_iff_continuous_additive {Q : Type} [Group Q] [TopologicalSpace Q] {G : Q → ℂ_[p]} : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 G ↔ Continuous G ∧ (∀ a b, G (a * b) = G a + G b) ∧ ∀ a, G a⁻¹ = -G a := by
  refine ⟨fun z => ?_, fun z => ⟨continuousOn_const, z.1.continuousOn, rfl, fun a _ b _ => by simp [z.2.1]⟩⟩
  have : ∀ a b, G (a * b) = G a + G b := fun a b => by simpa using (z.2.2.2 a trivial b trivial).2
  exact ⟨continuousOn_univ.1 z.2.1, this, map_inv (MonoidHom.mk' (M := Q) (fun a => Multiplicative.ofAdd (G a)) this)⟩
theorem exponentCyclotomicOnInertia_holds : ExponentCyclotomicOnInertia := by
  intro p _ M E _ _ _ _ _ _ κ r η ck c o by' wg ⟨ψ, ⟨cψ, _, aψ⟩, n, w1⟩
  obtain ⟨m, m1, b, b0, hb⟩ := exists_exponent_weight_le_one ck by' wg
  obtain rfl | rfl : m = 1 ∨ m = 0 := by omega
  · exact eventually_exponent_eq_cyclotomic_on_inertia c o M.Y.odd b0 (by simpa using hb)
  exfalso
  obtain ⟨S, cS, hS⟩ : ∃ S : padicAbsGaloisGroup p → ℂ_[p] →+* ℂ_[p], (∀ σ, Continuous (S σ)) ∧ ∀ σ y, σ • y = S σ y := ⟨MulSemiringAction.toRingHom _ _, galoisExtendCompletion_continuous, fun _ _ => rfl⟩
  obtain ⟨hP, -, ci, ci', -, -, -, ho, hr, up, -⟩ := M.dbl
  obtain ⟨h, ⟨h1, h2, h3, h4⟩, -⟩ := up M.Q M.pro (.id _) (.id _) 1 continuous_id continuous_id rfl (by simp)
  obtain ⟨d, x, hx⟩ := (weightCriterion_sy_holds p M.Y ⊤).1 isOpen_univ
  have zL : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (ψ ∘ h) := ⟨continuousOn_const, (cψ.comp h1).continuousOn, rfl, fun a _ b _ => by simp [aψ]⟩
  obtain ⟨v, hv⟩ := HyperbolicCurves.exists_nat_bilinearForm_ne_zero (y := ψ ∘ h ∘ x) fun e => n (funext fun z => (congrArg ψ (h2 z)).symm.trans
    ((((weightCriterion_sy_holds p M.Y ⊤).2 d x hx).2.2.1 _ _ _ _ zL SurfaceActionLimitTower.J.zc_one_zero rfl).2 e (x := M.i z) trivial))
  obtain ⟨z0, e0⟩ := SurfaceActionLimitTower.J.zc_hm_and_hm_comp weightCriterion_sy_holds hx (Nat.cast ∘ v)
  rw [← e0] at hv
  generalize NodalCurveWithGroup.hm (p := p) ⊤ x (Nat.cast ∘ v) = G at z0 hv
  let J : Bool → M.Q →* M.Y.Q := fun b => cond b M.i M.i'
  have tw : ∀ᶠ e in 𝓝 1, ∀ G, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 G → ∃ G', NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 G' ∧ (∀ b z, G' (J b (κ e z)) = r e • G (J b z)) ∧ ((∀ b z, G' (J b z) = 0) → ∀ c, G' (M.t c) = r e • G (M.t c)) ∧
      zC p (padicCyclotomicChar (r e) : ℤ_[p]ˣ) * r e • (sy (ψ ∘ h ∘ x) (G ∘ x) / b) = sy (ψ ∘ h ∘ x) (G' ∘ x) / b := by
    filter_upwards [hb, w1] with e a w G z
    obtain ⟨τ, t⟩ := by' e
    obtain ⟨φ, f⟩ := exists_double_automorphism t
    obtain ⟨cf, τ, t, f1, f2⟩ := canonical_iff_exists_doubleEquations.1 f
    obtain ⟨g1, g2, g3⟩ := cocycle_one_iff_continuous_additive.1 z
    obtain ⟨G', z', q⟩ : ∃ G', NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 G' ∧ ∀ y, G' (φ y) = r e • G y := ⟨fun y => S (r e) (G (φ.symm y)), cocycle_one_iff_continuous_additive.2 ⟨(cS _).comp (g1.comp (cf.continuous_symm_of_equiv_compact_to_t2 (f := φ.toEquiv))),
      fun a b => by simp [g2], fun a => by simp [g3]⟩, fun y => by simp [hS]⟩
    obtain ⟨-, g2, g3⟩ := cocycle_one_iff_continuous_additive.1 z'
    have hφ := (up M.Q M.pro (κ e).toMonoidHom (κ e).toMonoidHom 1 t.1 t.1 rfl (by simp)).unique (y₁ := h.comp φ.toMonoidHom) (y₂ := (κ e).toMonoidHom.comp h)
      ⟨h1.comp cf, fun z => by simp [f1, h2], fun z => by simp [f1, h2, h3], fun c => by simp [f2, h2, h3, h4]⟩ ⟨t.1.comp h1, fun z => by simp [h2], fun z => by simp [h3], fun c => by simp [h4]⟩
    have s := (weightCriterion_sh_holds p M.Y ⊤ d x hx).2 φ _ cf (by simp) (actsOnSecondHomologyBy_of_double_automorphism f) _ _ zL z'
    refine ⟨G', z', ?_, fun k c => ?_, ?_⟩
    · rintro (_ | _) z <;> simp [J, ← q, f1, g2, g3]
      ring
    · have k1 : ∀ z, G' (M.i z) = 0 := k true
      have k2 : ∀ z, G' (M.i' z) = 0 := k false
      simp [← q, f2, g2, g3, k1, k2]
    have u : ∀ y, ψ (h (φ y)) = zC p (padicCyclotomicChar (r e) : ℤ_[p]ˣ) * r e • ψ (h y) := fun y => (congrArg ψ (DFunLike.congr_fun hφ y)).trans (w trivial _)
    rw [pow_zero, one_mul, hS] at a
    rw [hS, map_div₀, ← a, ← mul_div_mul_left (sy _ (G' ∘ x)) b ((η e).isUnit.map (zC p)).ne_zero, ← mul_div_assoc]
    refine congrArg (· / _) (Eq.trans ?_ s)
    simp [sy, u, q, hS, Finset.mul_sum, mul_sub, mul_assoc]
  have ln : ∀ (s : ℂ_[p]) (G G' : M.Y.Q → ℂ_[p]), s * (sy (ψ ∘ h ∘ x) (G ∘ x) / b) + sy (ψ ∘ h ∘ x) (G' ∘ x) / b = sy (ψ ∘ h ∘ x) ((s • G + G') ∘ x) / b := fun s G G' => by
    rw [show (s • G + G') ∘ x = s • G ∘ x + G' ∘ x from rfl, (isLinearMap_sy _).map_add, (isLinearMap_sy _).map_smul, add_div, smul_eq_mul, mul_div_assoc]
  have l0 : 0 = sy (ψ ∘ h ∘ x) ((0 : M.Y.Q → ℂ_[p]) ∘ x) / b := by simp [sy]
  choose N a f hf using fun b => Submodule.mem_span_set'.1 (wg ⊤ (.mk' (fun u => .ofAdd (G (J b u))) fun u v => by simp [(cocycle_one_iff_continuous_additive.1 z0).2.1])
    ((cocycle_one_iff_continuous_additive.1 z0).1.comp ((by cases b <;> assumption : Continuous (J b)).comp continuous_subtype_val)))
  choose w _ hw using fun b j => (f b j).2.2.2
  obtain ⟨G₁, z1, k1, e1⟩ := relation_zero_of_other_weight c o M.Y.odd (fun i : Σ b, Fin (N b) => w i.1 i.2) (fun v t => ∃ G, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 G ∧ (∀ b z, G (J b z) = ∑ j, v ⟨b, j⟩ * (f b j).1 ⟨z, trivial⟩) ∧ t = sy (ψ ∘ h ∘ x) (G ∘ x) / b)
    ⟨0, SurfaceActionLimitTower.J.zc_one_zero, by simp, l0⟩ (by
      rintro s v _ v' _ ⟨G, z, k, rfl⟩ ⟨G', z', k', rfl⟩
      exact ⟨_, HyperbolicCurves.d1_lin s z z', fun b y => by simp [k, k', Finset.mul_sum, add_mul, Finset.sum_add_distrib, mul_assoc], ln _ _ _⟩) (by
      filter_upwards [tw, eventually_all.2 fun b => eventually_all.2 (hw b)]
      rintro e t u v _ ⟨G, z, k, rfl⟩
      obtain ⟨G', z', q, -, s⟩ := t G z
      refine ⟨G', z', fun b => (κ e).surjective.forall.2 fun y => ?_, s⟩
      rw [q, k, hS, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [u b j trivial ⟨y, trivial⟩ ⟨_, trivial⟩ rfl, map_mul, hS, hS, mul_mul_mul_comm, inv_mul_cancel₀ (pow_ne_zero _ ((padicCyclotomicChar (r e)).isUnit.map (zC p)).ne_zero), one_mul])
    (a := fun i => a i.1 i.2) ⟨G, z0, fun b z => by simpa using (congrFun (hf b) ⟨z, trivial⟩).symm, rfl⟩
  obtain ⟨G₂, z2, k2, k3, e2⟩ := relation_zero_of_other_weight c o M.Y.odd (fun _ => 0) (fun v t => ∃ G, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 G ∧ (∀ b z, G (J b z) = 0) ∧ v = G ∘ M.t ∧ t = sy (ψ ∘ h ∘ x) (G ∘ x) / b)
    ⟨0, SurfaceActionLimitTower.J.zc_one_zero, by simp, rfl, l0⟩ (by
      rintro s _ _ _ _ ⟨G, z, k, rfl, rfl⟩ ⟨G', z', k', rfl, rfl⟩
      exact ⟨_, HyperbolicCurves.d1_lin s z z', fun b y => by simp [k, k'], rfl, ln _ _ _⟩) (by
      filter_upwards [tw]
      rintro e t _ _ ⟨G, z, k, rfl, rfl⟩
      obtain ⟨G', z', q, q', s⟩ := t G z
      have : ∀ b y, G' (J b y) = 0 := fun b => (κ e).surjective.forall.2 fun y => by rw [q, k, hS, map_zero]
      exact ⟨G', z', this, funext fun c => by simp [q' this], s⟩) ⟨G₁, z1, by simpa using k1, rfl, e1⟩
  let g : M.Y.Q →* Multiplicative ℂ_[p] := .mk' (fun a => .ofAdd (G₂ a)) (cocycle_one_iff_continuous_additive.1 z2).2.1
  have cg : Continuous g := (cocycle_one_iff_continuous_additive.1 z2).1
  have : CompactSpace g.range := isCompact_iff_compactSpace.1 (isCompact_range cg)
  have : TotallyDisconnectedSpace (Multiplicative ℂ_[p]) := inferInstanceAs (TotallyDisconnectedSpace ℂ_[p])
  have : T2Space (Multiplicative ℂ_[p]) := inferInstanceAs (T2Space ℂ_[p])
  have := (up g.range (fun U u _ => U.index_comap_of_surjective g.rangeRestrict_surjective ▸ hP _ (u.preimage (cg.subtype_mk _)) inferInstance) 1 1 1 continuous_const continuous_const rfl (by simp)).unique
    (y₁ := g.rangeRestrict) (y₂ := 1) ⟨cg.subtype_mk _, fun z => Subtype.ext (k2 true z), fun z => Subtype.ext (k2 false z), fun c => Subtype.ext (congrFun k3 c).symm⟩ ⟨continuous_const, by simp⟩
  obtain rfl : G₂ = 0 := funext fun y => congrArg Subtype.val (DFunLike.congr_fun this y)
  exact div_ne_zero hv b0 (e2.trans l0.symm)
end ProPGrothendieck.MarkedSurfaceGroups
