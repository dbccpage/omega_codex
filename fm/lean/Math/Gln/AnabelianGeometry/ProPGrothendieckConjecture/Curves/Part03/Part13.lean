import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part03
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Part04

noncomputable section
namespace ProPGrothendieck.CurveTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.HyperbolicCurves
open scoped Matrix
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q]
theorem mem_Zc_top_iff {ζ : CharacterSpace₂ p (⊤ : Subgroup Q)} {ψ : (⊤ : Subgroup Q) →* ℂ_[p]} (e : ∀ y, ψ y = ζ.1 y) {c} : c ∈ IR.ContinuousTwistedCocycles ψ ↔ NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ζ.1 fun u => c ⟨u, trivial⟩ :=
  ⟨fun h => (Submodule.span_le (p := (cocycleSubmodule ζ).comap (LinearMap.funLeft ℂ_[p] ℂ_[p] fun u : Q => (⟨u, trivial⟩ : (⊤ : Subgroup Q))))).2
    (fun c o => have ⟨a, b⟩ : _ ∧ _ := o; show NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ζ.1 fun u => c ⟨u, trivial⟩ from ⟨ζ.2.1.1, (a.comp (continuous_id.subtype_mk _)).continuousOn, t8_o ζ, fun u m v m' => ⟨t8_m ζ u v, (b ⟨u, m⟩ ⟨v, m'⟩).trans (by rw [e])⟩⟩) h,
    fun h => Submodule.subset_span ⟨(continuousOn_univ.1 h.2.1).comp continuous_subtype_val, fun u v => (h.2.2.2 u trivial v trivial).2.trans (by rw [e])⟩⟩
variable [CompactSpace Q] [T2Space Q]
theorem exists_On_trace_eq_matrix_trace {I : Type} {r : ℕ} {x : I → Q} {ζ : CharacterSpace₂ p (⊤ : Subgroup Q)} {L : (I → ℂ_[p]) →ₗ[ℂ_[p]] Fin r → ℂ_[p]} {b : Fin r → Q → ℂ_[p]} {t : ℂ_[p]} (H : isCohomologyCoordinateSystem x ζ L b t)
    {ψ : (⊤ : Subgroup Q) →* ℂ_[p]} (e : ∀ y, ψ y = ζ.1 y) {κ : MulAut Q} (m : κ ∈ characterStabilizer₇ ζ) {k : (⊤ : Subgroup Q) → (⊤ : Subgroup Q)} (hk : ∀ y, (k y).1 = κ⁻¹ y) :
    ∃ A, IR.IsActionOnCohomology ψ k A ∧ LinearMap.trace _ _ A = (normalisedAutomorphismMatrix x L b t κ).trace := by
  let Φ : IR.ContinuousTwistedCocycles ψ →ₗ[ℂ_[p]] Fin r → ℂ_[p] := cochainCoordinateMap x L ∘ₗ (LinearMap.funLeft ℂ_[p] ℂ_[p] fun u : Q => (⟨u, trivial⟩ : (⊤ : Subgroup Q))) ∘ₗ Submodule.subtype _
  have s : Function.Surjective Φ := fun v => ⟨∑ j, (t⁻¹ * v j) • ⟨b j ∘ Subtype.val, (mem_Zc_top_iff e).2 (H.zb j)⟩, by
    rw [map_sum, Finset.sum_congr rfl fun j _ => (map_smul Φ _ _).trans (congrArg _ (H.pe j))]
    funext j
    simp [Finset.sum_apply, Pi.single_apply, mul_right_comm, H.ne]⟩
  have o : (IR.TwistedCoboundaries ψ).submoduleOf (IR.ContinuousTwistedCocycles ψ) = LinearMap.ker Φ := Submodule.ext fun c => Submodule.mem_span_singleton.trans (Iff.trans (exists_congr fun a =>
    ⟨fun h u i => (congrFun h ⟨u, i⟩).symm.trans (by simp [e]), fun h => funext fun u => Eq.trans (by simp [e]) (h u trivial).symm⟩) (H.bo ((mem_Zc_top_iff e).1 c.2)).symm)
  let E := (Submodule.quotEquivOfEq _ _ o).trans (Φ.quotKerEquivOfSurjective s)
  refine ⟨E.symm.conj (Matrix.toLin' (normalisedAutomorphismMatrix x L b t κ)), fun c => ?_, by rw [LinearMap.trace_conj', Matrix.trace_toLin'_eq]⟩
  have f : (fun u => (c.1 ∘ k) ⟨u, trivial⟩) = (fun u => c.1 ⟨u, trivial⟩) ∘ (κ⁻¹ : MulAut Q) := funext fun u => congrArg c.1 (Subtype.ext (hk _))
  refine ⟨⟨_, (mem_Zc_top_iff e).2 (f ▸ twisted_cocycle_comp_aut H (inv_mem m) ((mem_Zc_top_iff e).1 c.2))⟩, rfl, E.symm_apply_eq.2 ?_⟩
  exact (coords_comp_inv_eq_rep_mulVec H m ((mem_Zc_top_iff e).1 c.2)).symm.trans (congrArg (cochainCoordinateMap x L) f.symm)
theorem mem_Gl_and_Tv_of_mem_closure {X : ClosedCurveField p} {A : HyperbolicCurves.Cu X Q} {S} {κ} (m : κ ∈ Subgroup.closure {κ ∈ A.GaloisInducedAutomorphisms S | IsTrivialOnHoms p ⊤ κ}) : κ ∈ A.GaloisInducedAutomorphisms S ∧ IsTrivialOnHoms p ⊤ κ := by
  induction m using Subgroup.closure_induction with
  | mem _ a => exact a
  | one => exact ⟨⟨1, one_mem _, continuous_id, by simp⟩, continuous_id, fun _ _ _ _ => rfl⟩
  | mul a b _ _ c d =>
    obtain ⟨⟨s, s1, -, s2⟩, c⟩ := c
    obtain ⟨⟨t, t1, -, t2⟩, d⟩ := d
    refine ⟨⟨s * t, mul_mem s1 t1, c.1.comp d.1, fun g o => ?_⟩, c.1.comp d.1, fun l z s _ => (c.2 l z _ trivial).trans (d.2 l z s trivial)⟩
    rw [show s * t * g * (s * t)⁻¹ = s * (t * g * t⁻¹) * s⁻¹ by group, show (s * t)⁻¹ * g * (s * t) = t⁻¹ * (s⁻¹ * g * s) * t by group]
    exact ⟨(s2 _ (t2 g o).1).1, (t2 _ (s2 g o).2.1).2.1, (s2 _ (t2 g o).1).2.2.trans (congrArg a (t2 g o).2.2)⟩
  | inv a _ c =>
    obtain ⟨⟨s, s1, -, s2⟩, c⟩ := c
    have i := c.1.continuous_symm_of_equiv_compact_to_t2 (f := a.toEquiv)
    refine ⟨⟨s⁻¹, inv_mem s1, i, fun g o => ?_⟩, i, fun l z s _ => by simpa using (c.2 l z (a⁻¹ s) trivial).symm⟩
    rw [inv_inv]
    exact ⟨(s2 g o).2.1, (s2 g o).1, a.eq_symm_apply.2 ((s2 _ (s2 g o).2.1).2.2.symm.trans (congrArg _ (by group)))⟩
omit [CompactSpace Q] [T2Space Q] in
theorem character_apply_inv_mul_apply (ψ : CharacterSpace₂ p (⊤ : Subgroup Q)) (u) : ψ.1 u⁻¹ * ψ.1 u = 1 := by rw [← t8_m, inv_mul_cancel, t8_o]
def characterProduct (ζ ψ : CharacterSpace₂ p (⊤ : Subgroup Q)) : CharacterSpace₂ p (⊤ : Subgroup Q) := discCharacterOfContinuousMul (ζ.1 * ψ.1) ((t8_c ζ).mul (t8_c ψ)) (by simp [t8_o]) fun _ _ => by simp only [Pi.mul_apply, t8_m]; ring
def characterInverse (ψ : CharacterSpace₂ p (⊤ : Subgroup Q)) : CharacterSpace₂ p (⊤ : Subgroup Q) := discCharacterOfContinuousMul ψ.1⁻¹ ((t8_c ψ).inv₀ fun u => right_ne_zero_of_mul_eq_one (character_apply_inv_mul_apply ψ u)) (by simp [t8_o]) fun _ _ => by simp only [Pi.inv_apply, t8_m, mul_inv]
end
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem group_statement_of_layer_independence (kt : HyperbolicCurves.NonhyperellipticGenusSixCondition) (t9 : HyperbolicCurves.T9) (rz : HyperbolicCurves.TwistedCanonicalSystemsSameRatios) (_rl : IR.NormalSubgroupsSpanEqually) (_ui : LayerIndependenceLemma) : ActionAuxStatement := by
  intro p _ Ω _ _ _ Y M h G g6 nh S η cη n1 np
  by_contra no
  let _ : Algebra ℚ_[p] Ω := ((algebraMap (PadicAlgCl p) Ω).comp (algebraMap ℚ_[p] _)).toAlgebra
  have : IsScalarTower ℚ_[p] (PadicAlgCl p) Ω := .of_algebraMap_eq fun _ => rfl
  have := G.1.2.2.2.1
  obtain ⟨ε, hε⟩ := exists_compatible_primitiveRoots_prime_pow p
  have hd : Algebra.trdeg (Qb p) Ω = 1 := by rw [← trdeg_add_eq (Qb p) M (A := Ω), G.1.2.1, trdeg_eq_zero (R := M), add_zero]
  let X : ClosedCurveField p := { Ω := Ω, dim := hd, ζ := ε, ep := hε }
  obtain ⟨S₀, -⟩ := GeometricIsomorphismCriterion.curveRestriction_T0 p Y X M h G
  obtain ⟨x, hs⟩ := exists_Sy_top Y
  obtain ⟨A, J, I⟩ := exists_Cu_of_Gh Y.odd (X := X) G
  have ch : SubgroupLayerCondition (⊤ : Subgroup Y.Q) := fun _ _ _ => Iff.rfl
  have tg : A.IsProPGroupOfCurve₂ := ⟨M, ∅, h, G, J, I⟩
  have nc := dualBasis_not_Cs A G J I
  replace nh := Nh_of_finrank_ne_two A G J I nh
  have uq : IsInjectiveLinearOnHoms A A id := ⟨fun l z => ⟨z, id, fun _ _ _ => rfl⟩, ∅, Set.finite_empty, fun s _ μ κ c d l z => by
    obtain rfl := (galoisActionAndLayers_holds p X Y.odd _ A tg).2.1 s _ _ c d
    exact ⟨rfl, rfl⟩⟩
  have K : ∀ {T}, A2' T → T p X Y Y A A id _ x := fun H => H p Y S₀ ⊤ _ x hs ch X A tg nc rfl Y S₀ A _ tg nc nh g6 uq
  have nb : ¬ ScalarActionNearOne A A := fun bd => K (subdiscScalars_of_twistedCanonicalSystems subdiscAnalyticVanishing_holds (d4_of kt d2p_holds) (f9_of subdiscAnalyticVanishing_holds b9_holds) rz) (K (scalarOnFormsGeneral_of_existsOtherParameter kt d2p_holds g3_holds (g6_of rowDerivativeAnalytic_holds d2p_holds) parameter_independence_holds) bd) bd
  obtain ⟨i, hi⟩ : ∃ i ψ, A.KillsWeightOneKernel ψ ∧ ψ.1 (x i) ≠ 1 := by
    by_contra! n
    refine nb ⟨∅, Set.finite_empty, fun s _ κ ⟨g, μ, g', t⟩ ψ d => ⟨1, fun c z => ⟨0, fun v m => ?_⟩⟩⟩
    obtain rfl := (galoisActionAndLayers_holds p X Y.odd _ A tg).2.1 s _ _ g g'
    rw [show ψ.1 = 1 from funext fun v => (((systemsCocyclesSecondHomology_holds p Y ⊤).2 _ x hs).2.2.1 _ _ _ _ z (d1_zero ⊤) (funext fun i => n i ψ d)).1 trivial] at z
    simp [t.2 c z v m]
  obtain ⟨r, e, en⟩ := exists_enumeratesComplementOfPair i
  have r3 : 3 ≤ r := by
    have := Fintype.card_le_of_surjective (Sum.elim e ![i, i.swap]) fun j => by
      by_cases a : j = i
      · exact ⟨.inr 0, a.symm⟩
      by_cases b : j = i.swap
      · exact ⟨.inr 1, b.symm⟩
      obtain ⟨k, hk⟩ := (en.2 j).2 ⟨a, b⟩
      exact ⟨.inl k, hk⟩
    simp at this
    omega
  obtain ⟨δ, -, ⟨ψ, d1, d2⟩, d3⟩ := K j_bd nb r i e S en S.finite_toSet hi
  obtain ⟨δ, dm, d0, dR⟩ := bigImageGeneric_holds p Y S₀ _ _ x hs ch r i e (A.GaloisInducedAutomorphisms S) ψ ⟨(d3 ψ d1 d2).1, hasMaximalConjugationSpan_of_subset (Set.image_mono fun κ o => by exact ⟨o.1.imp fun s k => ⟨k.1, k.2.1⟩, o.2⟩) (d3 ψ d1 d2).2⟩
  have H := analyticCocycleFamilyData_of_analytic_koszulCocycle S₀ characterDiscOfFreeGroup_holds properRingLawsAndGerms_holds properSmallGrowthVanishing_holds qc_holds hs ch (fun i j => (koszulCocycleRows_holds p Y S₀ _ _ x hs ch X A i j).1) i
  let ζ := discCharacterOfContinuousMul (fun u : Y.Q => η ⟨u, trivial⟩) (cη.comp (continuous_id.subtype_mk _)) η.map_one fun a b => η.map_mul ⟨a, trivial⟩ ⟨b, trivial⟩
  have zp : ∀ u, ζ.1 u ^ p ^ 1 = 1 := fun u => by rw [pow_one]; exact DFunLike.congr_fun np ⟨u, trivial⟩
  have pM : ∀ {φ}, φ ∈ AnalyticFunctionAlgebra₂ p ⊤ → φ ∘ characterProduct ζ ∈ AnalyticFunctionAlgebra₂ p ⊤ := t8_pull _ id ζ.1 1 zp (fun _ _ => rfl) fun _ z => z
  have pI : ∀ {φ}, φ ∈ AnalyticFunctionAlgebra₂ p (⊤ : Subgroup Y.Q) → φ ∘ characterInverse ∈ AnalyticFunctionAlgebra₂ p ⊤ := t8_pull _ (·⁻¹) 1 0 (by simp) (fun ψ u => (eq_inv_of_mul_eq_one_left (character_apply_inv_mul_apply ψ u)).symm.trans (one_mul _).symm) fun l z =>
    t8_z ((continuousOn_univ.1 z.2.1).comp continuous_inv) fun a b => by simp only [Function.comp, mul_inv_rev, trivial_cocycle_map_mul z trivial trivial, add_comm]
  have z0 : ∀ u, ζ.1 u ≠ 0 := fun u => right_ne_zero_of_mul_eq_one (character_apply_inv_mul_apply ζ u)
  have sM : Function.Surjective (characterProduct ζ) := fun ψ => ⟨characterProduct (characterInverse ζ) ψ, Subtype.ext (funext fun u => mul_inv_cancel_left₀ (z0 u) _)⟩
  have sI : Function.Surjective (characterInverse (p := p) (Q := Y.Q)) := fun ψ => ⟨characterInverse ψ, Subtype.ext (inv_inv _)⟩
  have dom := H.dm
  have tq : ∀ ψ, A.Tq x i e S ψ.1 (characterProduct ζ ψ).1 := by
    rintro ψ _ rfl κ m
    have tv := (mem_Gl_and_Tv_of_mem_closure (Subgroup.commutator_le_self _ m)).2
    obtain ⟨a, ha⟩ := exists_analytic_matrix_eq_actionMatrix (e := e) H tv
    have tr : ∀ ψ, a.trace.1 ψ = (my ⊤ x i e κ ψ.1).trace := fun ψ => by rw [← ha]; simp [Matrix.trace]
    have w := sub_mem (H.W (x i)) (one_mem _)
    have F := sub_mem (mul_mem a.trace.2 (pow_mem (pM w) 2)) (mul_mem (pM a.trace.2) (pow_mem w 2))
    have := (mul_eq_zero (a := (⟨_, pM w⟩ : AnalyticFunctionAlgebra₂ p ⊤)) (b := ⟨_, F⟩)).1 (Subtype.ext (analytic_eq_zero_of_vanish_off_character_eq_one H (mul_mem (pM w) F) fun ξ y => mul_eq_zero.2 (or_iff_not_imp_left.2 fun y' => sub_eq_zero.2 ?_)))
    · rw [← tr, ← tr]
      refine sub_eq_zero.1 (congrFun (congrArg Subtype.val (this.resolve_left fun o => ?_)) ψ)
      obtain ⟨ξ, -, y⟩ := hi
      obtain ⟨ξ, rfl⟩ := sM ξ
      exact y (sub_eq_zero.1 (congrFun (congrArg Subtype.val o) ξ))
    let f : MulAut Y.Q →* Equiv.Perm (⊤ : Subgroup Y.Q) := (MulAut.toPerm _).comp (MulAut.congr Subgroup.topEquiv.symm).toMonoidHom
    let χ : (⊤ : Subgroup Y.Q) →* ℂ_[p] := ⟨⟨fun u => ξ.1 u, t8_o ξ⟩, fun u v => t8_m ξ u v⟩
    have on : ∀ (ξ : CharacterSpace₂ p (⊤ : Subgroup Y.Q)) (χ : (⊤ : Subgroup Y.Q) →* ℂ_[p]), (∀ y, χ y = ξ.1 y) → ξ.1 (x i) - 1 ≠ 0 → ∃ B, IR.IsActionOnCohomology χ (f κ⁻¹) B ∧ a.trace.1 ξ = (ξ.1 (x i) - 1) ^ 2 * LinearMap.trace _ _ B := fun ξ χ c y => by
      obtain ⟨B, b1, b2⟩ := exists_On_trace_eq_matrix_trace (bd_h H en y) c ⟨tv.1, character_comp_eq_of_tv H tv ξ⟩ (k := f κ⁻¹) fun _ => rfl
      refine ⟨B, b1, ?_⟩
      rw [b2, tr, ← smul_eq_mul, ← Matrix.trace_smul, normalisedAutomorphismMatrix, smul_inv_smul₀ (pow_ne_zero 2 y), my, character_comp_eq_of_tv H tv ξ]; rfl
    obtain ⟨B, b1, b2⟩ := on ξ χ (fun _ => rfl) (sub_ne_zero.2 y)
    obtain ⟨B', c1, c2⟩ := on (characterProduct ζ ξ) (χ * η) (fun _ => mul_comm _ _) y'
    have : LinearMap.trace _ _ B = LinearMap.trace _ _ B' := by_contra fun n => no ⟨χ, Subgroup.map f _, B, B', (t8_c ξ).comp continuous_subtype_val, fun o => y (DFunLike.congr_fun o ⟨x i, trivial⟩),
      fun o => y' (sub_eq_zero.2 ((mul_comm _ _).trans (DFunLike.congr_fun o ⟨x i, trivial⟩))), ?_, f κ⁻¹, (Subgroup.map_commutator _ _ f).le ⟨_, inv_mem m, rfl⟩, b1, c1, n⟩
    · change a.trace.1 ξ * ((characterProduct ζ ξ).1 (x i) - 1) ^ 2 = a.trace.1 (characterProduct ζ ξ) * (ξ.1 (x i) - 1) ^ 2
      rw [b2, c2, this]; ring
    rintro _ ⟨k, o, rfl⟩
    obtain ⟨⟨s, s1, s2⟩, t⟩ := mem_Gl_and_Tv_of_mem_closure o
    refine ⟨⟨k, ⟨s.toRingEquiv, 1, mem_Fx_iff_forall_apply_eq.1 s1, s.commutes, fun u => (exists_conjugate_lift_of_Ga J I s2 u).imp fun v j => ⟨j.1, by simpa using j.2.symm⟩⟩, fun _ => rfl⟩, fun l c y => ?_⟩
    exact isometry_padicInt_coe_padicComplex.injective (t.2 (fun u => zC p (l ⟨u, trivial⟩).toAdd) (t8_z (isometry_padicInt_coe_padicComplex.continuous.comp (continuous_toAdd.comp (c.comp (continuous_id.subtype_mk _))))
      fun a b => by rw [← map_add, ← toAdd_mul, ← map_mul]; rfl) y trivial)
  have tl : ∀ ψ, A.TracesAgreeAlongWeightOneLines x i e S ψ.1 (characterProduct ζ ψ).1 := fun ψ l z b _ hz => by
    obtain ⟨θ, k⟩ := exists_character_eq_exp_mul_boundedHom b hz
    rw [← show θ.1 = _ from funext fun u => k u trivial, show (characterProduct ζ ψ).1 * θ.1 = (characterProduct ζ (characterProduct ψ θ)).1 from mul_assoc _ _ _]
    exact tq (characterProduct ψ θ)
  have nz : ∀ {P : CharacterSpace₂ p (⊤ : Subgroup Y.Q) → CharacterSpace₂ p (⊤ : Subgroup Y.Q)} (m : δ ∘ P ∈ AnalyticFunctionAlgebra₂ p ⊤), P.Surjective → (⟨_, m⟩ : AnalyticFunctionAlgebra₂ p ⊤) ≠ 0 := fun m s o => d0 (funext (s.forall.2 (congrFun (congrArg Subtype.val o))))
  have f0 := mul_ne_zero (mul_ne_zero (nz (P := id) dm fun a => ⟨a, rfl⟩) (nz (pM dm) sM)) (mul_ne_zero (nz (pI dm) sI) (nz (P := characterInverse ∘ characterProduct ζ) (pM (pI dm)) (sI.comp sM)))
  refine (qc_holds p Y S₀ ⊤ _ x hs ch).2.1 ⟨_, Subtype.property _, fun o => f0 (Subtype.ext o), fun ψ t o => ?_⟩
  replace o : δ ψ * δ (characterProduct ζ ψ) * (δ (characterInverse ψ) * δ (characterInverse (characterProduct ζ ψ))) ≠ 0 := o
  simp only [mul_ne_zero_iff] at o
  have t' : HyperbolicCurves.Tr (characterProduct ζ ψ) := t.elim fun m t => ⟨1 + m, fun w _ => show (ζ.1 w * ψ.1 w) ^ _ = _ by rw [mul_pow, pow_add, pow_mul, zp, mul_comm (p ^ 1), pow_mul, t _ trivial]; simp⟩
  have tr : ∀ a : CharacterSpace₂ p (⊤ : Subgroup Y.Q), HyperbolicCurves.Tr a → HyperbolicCurves.Tr (characterInverse a) := fun a t => t.imp fun m o v k => show (a.1 v)⁻¹ ^ _ = _ by rw [inv_pow, o v k, inv_one]
  have T := t9 p Y S₀ _ _ x hs ch X A tg nc rfl (kt p Y S₀ _ _ x hs ch X A tg nc rfl nh g6) r i e S
  have q : characterProduct ζ (characterInverse (characterProduct ζ ψ)) = characterInverse ψ := Subtype.ext (funext fun u => show ζ.1 u * (ζ.1 u * ψ.1 u)⁻¹ = (ψ.1 u)⁻¹ by rw [mul_inv, mul_inv_cancel_left₀ (z0 u)])
  have := rz p Y S₀ _ _ x hs ch X A tg nc rfl nh g6 ψ (characterProduct ζ ψ) _ ⟨t, _, trivial, (dR _ t o.1.1).1⟩ ⟨t', _, trivial, (dR _ t' o.1.2).1⟩ (fun _ _ => .rfl)
    (T _ _ en r3 S.finite_toSet t t' (dR _ t o.1.1) (dR _ t' o.1.2) (tl ψ))
    (T (characterInverse _) (characterInverse _) en r3 S.finite_toSet (tr _ t) (tr _ t') (dR _ (tr _ t) o.2.1) (dR _ (tr _ t') o.2.2) fun l z a b c N d κ m => (q ▸ tl (characterInverse (characterProduct ζ ψ)) l z a b c N d κ m).symm)
  exact n1 (MonoidHom.ext fun u => (mul_eq_right₀ (right_ne_zero_of_mul_eq_one (character_apply_inv_mul_apply ψ u))).1 (congrFun (congrArg Subtype.val this) u).symm)
end ProPGrothendieck.CurveTowers
