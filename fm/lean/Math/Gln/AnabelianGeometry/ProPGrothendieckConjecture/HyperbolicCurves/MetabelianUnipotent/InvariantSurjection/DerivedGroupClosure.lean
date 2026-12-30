import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.IsolatedRows
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Part04

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower
open scoped Matrix
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q]
theorem mem_closure_commutator_of_characters_eq_one [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] {y : Q} (h : ∀ ψ : CharacterSpace₂ p (⊤ : Subgroup Q), ψ.1 y = 1) : y ∈ (commutator Q).topologicalClosure := by
  by_contra n
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := {z | y * z⁻¹ ∈ (commutator Q).topologicalClosure}ᶜ)
    ((commutator Q).isClosed_topologicalClosure.preimage (continuous_const.mul continuous_inv)).isOpen_compl (by simpa using n)
  have : Finite (Q ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen'
  have : DiscreteTopology (Q ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen'
  have : NeZero ((Monoid.exponent (Abelianization (Q ⧸ N.toSubgroup)) : ℕ) : ℂ_[p]) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Abelianization (Q ⧸ N.toSubgroup)) ℂ_[p] (a := .of (QuotientGroup.mk' _ y)) fun e => by
    have m : QuotientGroup.mk' N.toSubgroup y ∈ (commutator Q).map (QuotientGroup.mk' _) := by
      rw [map_commutator_eq, MonoidHom.range_eq_top.2 (QuotientGroup.mk'_surjective _)]
      exact (QuotientGroup.eq_one_iff _).1 e
    obtain ⟨k, a, b⟩ := m
    exact hN (QuotientGroup.eq.1 b) (by simpa using Subgroup.le_topologicalClosure _ a)
  refine hφ (Units.ext (h ⟨fun u => (φ (.of (QuotientGroup.mk' _ u)) : ℂ_[p]), ⟨((continuous_of_discreteTopology (f := fun v : Q ⧸ N.toSubgroup => (φ (.of v) : ℂ_[p]))).comp QuotientGroup.continuous_mk).continuousOn,
    continuousOn_const, by simp, fun a _ b _ => ⟨by simp only [map_mul, Units.val_mul], by simp⟩⟩, fun u m => (m trivial).elim⟩))
theorem isLocallyConstant_of_torsion_character {ζ : CharacterSpace₂ p (⊤ : Subgroup Q)} (t : Tr ζ) : IsLocallyConstant ζ.1 := fun s => by
  classical
  obtain ⟨m, t⟩ := t
  convert ((((Polynomial.nthRoots (p ^ m) (1 : ℂ_[p])).toFinset.finite_toSet.diff (t := s)).isClosed).preimage (continuousOn_univ.1 ζ.2.1.1)).isOpen_compl using 1
  ext u
  simp [Polynomial.mem_nthRoots (pow_pos (Fact.out : p.Prime).pos m), t u trivial]
variable {I : Type} {r : ℕ} {x : I → Q} {ζ : CharacterSpace₂ p (⊤ : Subgroup Q)} {L : (I → ℂ_[p]) →ₗ[ℂ_[p]] Fin r → ℂ_[p]} {b : Fin r → Q → ℂ_[p]} {t : ℂ_[p]} (H : isCohomologyCoordinateSystem x ζ L b t)
include H
theorem cocycle_eq_sum_add_coboundary {d} (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ζ.1 d) : ∃ a, ∀ u, d u = ∑ j, t⁻¹ * cochainCoordinateMap x L d j * b j u + a * (ζ.1 u - 1) := by
  have z' : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ζ.1 (d - ∑ j, (t⁻¹ * cochainCoordinateMap x L d j) • b j) := (cocycleSubmodule ζ).sub_mem z (Submodule.sum_mem _ fun j _ => (cocycleSubmodule ζ).smul_mem _ (H.zb _))
  obtain ⟨a, ha⟩ := (H.bo z').1 (by
    funext j
    simp [H.pe, Finset.sum_apply, Pi.single_apply, mul_comm, H.ne])
  exact ⟨a, fun u => by rw [← ha u trivial]; simp⟩
theorem cocycle_iff_existsUnique_sum_add_coboundary {y} (n : ζ.1 y ≠ 1) (d : Q → ℂ_[p]) : (Continuous d ∧ ∀ u v, d (u * v) = d u + ζ.1 u * d v) ↔ ∃! a : (Fin r → ℂ_[p]) × ℂ_[p], ∀ u, d u = ∑ j, a.1 j * b j u + a.2 * (ζ.1 u - 1) := by
  have k : ∀ a : (Fin r → ℂ_[p]) × ℂ_[p], (∀ u, d u = ∑ j, a.1 j * b j u + a.2 * (ζ.1 u - 1)) → NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ζ.1 d ∧ cochainCoordinateMap x L d = t • a.1 := fun a e => by
    obtain rfl : d = ∑ j, a.1 j • b j + a.2 • (ζ.1 - 1) := funext fun u => by simp [e]
    refine ⟨(cocycleSubmodule ζ).add_mem (Submodule.sum_mem _ fun j _ => (cocycleSubmodule ζ).smul_mem _ (H.zb _)) ((cocycleSubmodule ζ).smul_mem _ (character_sub_one_isCocycle ζ)), funext fun j => ?_⟩
    rw [map_add, map_smul, (H.bo (character_sub_one_isCocycle ζ)).2 ⟨1, fun u _ => by simp⟩]
    simp [H.pe, Finset.sum_apply, Pi.single_apply, mul_comm]
  refine ⟨fun ⟨c, e⟩ => ?_, fun ⟨a, e, _⟩ => ⟨continuousOn_univ.1 (k a e).1.2.1, fun u v => ((k a e).1.2.2.2 u trivial v trivial).2⟩⟩
  obtain ⟨a, ha⟩ := cocycle_eq_sum_add_coboundary H ⟨ζ.2.1.1, c.continuousOn, ζ.2.1.2.2.1, fun u m v m' => ⟨(ζ.2.1.2.2.2 u m v m').1, e u v⟩⟩
  refine existsUnique_of_exists_of_unique ⟨⟨_, a⟩, ha⟩ fun a a' e e' => ?_
  have o := smul_right_injective _ H.ne ((k a e).2.symm.trans (k a' e').2)
  refine Prod.ext o (mul_right_cancel₀ (sub_ne_zero.2 n) ?_)
  have := (e y).symm.trans (e' y)
  rwa [o, add_right_inj] at this
end
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem nonhyperellipticGaloisAction_of_bigGroupZariskiDense (zd : BigGroupZariskiDense) : NonhyperellipticGaloisAction := by
  intro p _ Ω Q _ _ _ _ _ _ _ _ _ M h S hp G nh ⟨l, li, ad⟩
  have := G.1.2.2.2.1
  obtain ⟨ε, hε⟩ := exists_compatible_primitiveRoots_prime_pow p
  have hd : Algebra.trdeg (Qb p) Ω = 1 := by rw [← trdeg_add_eq (Qb p) M (A := Ω), G.1.2.1, trdeg_eq_zero (R := M), add_zero]
  let X : ClosedCurveField p := { Ω := Ω, dim := hd, ζ := ε, ep := hε }
  obtain ⟨_, _, g, a, b, p₁, s₁, ⟨S₀⟩, g6⟩ := exists_surface_group_six_le_genus hp (X := X) G (fun i => (l i).1) (li.map' (MetabelianPolynomialFunctions (Qb p) Q).val.toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective)) (fun i => Po_continuous _) ad
  let Y : ClosedProPSurfaceGroup p := { Q := Q, g := g, a := a, b := b, odd := hp, pro := p₁, sf := s₁ }
  obtain ⟨x, hs⟩ := exists_Sy_top Y
  obtain ⟨A, J, I⟩ := exists_Cu_of_Gh hp (X := X) G
  have ch : SubgroupLayerCondition (⊤ : Subgroup Y.Q) := fun _ _ _ => Iff.rfl
  have tg : Cu.IsProPGroupOfCurve₂ (Q := Y.Q) A := ⟨M, ∅, h, G, J, I⟩
  have nc := dualBasis_not_Cs (Y := Y) A G J I
  have uq : IsInjectiveLinearOnHoms (P := Y.Q) (Q := Y.Q) A A id := ⟨fun l z => ⟨z, id, fun _ _ _ => rfl⟩, ∅, Set.finite_empty, fun s _ μ κ c d l z => by
    obtain rfl := (galoisActionAndLayers_holds p X Y.odd _ A tg).2.1 s _ _ c d
    exact ⟨rfl, rfl⟩⟩
  have K : ∀ {T}, A2' T → T p X Y Y A A id _ x := fun H => H p Y S₀ ⊤ _ x hs ch X A tg nc rfl Y S₀ A _ tg nc (Nh_of_finrank_ne_two (Y := Y) A G J I nh) g6 uq
  have nb : ¬ ScalarActionNearOne (P := Y.Q) (Q := Y.Q) A A := fun bd => K (subdiscScalars_of_twistedCanonicalSystems subdiscAnalyticVanishing_holds (d4_of nonhyperellipticGenusSixCondition_holds d2p_holds) (f9_of subdiscAnalyticVanishing_holds b9_holds) twistedCanonical_holds)
    (K (scalarOnFormsGeneral_of_existsOtherParameter nonhyperellipticGenusSixCondition_holds d2p_holds g3_holds (g6_of rowDerivativeAnalytic_holds d2p_holds) parameter_independence_holds) bd) bd
  obtain ⟨i, hi⟩ : ∃ i ψ, Cu.KillsWeightOneKernel (Q := Y.Q) A ψ ∧ ψ.1 (x i) ≠ 1 := by
    by_contra! n
    refine nb ⟨∅, Set.finite_empty, fun s _ κ ⟨g, μ, g', t⟩ ψ d => ⟨1, fun c z => ⟨0, fun v m => ?_⟩⟩⟩
    obtain rfl := (galoisActionAndLayers_holds p X Y.odd _ A tg).2.1 s _ _ g g'
    rw [show ψ.1 = 1 from funext fun v => (((systemsCocyclesSecondHomology_holds p Y ⊤).2 _ x hs).2.2.1 _ _ _ _ z (d1_zero ⊤) (funext fun i => n i ψ d)).1 trivial] at z
    simp [t.2 c z v m]
  obtain ⟨r, e, en⟩ := exists_enumeratesComplementOfPair i
  have r3 : 10 ≤ r := by
    have := Fintype.card_le_of_surjective (Sum.elim e ![i, i.swap]) fun j => by
      by_cases a : j = i
      · exact ⟨.inr 0, a.symm⟩
      by_cases b : j = i.swap
      · exact ⟨.inr 1, b.symm⟩
      obtain ⟨k, hk⟩ := (en.2 j).2 ⟨a, b⟩
      exact ⟨.inl k, hk⟩
    simp at this
    have : Y.g = g := rfl
    omega
  obtain ⟨E, _, _, _, _, _, κ, cκ, tv, T, fT, hT⟩ := bd_grp (Y₀ := Y) (Y := Y) tg tg uq S.finite_toSet
  obtain ⟨δ, dL, ⟨ψ, d1, d2⟩, d3⟩ := K j_bd nb r i e T en fT hi
  obtain ⟨ζ, tr, dζ, z0⟩ : ∃ ζ, Tr ζ ∧ Cu.KillsWeightOneKernel (Q := Y.Q) A ζ ∧ δ ζ ≠ 0 := by
    by_contra! n
    exact d2 ((subdiscAnalyticVanishing_holds p Y S₀ _ _ x hs ch X A tg nc rfl δ dL).2.1 n ψ d1)
  obtain ⟨y, bg⟩ := d3 ζ dζ z0
  have H := analyticCocycleFamilyData_of_analytic_koszulCocycle S₀ characterDiscOfFreeGroup_holds properRingLawsAndGerms_holds properSmallGrowthVanishing_holds qc_holds hs ch (fun i j => (koszulCocycleRows_holds p Y S₀ _ _ x hs ch X A i j).1) i
  have B := bd_h H en (sub_ne_zero.2 y)
  have m : ∀ g, κ g ∈ characterStabilizer₇ ζ := fun g => ⟨(tv g).1.1, character_comp_eq_of_tv H (tv g).1 ζ⟩
  obtain ⟨ρ, b1, b2, b3, -⟩ := bd_rho H en cκ (fun g => ⟨(tv g).1, quotientsConvergeUniformly_of_trivialOnFrattini characterDiscOfFreeGroup_holds j_p1 S₀ hs ch ⟨(tv g).1.1, ch _ (tv g).1.1, fun u hu => ⟨1, trivial, fun l z => by
    rw [(tv g).1.2 l z u hu, dp_one z, mul_zero, add_zero]⟩⟩⟩) (sub_ne_zero.2 y)
  refine ⟨⟨⟨ζ.1, ζ.2.1.2.2.1⟩, fun u v => (ζ.2.1.2.2.2 u trivial v trivial).1⟩, r, fun k => kc ⊤ x i ζ.1 (e k), isLocallyConstant_of_torsion_character tr, r3, cocycle_iff_existsUnique_sum_add_coboundary B y, fun f n hf k =>
    zd p r E ρ (by omega) b2 b3 (hasMaximalConjugationSpan_of_smul ?_ bg) f n hf fun g => ?_⟩
  · rintro _ ⟨_, ⟨⟨s, c, d⟩, -⟩, rfl⟩
    obtain ⟨g, rfl⟩ := (hT s c _ d.1).1 d
    exact ⟨_, _, ⟨g, rfl⟩, b1 g⟩
  obtain ⟨t, s, c, d, -⟩ := tv g⁻¹
  refine k s (κ g⁻¹) _ (mem_Fx_iff_forall_apply_eq.1 c) (exists_conjugate_lift_of_Ga J I d) (fun u => mem_closure_commutator_of_characters_eq_one (p := p) fun ξ => ?_) fun j => ?_
  · rw [(ξ.2.1.2.2.2 _ trivial _ trivial).1, show ξ.1 (κ g⁻¹ u) = ξ.1 u from congrFun (character_comp_eq_of_tv H t ξ) u, ← (ξ.2.1.2.2.2 _ trivial _ trivial).1, mul_inv_cancel, ξ.2.1.2.2.1]
  obtain ⟨w, hw⟩ := cocycle_eq_sum_add_coboundary B (twisted_cocycle_comp_aut B (m g⁻¹) (B.zb j))
  refine ⟨w, fun u => (hw u).trans (congrArg (· + _) (Finset.sum_congr rfl fun n _ => congrArg (· * _) ?_))⟩
  have := congrFun (congrFun (b1 g) n) j
  rw [my, (m g).2, Matrix.smul_apply, smul_eq_mul] at this
  rw [inv_mul_eq_iff_eq_mul₀ B.ne, ← this, map_inv]
  rfl
end ProPGrothendieck.HyperbolicCurves
