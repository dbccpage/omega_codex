import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.LocalExtension
import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.LocalModel
import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.GraphsOfGroups
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.FundamentalGroupComparison
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.NodalGraph.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.ArithmeticGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.CharacteristicLevelsCofinal

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts
open Filter Topology Weights NumberField AbsoluteGrothendieck ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal (padicAbsGaloisGroup)

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {X : Extension K}
  {ι : AlgebraicClosure K →+* PadicAlgCl p} {g n : ℕ} {a b : Fin g → X.Δ} {c : Fin n → X.Δ}

namespace LocalExtension
variable (P : LocalExtension X ι)

theorem of_periodic (hc : HasLoops X c) {y : X.Δ} (hy : y ∈ X.periodic p) :
    P.ker y ≠ 1 ∧ P.ker y ∉ CuspedSurfaceGroupWeights.Cusp (P.ker ∘ c) ∧ IsProP p (P.ker y) ∧
      HasFiniteOrbitUnder (MulAut.conjNormal (H := P.π.ker)) Set.univ (P.ker y) := by
  obtain ⟨h1, h2, U, hU⟩ := isPeriodic_iff.1 hy.2
  refine ⟨by simpa using h1, fun ⟨i, d, h⟩ => h2 (hc.mem_cuspidal.2 ⟨i, P.ker.symm d, ?_⟩),
    hy.1.map (P.ker : X.Δ →* P.π.ker) P.ker.continuous, U.comap P.map P.continuous_map, fun e he _ => ?_⟩
  · rw [← P.ker_mem_procyclicClosure, map_mul, map_mul, map_inv, P.ker.apply_symm_apply]
    exact h
  obtain ⟨d, hd⟩ := hU _ he
  rw [← P.ker_mem_procyclicClosure, map_mul, map_mul, map_inv, ← conjNormal_ker] at hd
  exact ⟨_, hd⟩

variable (hp : p ≠ 2) (hg : 2 < 2 * g + n) (h : IsSurfacePresentation a b c) (hc : HasLoops X c)
  (marked : ProfiniteSurfaceGroupLocal.MkAll p P.π (P.ker ∘ c))
include hp hg h hc marked

theorem periodic_eq_empty (curve : ActsAsOnCurve p (MulAut.conjNormal (H := P.π.ker)) (fun e => (P.π e).1)
    Set.univ Set.univ (MarkInertiaGroups (P.ker ∘ c))) : X.periodic p = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun y hy => ?_
  obtain ⟨h1, h2, h3, h4⟩ := P.of_periodic hc hy
  have range : (P.Γ.subtype.comp P.π).range = P.Γ := by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 P.surjective, ← MonoidHom.range_eq_map,
      Subgroup.range_subtype]
  have := auxiliary_proposition_of groupOfLevel_holds characteristicLevels_cofinal_holds auxiliary_statement_holds₅ arithmeticGroup_holds p P.π.ker P.E P.π.ker.subtype MulAut.conjNormal
    (P.Γ.subtype.comp P.π) hp continuous_subtype_val Subtype.val_injective P.continuous.subtype_val
    (by rw [range]; exact P.isOpen)
    (MonoidHom.ext fun x => congrArg Subtype.val (MonoidHom.mem_ker.1 x.2)) (fun _ _ => rfl)
    (fun e he => ⟨⟨e, Subtype.ext he⟩, MulEquiv.ext fun _ => rfl⟩) g n _ _ _
    ⟨hg, preAll_of_isSurfacePresentation P.ker h⟩
    (fun e i => (marked e i).imp fun d hd => ⟨_, rfl, fun N => hd N.toSubgroup inferInstance N.isOpen⟩)
    curve
  exact (forall_openSubgroup_conj_notMem_iff_not_finiteOrbit (j := P.π.ker.subtype) Subtype.val_injective (fun _ _ => rfl) _).1
    (this.2.2 _ h1 h2 h3) h4

theorem exists_graph (weights : CrossedProductExtension.KernelHomologyHodgeTateZeroOne p P.π) (one : n = 0 → CharacterOnH2FromWeights.W1E p P.π)
    (hne : (X.periodic p).Nonempty) : ∃ (k : ℕ) (G : MarkedGraphOfGroups.CuspidalGraphOfGroups P.π.ker k n),
      ProfiniteNodalTheorem.Nod p P.π (P.ker ∘ c) g G ∧
      ∀ y ∈ X.periodic p, ∃ i d, y ∈ procyclicClosure (d * P.ker.symm (G.y (.inl (i, true))) * d⁻¹) := by
  have type : IsHyperbolicProfinitePresentation (P.ker ∘ a) (P.ker ∘ b) (P.ker ∘ c) := ⟨hg, preAll_of_isSurfacePresentation P.ker h⟩
  obtain smooth | ⟨k, G, hG, levels⟩ :=
    exists_level_graph_cusps_edges_cyclicTraceOnLevel hp P.isOpen P.continuous P.surjective type marked weights one
  · obtain ⟨k, hk, -, Ω, _, _, _, M, C, θ, t, ht, H⟩ := exists_full_curve_group_with_inertia hp P.isOpen P.continuous
      continuous_subtype_val Subtype.val_injective P.surjective P.π.ker.range_subtype.symm type smooth
    exact absurd (P.periodic_eq_empty hp hg h hc marked ⟨k, hk, Ω, _, _, ‹_›, M, C, θ, t, ht,
      fun s σ φ hs ⟨e, _, he, hφ⟩ => H s σ φ hs ⟨e, he, fun _ => hφ ▸ rfl⟩⟩) hne.ne_empty
  have edges (N C) (hN : IsOpenCharacteristicSubgroup N) : (Mx p N C ∧ (¬ ∃ i f, C = CyclicTraceOnLevel p N f (P.ker (c i))) ∧
      ClassFixedByOpenPart (MulAut.conjNormal (H := P.π.ker)) Set.univ N C) ↔ ∃ i f, C = CyclicTraceOnLevel p N f (G.c i) := by
    have joint := continuous_action_uncurry₂ (j := P.π.ker.subtype) (κ := MulAut.conjNormal) continuous_subtype_val
      Subtype.val_injective fun _ _ => rfl
    have right (e) := joint.comp (Continuous.prodMk_right e)
    have normal : ProfiniteSurfaceGroupLocal.IsOpenNormalInExtension p P.π N := ⟨hN.1, fun e => hN.2 _ (right e)⟩
    obtain ⟨L, hq, hL, finite, cusps, edges⟩ := levels N normal
    refine .trans (and_congr_right' (and_congr_left' (cusps C).symm.not)) ((level_edge_iff _ right
      (fun x => joint.comp (Continuous.prodMk_left x)) hN hq hL.1 (fun z h1 h2 => ?_) C).trans (edges C))
    exact .trans (exists_congr fun _ => forall_congr' fun e =>
      (imp_iff_right (NodalCurveGraphOfGroups.mem_normalizer_of_normal normal e)).symm) (finite z h1 h2)
  refine ⟨_, G, hG, fun y hy => ?_⟩
  obtain ⟨-, h2, h3, h4⟩ := P.of_periodic hc hy
  have limit := auxiliary_statement_holds₅ p _ _ g n _ _ _ (Sum.elim G.c (P.ker ∘ c)) (P.ker y) hp type
  obtain ⟨i | i, f, hf⟩ := (limit.2 (fun N i f hN => i.rec (fun i => ((edges N _ hN).2 ⟨i, f, rfl⟩).1)
      fun i => limit.1 N i f hN) h3).2 fun N hN => by
    by_cases trivial : ProcyclicUniformWeights.Cyc (P.ker y) ⊓ N ≤ LevelTreeComparison.Op p N
    · exact ⟨.inl 0, 1, trivial.trans le_sup_right⟩
    obtain ⟨C, maximal, finite, le⟩ := exists_maxCyclic_classFixed_of_finiteOrbit (j := P.π.ker.subtype) continuous_subtype_val
      Subtype.val_injective (fun _ _ => rfl) type hN h4 trivial
    by_cases cusp : ∃ i f, C = CyclicTraceOnLevel p N f (P.ker (c i))
    · obtain ⟨i, f, rfl⟩ := cusp
      exact ⟨.inr i, f, le⟩
    obtain ⟨i, f, rfl⟩ := (edges N C hN).1 ⟨maximal, cusp, finite⟩
    exact ⟨.inl i, f, le⟩
  · refine ⟨i, P.ker.symm f, P.ker_mem_procyclicClosure.1 ?_⟩
    simp only [map_mul, map_inv, P.ker.apply_symm_apply]
    exact mem_procyclic_conj_iff₄.2 (mem_conjSubgroup_iff₁₂.1 hf)
  · exact (h2 ⟨i, f, mem_procyclic_conj_iff₄.2 (mem_conjSubgroup_iff₁₂.1 hf)⟩).elim

omit hc in
theorem isCyclotomicClass {k : ℕ} (hk : 0 < k) {G : MarkedGraphOfGroups.CuspidalGraphOfGroups P.π.ker k n}
    (hG : ProfiniteNodalTheorem.Nod p P.π (P.ker ∘ c) g G) (f) : IsCyclotomicClass X ι (P.ker.symm (G.y f)) := by
  have type := preAll_of_isSurfacePresentation P.ker h
  obtain ⟨-, -, image, -, -, power, -⟩ := (n.eq_zero_or_pos.elim
    (fun hn => (ClosedProfiniteNodalTheorem.nodal_stabiliser_properties_holds p hp _ _ P.π g n _ _ _ k G
      ⟨P.isOpen, P.continuous, P.surjective, hn, hg, type⟩
      ⟨hG.1, hG.2.1, ⟨hG.2.2.1, hk⟩, hG.2.2.2⟩).2.2.2.2.2.2.2.1 f)
    fun hn => (NodalCurveGraphOfGroups.stabilizers_holds p hp _ _ P.π g n _ _ _ k G
      ⟨P.isOpen, P.continuous, P.surjective, hn, hg, type, marked⟩ hG).2.2.2.2.2.2.2.1 f)
  refine (P.eventually_exists hG.2.2.2.2.2.2.1).mono fun z ⟨e, he, hσ, d, hd⟩ => ?_
  obtain ⟨γ, hγ, same⟩ := image.ge ⟨e, he, rfl⟩
  obtain ⟨δ, hδ⟩ := P.ker.surjective ⟨γ * e⁻¹, by simp [same]⟩
  refine ⟨δ * d, ?_⟩
  have : ((δ * d : X.Δ) : X.E) * z.1.1 = P.map γ := by
    rw [Subgroup.coe_mul, mul_assoc, ← hd, ← P.map_ker, hδ]
    simp
  rw [this, ← hσ, ← same, ← P.ker.symm_apply_apply (MulAut.conjNormal _ _), ← conjNormal_ker,
    P.ker.apply_symm_apply]
  exact (IsCyclotomicPower.of_library (power γ hγ)).map (P.ker.symm : P.π.ker →* X.Δ)
    P.ker.symm.continuous

end LocalExtension

theorem HasLoops.inertiaSets (hc : HasLoops X c) : X.inertiaSets = MarkInertiaGroups c := by
  refine congrArg (insert _) (Set.ext fun S => ⟨?_, ?_⟩)
  · rintro ⟨I, hI, rfl⟩
    obtain ⟨i, d, rfl⟩ := hc.le hI
    exact ⟨i, d, Set.ext fun _ => coe_mem_procyclicClosure⟩
  · rintro ⟨i, d, rfl⟩
    exact ⟨_, hc.ge ⟨i, d, rfl⟩, Set.ext fun _ => coe_mem_procyclicClosure.symm⟩

variable [NumberField K]

theorem exists_induces {v : Place K} (hv : (p : 𝓞 K) ∈ v.asIdeal) :
    ∃ ι : AlgebraicClosure K →+* PadicAlgCl p, Induces ι v := by
  obtain ⟨ℓ, hℓ, ι, mem, hι⟩ := localBasics.embedding K v
  obtain rfl : ℓ = p := by
    by_contra ne
    obtain ⟨x, y, e⟩ := ((Nat.coprime_primes hℓ.out Fact.out).2 ne).cast (R := 𝓞 K)
    exact v.isPrime.one_notMem (e ▸ add_mem (Ideal.mul_mem_left _ _ mem) (Ideal.mul_mem_left _ _ hv))
  exact ⟨ι, hι⟩

theorem noPeriodicOdd : NoPeriodicOdd := by
  intro K _ _ X p _ v hX hp hv model
  obtain ⟨g, n, hg, a, b, c, h, hc⟩ := hX.type
  obtain ⟨ι, hι⟩ := exists_induces hv
  obtain ⟨N⟩ := nonempty_localModel hX hι model
  obtain ⟨P, marked⟩ := LocalExtension.exists_marked N.hasCyclotomicCusps hc
  let j := IsScalarTower.toAlgHom ℚ_[p] N.k (PadicAlgCl p)
  let e : N.k ≃ₐ[ℚ_[p]] j.fieldRange := AlgEquiv.ofInjectiveField j
  refine P.periodic_eq_empty hp hg h hc marked ⟨j.fieldRange, e.toLinearEquiv.finiteDimensional, ?_⟩
  obtain ⟨t, ht, curve⟩ := N.M.exists_geometric hX
  rw [← show _ = MarkInertiaGroups (P.ker ∘ c) from image_markInertiaGroups P.ker.toMulEquiv P.ker.continuous P.ker.symm.continuous c,
    ← HasLoops.inertiaSets hc]
  refine ProPGrothendieck.SurfaceGroupOuterActions.K.puncturedFundamentalGroup_TC_holds p _ X.Δ _ N.k (PadicAlgCl p) _ _ P.ker.toMulEquiv e.toRingEquiv (.refl _) _
    (fun σ φ => ∃ x : X.E, (∀ y, ι (X.proj x y) = σ (ι y)) ∧ φ = MulAut.conjNormal x) _
    P.ker.continuous (fun _ => rfl) ?_ ⟨N.M.C.Ω, _, _, inferInstance, _, _, N.θ, t, curve p Fact.out, ?_⟩
  · rintro σ σ' _ same ⟨x, -, hx, rfl⟩
    exact ⟨P.map x, fun y => (P.proj_apply x y).trans ((same _).trans (congrFun hx _)).symm,
      funext fun y => P.ker.symm_apply_eq.2 (P.conjNormal_ker x y)⟩
  · rintro s σ _ hs ⟨x, hx, rfl⟩
    obtain ⟨d, hd⟩ := LocalModel.Extends.exists_eq (σ := σ.restrictScalars ℚ_[p]) hs hx
    exact ⟨d, fun u w huw => Subtype.ext (by simp [ht, huw, hd, mul_assoc])⟩

section weights
variable {v : Place K} (hX : X.IsHyperbolic) (hp : p ≠ 2) (hv : Induces ι v) (hT : X.HodgeTateAt p)
  (hW : X.WeightsAt v) (cusps : HasCyclotomicCusps X ι)
include hX hp hv hT hW cusps

theorem exists_cut_of_periodic (hne : (X.periodic p).Nonempty) :
    ∃ Γ, X.IsCut Γ ∧ X.periodic p ⊆ Γ.edgeElements := by
  obtain ⟨g, n, hg, a, b, c, h, hc⟩ := hX.type
  obtain ⟨P, marked, weights, one⟩ := LocalExtension.exists_weights hv hT hW cusps hg h hc
  obtain ⟨k, G, hG, edges⟩ := P.exists_graph hp hg h hc marked weights one hne
  obtain ⟨hS, hP⟩ := strA_and_presAll_map_graph P.ker.symm.toMulEquiv P.ker.symm.continuous P.ker.continuous hG.1 hG.2.2.2.1
  let Γ := Cut.ofGraph _ hS hP
  refine ⟨Γ, hc.trans (Set.ext fun I => exists_congr fun i => ?_), fun y hy => ?_⟩
  · obtain ⟨t, ht⟩ : ∃ t, t * Γ.loop (.inr i) * t⁻¹ = P.ker.symm (P.ker (c i)) :=
      isConj_iff.1 (hS.2.2 i)
    rw [P.ker.symm_apply_apply] at ht
    refine (Equiv.mulRight t).exists_congr fun d =>
      Eq.congr_right (congrArg (fun x : X.Δ => procyclicClosure (x : X.E)) ?_)
    rw [← ht, Equiv.coe_mulRight]
    group
  · obtain ⟨i, d, hd⟩ := edges y hy
    have glue : P.ker.symm (G.y (.inl (i, true))) = _ := eq_inv_of_mul_eq_one_right (Γ.glue i)
    refine ⟨i, d * Γ.path i, ?_⟩
    rw [glue, ← procyclicClosure_inv] at hd
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using hd

theorem isCyclotomicClass_of_periodic {y : X.Δ} (hy : y ∈ X.periodic p) : IsCyclotomicClass X ι y := by
  obtain ⟨g, n, hg, a, b, c, h, hc⟩ := hX.type
  obtain ⟨P, marked, weights, one⟩ := LocalExtension.exists_weights hv hT hW cusps hg h hc
  obtain ⟨k, G, hG, edges⟩ := P.exists_graph hp hg h hc marked weights one ⟨y, hy⟩
  obtain ⟨i, d, hd⟩ := edges y hy
  exact (P.isCyclotomicClass hp hg h marked i.pos hG _).of_mem hd

end weights
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts
