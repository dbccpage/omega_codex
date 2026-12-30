import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.KummerCocycle.ConstantActionContinuity

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProPCurveIsomorphisms.PlaceStabilisers AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F E J : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  [Group E] [TopologicalSpace E] {C : Cv p F E J} {ε : ℕ → Qb p} {ι : F →* E} {pr : E →* padicAbsGaloisGroup p}
  {y : J → F} {h : ℤ_[p]ˣ} {g : ℕ}

theorem exists_fixed_twisted_sum_ne_zero [IsTopologicalGroup E] [CompactSpace E] (hc : Continuous pr) (U : Subgroup E)
    (hU : IsOpen (U : Set E)) (hk : pr.ker ≤ U) [Fintype (E ⧸ U)] (c : E ⧸ U → Qb p) (hc0 : ∀ q : E ⧸ U, c q ≠ 0) :
    ∃ l : Qb p, (∀ u ∈ U, pr u l = l) ∧ ∑ q : E ⧸ U, pr q.out l * c q ≠ 0 := by
  have hcl : IsClosed ((U.map pr : Subgroup (padicAbsGaloisGroup p)) : Set (padicAbsGaloisGroup p)) :=
    ((U.isClosed_of_isOpen hU).isCompact.image hc).isClosed
  let L := IntermediateField.fixedField (U.map pr)
  have hL : L.fixingSubgroup = U.map pr := InfiniteGalois.fixingSubgroup_fixedField ⟨U.map pr, hcl⟩
  let f : E ⧸ U → (L →* Qb p) := fun q => ((pr q.out : Qb p →ₐ[ℚ_[p]] Qb p).comp L.val : L →* Qb p)
  have hf : Function.Injective f := by
    intro q q' hq
    have h1 : pr (q.out⁻¹ * q'.out) ∈ L.fixingSubgroup := by
      refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
      have h2 : pr q.out x = pr q'.out x := DFunLike.congr_fun hq ⟨x, hx⟩
      rw [map_mul, map_inv, AlgEquiv.mul_apply, ← h2]
      exact (pr q.out).symm_apply_apply x
    rw [hL, ← Subgroup.mem_comap, Subgroup.comap_map_eq, sup_eq_left.2 hk] at h1
    rw [← q.out_eq, ← q'.out_eq]
    exact QuotientGroup.eq.2 h1
  by_contra hne
  have h3 := Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom L (Qb p)).comp f hf) c (by
    funext l
    rw [Finset.sum_apply]
    by_contra h4
    refine hne ⟨l, fun u hu => (IntermediateField.mem_fixedField_iff _ _).1 l.2 _ ⟨u, hu, rfl⟩, fun h5 => h4 ?_⟩
    exact (Finset.sum_congr rfl fun q _ => mul_comm _ _).trans h5)
  exact hc0 ((1 : E) : E ⧸ U) (h3 _)

theorem congruentToConstant_sum {K I : Type} [Field K] [Algebra (Qb p) K] {O : ValuationSubring K} (S : Finset I)
    (x : I → K) (c : I → Qb p) (hx : ∀ i : I, congruentToConstant O (x i) (c i)) : congruentToConstant O (∑ i ∈ S, x i) (∑ i ∈ S, c i) := by
  unfold congruentToConstant at *
  rw [map_sum, ← Finset.sum_sub_distrib]
  exact Valuation.map_sum_lt _ one_ne_zero fun i _ => hx i

theorem exists_invariant_parameter [IsTopologicalGroup E] [CompactSpace E] (hI : C.IsCurveGaloisGroup ε ι pr y h g) (hr : ι.range = pr.ker)
    (c : J) : ∃ s : C.M, C.Par c s := by
  classical
  obtain ⟨t, ht⟩ := exists_isUnif_thm (C.b c)
  have hR := constantsSurjectOnResidue_place (C.b c)
  have hm : ∀ (a b : E) (z : C.M), C.a (a * b) z = C.a a (C.a b z) := fun a b z => by rw [map_mul]; rfl
  let U : Subgroup E := (MulAction.stabilizer (RingAut C.M) t).comap C.a
  have hUm : ∀ e : E, e ∈ U ↔ C.a e t = t := fun e => Iff.rfl
  have hU : IsOpen (U : Set E) := by
    convert hI.2.2.2.2.2.2.1 (algebraMap C.M (Fx C.π) t) using 1
    ext e
    rw [SetLike.mem_coe, hUm, Set.mem_ofPred_eq, hI.2.2.2.2.2.2.2.2.1, (algebraMap C.M (Fx C.π)).injective.eq_iff]
  have hk : pr.ker ≤ U := by
    rw [← hr]
    rintro _ ⟨d, rfl⟩
    exact curve_action_inclusion_trivial hI d t
  have := U.quotient_finite_of_isOpen hU
  have := Fintype.ofFinite (E ⧸ U)
  choose d hd0 hd using fun q : E ⧸ U => hR.2 _ (valuation_action_div_uniformiser_eq_one hI c ht q.out)
  obtain ⟨l, hl, hs⟩ := exists_fixed_twisted_sum_ne_zero (continuous_constant_action hI) U hU hk d hd0
  set z := algebraMap (Qb p) C.M l * t with hz
  have hw : ∀ e : E, C.a (e : E ⧸ U).out z = C.a e z := fun e => by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U e
    rw [hu, hm, hz, map_mul (C.a u), (hUm u).1 u.2]
    exact congrArg (fun w => C.a e (w * t)) (((hI.2.2.2.2.1 u).1 l).trans (by rw [hl u u.2]))
  refine ⟨∑ q : E ⧸ U, C.a q.out z, isUnif_of_valuation_div_eq_one ht (congruentToConstant_valuation_eq_one hR.1 hs ?_), fun e => ?_⟩
  · rw [Finset.sum_div]
    refine congruentToConstant_sum _ _ _ fun q => ?_
    rw [hz, map_mul, mul_div_assoc, show C.a q.out (algebraMap (Qb p) C.M l) = _ from (hI.2.2.2.2.1 q.out).1 l]
    exact congruentToConstant_mul hR.1 (eq_cst _) (hd q)
  · rw [map_sum]
    refine Fintype.sum_equiv (MulAction.toPerm e) _ _ fun q => ?_
    rw [← hm, ← hw]
    congr 3
    rw [MulAction.toPerm_apply, ← smul_eq_mul, MulAction.Quotient.mk_smul_out]

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
