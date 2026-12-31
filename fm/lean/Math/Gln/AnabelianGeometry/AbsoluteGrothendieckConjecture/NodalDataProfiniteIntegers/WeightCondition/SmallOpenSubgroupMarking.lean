import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.WeightCondition.SubgroupLevel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.NormalisersFlags

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ St inc prj HasFiniteConjClassOrbit)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll MkAll cu IsOpenNormalInExtension Quo QuotientIsMarkedExtension IsQuotE ListsCuspDoubleCosets Img Up)
open AbsoluteGrothendieck.LevelTreeComparison (cj Op HasFiniteNormaliserOrbit)
open AbsoluteGrothendieck.LevelTreeComparison.Ba AbsoluteGrothendieck.LevelTreeComparison.MaximalProPQuotient AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.SufficientConditions
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ Γ1 : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
  [TotallyDisconnectedSpace E]
  {E2 : Type} [Group E2] [TopologicalSpace E2] [IsTopologicalGroup E2] [CompactSpace E2] [T2Space E2]
  [TotallyDisconnectedSpace E2] {π : E →* Γ}

theorem exists_open_subgroup_subset_mul (hπ : Continuous π) {N : Subgroup π.ker} (hN : IsOpenNormalInExtension p π N) {A T : Subgroup E} (hA : IsOpen (A : Set E))
    (hT : IsClosed (T : Set E)) (h : ∀ a ∈ A, ∃ s ∈ T, π s = π a) :
    ∃ O : Subgroup E, IsOpen (O : Set E) ∧ ∀ e ∈ O, ∃ u ∈ N, ∃ γ ∈ T, e = (u : E) * γ := by
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p hπ
  have : (N.map π.ker.subtype).Normal := ⟨by
    rintro _ ⟨u, hu, rfl⟩ g
    exact ⟨_, hN.2 g u hu, rfl⟩⟩
  let O := N.map π.ker.subtype ⊔ T
  have h1 : ∀ e ∈ O, ∃ u ∈ N, ∃ γ ∈ T, e = (u : E) * γ := fun e he => by
    obtain ⟨_, ⟨u, hu, rfl⟩, w, hw, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 he
    exact ⟨u, hu, w, hw, rfl⟩
  have h2 : ∀ u ∈ N, ∀ γ ∈ T, (u : E) * γ ∈ O := fun u hu γ hγ =>
    O.mul_mem (Subgroup.mem_sup_left ⟨u, hu, rfl⟩) (Subgroup.mem_sup_right hγ)
  have : Finite (E ⧸ A) := A.quotient_finite_of_isOpen hA
  have : Finite (π.ker ⧸ N) := N.quotient_finite_of_isOpen hN.1
  have : Finite (E ⧸ O) := Finite.of_surjective
    (fun a : (E ⧸ A) × (π.ker ⧸ N) => ((a.1.out * (a.2.out : π.ker) : E) : E ⧸ O)) fun e => by
      obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective e
      obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul A e
      obtain ⟨s, s1, s2⟩ := h _ (A.inv_mem a.2)
      let f : π.ker := ⟨(a : E)⁻¹ * s⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv π s, s2, mul_inv_cancel]⟩
      obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul N f
      refine ⟨(e, f), QuotientGroup.eq.2 ?_⟩
      rw [ha, hu]
      convert h2 _ (N.inv_mem u.2) s s1 using 1
      simp only [f, Subgroup.coe_mul, Subgroup.coe_inv]
      group
  have : O.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine ⟨O, Subgroup.isOpen_of_isClosed_of_finiteIndex _ ?_, h1⟩
  have h3 : (O : Set E) = (fun a : π.ker × E => (a.1 : E) * a.2) '' ((N : Set π.ker) ×ˢ (T : Set E)) :=
    Set.ext fun e => ⟨fun he => by
      obtain ⟨u, hu, γ, hγ, rfl⟩ := h1 e he
      exact ⟨(u, γ), ⟨hu, hγ⟩, rfl⟩, by
      rintro ⟨a, ⟨hu, hγ⟩, rfl⟩
      exact h2 _ hu _ hγ⟩
  rw [h3]
  exact (((N.isClosed_of_isOpen hN.1).isCompact.prod hT.isCompact).image (by fun_prop)).isClosed

theorem exists_level_quotient_subset_mul (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (hπ : Continuous π) (hs : Function.Surjective π)
    {N : Subgroup π.ker} (hN : IsOpenNormalInExtension p π N) {A : Subgroup E} (hA : IsOpen (A : Set E)) {I : Type} [Finite I]
    (T : I → Subgroup E) (hT : ∀ i : I, IsClosed (T i : Set E) ∧ ∀ a ∈ A, ∃ s ∈ T i, π s = π a) :
    ∃ (EU : Subgroup E) (Γ1 : Subgroup (padicAbsGaloisGroup p)) (E1 : Type) (_ : Group E1) (_ : TopologicalSpace E1)
      (_ : IsTopologicalGroup E1) (_ : CompactSpace E1) (_ : T2Space E1) (_ : TotallyDisconnectedSpace E1)
      (π1 : E1 →* Γ1) (Q : EU →* E1) (q : N →* π1.ker), EU ≤ ExtensionNormaliser π N ∧ Quo p π N EU π1 Q q ∧
      ∀ (i : I), ∀ e ∈ EU, ∃ u ∈ N, ∃ γ ∈ T i, e = (u : E) * γ := by
  choose O h1 h2 using fun i => exists_open_subgroup_subset_mul hπ hN hA (hT i).1 (hT i).2
  obtain ⟨Ω, hΩ, eΩ⟩ := isOpen_induced_iff.1 hN.1
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (hΩ.inter (isOpen_iInter_of_finite h1))
    ⟨by change (1 : π.ker) ∈ Subtype.val ⁻¹' Ω
        rw [eΩ]; exact N.one_mem, Set.mem_iInter.2 fun i => (O i).one_mem⟩
  have := W.isNormal'
  obtain ⟨EU, Γ1, E1, _, _, _, _, _, _, π1, Q, q, hle, hQ, hd⟩ := exists_proP_quotient_extension p hΓ hπ hs hN.1 W.toSubgroup W.isOpen
    fun f hf => by
      change f ∈ (N : Set π.ker)
      rw [← eΩ]; exact (hW hf).1
  refine ⟨EU, Γ1, E1, _, _, inferInstance, inferInstance, inferInstance, inferInstance, π1, Q, q, hle, hQ,
    fun i e he => ?_⟩
  obtain ⟨u, hu, w, hw, rfl⟩ := hd e he
  obtain ⟨u', hu', γ, hγ, rfl⟩ := h2 i w (Set.mem_iInter.1 (hW hw).2 i)
  exact ⟨u * u', N.mul_mem hu hu', γ, hγ, (mul_assoc _ _ _).symm⟩

theorem quotient_map_conjNormal₂ {N : Subgroup π.ker} {EU : Subgroup E} {π1 : E2 →* Γ1} {Q : EU →* E2} {q : N →* π1.ker}
    (hQ : Quo p π N EU π1 Q q) (e : EU) (w w' : N) (h : (w' : π.ker) = MulAut.conjNormal (e : E) (w : π.ker)) :
    q w' = MulAut.conjNormal (Q e) (q w) := Subtype.ext (by
  obtain ⟨-, q2, -, -, -, -, -, -, q9, -⟩ := hQ
  let u0 : EU := ⟨((w : π.ker) : E), (q2 _).2 w.2⟩
  rw [← q9 w' (e * u0 * e⁻¹) (by rw [h]; rfl), MulAut.conjNormal_apply, ← q9 w u0 rfl, map_mul, map_mul, map_inv])

theorem marking_of_normalizer_surjects (hp : p ≠ 2) (hπ : Continuous π) {N : Subgroup π.ker} (hN : IsOpenNormalInExtension p π N) {EU : Subgroup E}
    {π1 : E2 →* Γ1} {Q : EU →* E2} {q : N →* π1.ker} (hQ : Quo p π N EU π1 Q q) {n : ℕ} {x : Fin n → π.ker}
    (hMk : MkAll p π x) {g1 n1 : ℕ} {α β : Fin g1 → π1.ker} {y y' : Fin n1 → π1.ker} {cb : Fin n1 → Fin n}
    {tb : Fin n1 → π.ker} (hL : ListsCuspDoubleCosets x N cb tb) (hI : Img x q cb tb y) (hP : ProP p π1.ker) (hM : MarkSys p α β y)
    (hy : ∀ b : Fin n1, IsConj (y' b) (y b))
    (hb : ∀ (b : Fin n1) (γ : E2), ∃ η : E2, π1 η = π1 γ ∧ η ∈ ExtensionNormaliser π1 (Cyc (y' b))) : CrossedProductExtension.IsMarkedExtension p π1 y := fun b => by
  have ⟨_, _, _, q4, _, _, q7, q8, _, q10⟩ := hQ
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p hπ
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p q4
  obtain ⟨uu, hu1, hu2⟩ := PuncturedLineInertia.proPPadicPowers_holds₂ p π1.ker (y b) hP
  refine ⟨uu, hu1, hu2, fun h => ?_⟩
  obtain ⟨e, rfl⟩ := q7 h
  obtain ⟨t, ht⟩ := exists_conj_cusp_padicCyclotomicChar p hP hMk hN.1 q10.1 hL hI (e : E) (MulAut.conjNormal (Q e)) (quotient_map_conjNormal₂ hQ e) (hN.2 e) b
    (fun b' t ht => by
      obtain ⟨η, a1, a2⟩ := hb b (Q e)
      obtain ⟨c, hc⟩ := isConj_iff.1 (hy b)
      let a : π1.ker := ⟨Q e * c * η⁻¹, by
        rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, a1, show π1 c = 1 from c.2]; group⟩
      refine (cusp_eq_and_mem_cyc_of_mem_conj_cusp_groups p hp hP hM b' b t (a * c⁻¹) _ (fun h => (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_cusp_max p hp hP hM b).1
        ((map_eq_one_iff _ (MulAut.conjNormal (Q e)).injective).1 h)) ht ?_).1
      rw [show a * c⁻¹ * y b * (a * c⁻¹)⁻¹ = a * y' b * a⁻¹ by rw [← hc]; group, mem_cyc_conj_iff_conj_mem_cyc]
      convert ((MarkedGraphOfGroups.as_NE _ _).1 a2 _).1 (self_mem_procyclic (y' b)) using 1
      refine Subtype.ext ?_
      simp only [a, ← hc, Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conjNormal_apply]
      group) uu hu1 hu2
  exact ⟨t, by rw [q8]; exact congrArg Subtype.val ht⟩

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
