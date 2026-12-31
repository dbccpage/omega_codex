import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexGroupAction.CuspClassExponent
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Restriction.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.EquivariantQuotient.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.EquivariantQuotient.MarkedSystems

namespace AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupAction
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
open AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {D : Subgroup F}

theorem finiteDimensional_modPHom_map_of_freeP (U : Subgroup D) (hU : IsFreeProP p U) :
    FiniteDimensional (ZMod p) (locallyConstantHomsZMod p (U.map D.subtype)) := by
  obtain ⟨m, a, ha⟩ := hU
  let j : U →* U.map D.subtype := D.subtype.subgroupMap U
  have hj : Continuous j := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  let ev : locallyConstantHomsZMod p (U.map D.subtype) →ₗ[ZMod p] (Fin m → ZMod p) :=
    { toFun := fun χ i => χ.1 (j (a i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine FiniteDimensional.of_injective ev ((injective_iff_map_eq_zero _).2 fun χ hχ => ?_)
  let T : U →* Multiplicative (ZMod p) := MonoidHom.mk' (fun u => Multiplicative.ofAdd (χ.1 (j u)))
    fun u v => by rw [map_mul, χ.2.2, ofAdd_add]
  obtain ⟨t0, -, hu⟩ := ha (Multiplicative (ZMod p)) (grp_zmod_pgroup p) fun _ => 1
  have h1 := hu T ⟨(χ.2.1.comp_continuous hj).comp Multiplicative.ofAdd, fun i =>
    congrArg Multiplicative.ofAdd (congrFun hχ i)⟩
  have h2 := hu 1 ⟨IsLocallyConstant.const 1, fun _ => rfl⟩
  ext w
  obtain ⟨u, rfl⟩ := D.subtype.subgroupMap_surjective U w
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun (h1.trans h2.symm) u)

variable {H : Subgroup (padicInertiaSubgroup p)} (ρ : H →* MulAut F) (ρ1 : H →* MulAut D)

theorem hom_eq_sum_restrict_eigenHom (hL : FiniteRankClosedSubgroupRetract p) (hD : IsClosed (D : Set F)) (hG : GalHyp p H F ρ)
    (hFr : IsFreeProP p (⊤ : Subgroup D)) (hA : isJointlyContinuousAction p H D ρ1) (U' : Subgroup D) (hU' : IsOpen (U' : Set D)) :
    ∃ (U : Subgroup F) (hle : ∀ u : U', ((u : D) : F) ∈ U) (H' : Subgroup (padicInertiaSubgroup p)), IsOpen (U : Set F) ∧
      IsOpen (H' : Set (padicInertiaSubgroup p)) ∧ H' ≤ H ∧ actionPreservesSubgroup p ρ1 H' U' ∧
      ∀ φ : U' → ℂ_[p], isContinuousHomToCp p U' φ → ∃ (n : ℕ) (c : Fin n → ℂ_[p]) (ψ : Fin n → U → ℂ_[p])
        (k : Fin n → ℤ), (∀ i, isCyclotomicEigenHom p ρ U H' (k i) (ψ i)) ∧ ∀ u : U', φ u = ∑ i, c i * ψ i ⟨_, hle u⟩ := by
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD.isCompact
  have hP := hG.2.2.1
  have hGc : IsClosed ((U'.map D.subtype : Subgroup F) : Set F) := by
    rw [Subgroup.coe_map]
    exact ((U'.isClosed_of_isOpen hU').isCompact.image continuous_subtype_val).isClosed
  obtain ⟨U, hGU, π, hUo, -, hπ, hπ1⟩ := hL F hP hG.2.2.2.1 (U'.map D.subtype) ⊤ hGc (by simp) le_top
    (finiteDimensional_modPHom_map_of_freeP p U' (AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierFreeProP_holds p D (proP_subgroup_of_proP p hP D) hFr U' hU'))
  obtain ⟨H2, h2o, h2, -, hdec⟩ := hG.2.2.2.2.2 U hUo
  obtain ⟨O, hO, hO1, hOt⟩ := grp_loc_triv p ρ1 hA U' hU'
  obtain ⟨H3, h3o, -, h3⟩ := exists_openSubgroup_inertia_subset p hG.2.1 O hO hO1
  refine ⟨U, fun u => hGU ⟨u, u.2, rfl⟩, H2 ⊓ H3, hUo, by rw [Subgroup.coe_inf]; exact h2o.inter h3o,
    inf_le_left.trans h2, fun σ hσ => mulAut_mem_iff_of_inv_mul_mem le_rfl _ (hOt σ (h3 σ hσ.2)), fun φ hφ => ?_⟩
  have hd := GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.isHom_comp_ofMapSubtype p U' hφ
  obtain ⟨n, c, ψ, k, hψ, he⟩ := hdec (fun u => φ (GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.ofMapSubtype U' (π u)))
    ⟨hd.1.comp hπ, fun u v => by simp only [map_mul]; exact hd.2 _ _⟩
  refine ⟨n, c, ψ, k, fun i => ⟨(hψ i).1, fun σ hσ => (hψ i).2 σ hσ.1⟩, fun u => ?_⟩
  have h4 := congrFun he ⟨u, hGU ⟨u, u.2, rfl⟩⟩
  rw [← h4]
  have h5 := hπ1 ⟨u, u, u.2, rfl⟩
  change φ u = φ (GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.ofMapSubtype U' (π ⟨_, _⟩))
  rw [h5]
  rfl

theorem eigenHom_restrict (hρ : ∀ σ (d : D), ((ρ1 σ d : D) : F) = ρ σ d) {U' : Subgroup D} {U : Subgroup F}
    (hle : ∀ u : U', ((u : D) : F) ∈ U) {H' : Subgroup (padicInertiaSubgroup p)} {k : ℤ} {ψ : U → ℂ_[p]}
    (h : isCyclotomicEigenHom p ρ U H' k ψ) : isCyclotomicEigenHom p ρ1 U' H' k fun u => ψ ⟨_, hle u⟩ := by
  refine ⟨⟨h.1.1.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _),
    fun u v => h.1.2 ⟨_, hle u⟩ ⟨_, hle v⟩⟩, fun σ hσ u hu => ?_⟩
  have h1 : ρ σ ((u : D) : F) ∈ U := hρ σ u ▸ hle ⟨_, hu⟩
  refine Eq.trans ?_ (h.2 σ hσ ⟨_, hle u⟩ h1)
  exact congrArg ψ (Subtype.ext (hρ σ u))

theorem vertexAction_g1 (hL : FiniteRankClosedSubgroupRetract p) (hD : IsClosed (D : Set F)) (hG : GalHyp p H F ρ)
    (hFr : IsFreeProP p (⊤ : Subgroup D)) (hA : isJointlyContinuousAction p H D ρ1)
    (hρ : ∀ σ (d : D), ((ρ1 σ d : D) : F) = ρ σ d) : openSubgroupHomologyHodgeTate p H D ρ1 := by
  intro U' hU'
  obtain ⟨U, hle, H', -, h1, h2, h3, h4⟩ := hom_eq_sum_restrict_eigenHom p ρ ρ1 hL hD hG hFr hA U' hU'
  refine ⟨H', h1, h2, h3, fun φ hφ => ?_⟩
  obtain ⟨n, c, ψ, k, hψ, he⟩ := h4 φ hφ
  exact ⟨n, c, _, k, fun i => eigenHom_restrict p ρ ρ1 hρ hle (hψ i), funext he⟩

theorem vertexAction_w01 (hL : FiniteRankClosedSubgroupRetract p) (hD : IsClosed (D : Set F)) (hG : GalHyp p H F ρ)
    (hFr : IsFreeProP p (⊤ : Subgroup D)) (hA : isJointlyContinuousAction p H D ρ1)
    (hρ : ∀ σ (d : D), ((ρ1 σ d : D) : F) = ρ σ d) (hW : OnlyWeightsZeroOne p ρ) : OnlyWeightsZeroOne p ρ1 := by
  classical
  intro U' H1 k0 φ hU' hH1 _ hφ0 hφ
  obtain ⟨U, hle, H', hUo, h1, h2, h3, h4⟩ := hom_eq_sum_restrict_eigenHom p ρ ρ1 hL hD hG hFr hA U' hU'
  obtain ⟨n, c, ψ, k, hψ, he⟩ := h4 φ hφ.1
  by_contra hk
  have hz : ∀ i, k i = k0 → ψ i = 0 := fun i hi => by
    by_contra h0
    exact hk (hi ▸ hW U H' (k i) (ψ i) hUo h1 h2 h0 (hψ i))
  have hcore := GenusZeroAndOpenSubgroups.EquivariantQuotient.relations_mem_span_fixed_single_weight (diffQuotientLimitZero_of_ne_two hG.1) (H' ⊓ H1) (by rw [Subgroup.coe_inf]; exact h1.inter hH1)
    (X := U') (Fin.cons k0 k) (Fin.cons φ fun i u => ψ i ⟨_, hle u⟩)
    (fun σ hσ u => by
      have hu : ρ1 ⟨σ, h2 hσ.1⟩ (u : D) ∈ U' := (h3 ⟨σ, h2 hσ.1⟩ hσ.1 _).2 u.2
      refine ⟨⟨_, hu⟩, fun i => ?_⟩
      induction i using Fin.cases with
      | zero => exact hφ.2 ⟨σ, h2 hσ.1⟩ hσ.2 u hu
      | succ i => exact (eigenHom_restrict p ρ ρ1 hρ hle (hψ i)).2 ⟨σ, h2 hσ.1⟩ hσ.1 u hu)
    _ (Fin.cons 1 fun i => - c i) le_rfl (fun u => by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, one_mul, neg_mul, Finset.sum_neg_distrib, he u]
      ring)
  have key : ∀ u, (Fin.cons 1 fun i => - c i : Fin (n + 1) → ℂ_[p]) 0 * φ u = 0 := by
    refine Submodule.span_induction (p := fun d _ => ∀ u, d 0 * φ u = 0) ?_ (fun u => by simp)
      (fun d d' _ _ h h' u => by rw [Pi.add_apply, add_mul, h, h', add_zero])
      (fun s d _ h u => by rw [Pi.smul_apply, smul_eq_mul, mul_assoc, h, mul_zero]) hcore
    rintro d ⟨hd, k1, hk1, -⟩ u
    by_cases h0 : d 0 = 0
    · rw [h0, zero_mul]
    have h5 := hd u
    rw [Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero] at h5
    · exact h5
    intro i _
    by_cases hi : d i.succ = 0
    · rw [hi, zero_mul]
    · have h6 : k i = k0 := (hk1 _ hi).trans (hk1 0 h0).symm
      simp only [Fin.cons_succ, hz i h6, Pi.zero_apply, mul_zero]
  exact hφ0 (funext fun u => by simpa using key u)
end
end
end AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupAction
