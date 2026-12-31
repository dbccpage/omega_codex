import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.HodgeTateJets.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.HodgeTateJetStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexGroupAction.RetractSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.OpenSubgroupClasses.OpenRetract

namespace AbsoluteGrothendieck.UniformWeights.Jet
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.T0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_eq_map_subtype_of_forall_mem {F : Type} [Group F] (U : Subgroup F) (l : List F) (hl : ∀ v ∈ l, v ∈ U) :
    ∃ l' : List U, l = l'.map U.subtype :=
  ⟨l.pmap (fun v hv => (⟨v, hv⟩ : U)) hl, by simp [List.map_pmap]⟩

theorem exists_funsKilledByDiffs_extend {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (D U : Subgroup F)
    (hU : IsOpen (U : Set F)) (N : Subgroup D) (r : U →* D) (hr : Continuous r) (hN : ∀ u : U, r u ∈ N)
    (hi : ∀ (v : D) (h : (v : F) ∈ U), r ⟨v, h⟩ = v) (j : ℕ) (f : D → ℂ_[p]) (hf : f ∈ funsKilledByDiffs p N j) :
    ∃ f' ∈ funsKilledByDiffs p U j, ∀ v : D, f' v = f v := by
  classical
  let Q : F → D → Prop := fun y d => y * (d : F)⁻¹ ∈ U
  have hQ : ∀ z ∈ U, ∀ y, Q (z * y) = Q y := by
    intro z hz y
    funext d
    simp only [Q, mul_assoc, U.mul_mem_cancel_left hz]
  let f' : F → ℂ_[p] := fun y =>
    if h : ∃ d, Q y d then f (r ⟨y * ((h.choose : D) : F)⁻¹, h.choose_spec⟩ * h.choose) else 0
  have key : ∀ y, (∃ w : D, ∀ z : U, f' (z * y) = f (r z * w)) ∨ ∀ z : U, f' (z * y) = 0 := by
    intro y
    by_cases h : ∃ d, Q y d
    · refine Or.inl ⟨r ⟨y * ((h.choose : D) : F)⁻¹, h.choose_spec⟩ * h.choose, fun z => ?_⟩
      have h' : ∃ d, Q (z * y) d := by rw [hQ z z.2]; exact h
      have e : h'.choose = h.choose := by congr 1; exact hQ z z.2 y
      simp only [f', dif_pos h']
      rw [← mul_assoc, ← map_mul]
      congr 3
      · exact Subtype.ext (by simp [e, mul_assoc])
    · refine Or.inr fun z => dif_neg ?_
      rw [hQ z z.2]; exact h
  refine ⟨f', ⟨continuous_iff_continuousAt.2 fun y => ?_, fun l h1 h2 y => ?_⟩, fun v => ?_⟩
  · have h0 : ContinuousAt (fun z : F => f' (z * y)) 1 := by
      refine ContinuousOn.continuousAt ?_ (hU.mem_nhds U.one_mem)
      rw [continuousOn_iff_continuous_domRestrict]
      rcases key y with ⟨w, hw⟩ | hw
      · have : (U : Set F).domRestrict (fun z : F => f' (z * y)) = fun z : U => f (r z * w) := funext hw
        rw [this]
        exact hf.1.comp (hr.mul continuous_const)
      · have : (U : Set F).domRestrict (fun z : F => f' (z * y)) = fun _ : U => 0 := funext hw
        rw [this]
        exact continuous_const
    have h1 : ContinuousAt (fun t : F => t * y⁻¹) y := (continuous_id.mul continuous_const).continuousAt
    have h2 := ContinuousAt.comp_of_eq h0 h1 (mul_inv_cancel y)
    simpa [Function.comp_def] using h2
  · obtain ⟨l', rfl⟩ := exists_eq_map_subtype_of_forall_mem U l h1
    rw [← dif_comp_monoidHom₂]
    rcases key y with ⟨w, hw⟩ | hw
    · have e : (fun z : U => f' (U.subtype z * y)) = fun z : U => f (r z * w) := funext hw
      rw [e, dif_comp_monoidHom₂ r l' fun z => f (z * w)]
      refine hf.2 _ (fun v hv => ?_) (by simpa using h2) w
      obtain ⟨u, -, rfl⟩ := List.mem_map.1 hv
      exact hN u
    · have e : (fun z : U => f' (U.subtype z * y)) = fun _ : U => 0 := funext hw
      rw [e]
      exact dif_fun_zero₂ l'
  · have h : ∃ d, Q v d := ⟨v, by simp [Q]⟩
    simp only [f', dif_pos h]
    have := hi (v * h.choose⁻¹) h.choose_spec
    erw [this]
    rw [inv_mul_cancel_right]

theorem funsKilledByDiffs_anti {F : Type} [Group F] [TopologicalSpace F] {N N' : Subgroup F} (h : N' ≤ N) (j : ℕ) :
    funsKilledByDiffs p N j ≤ funsKilledByDiffs p N' j := fun _ hf => ⟨hf.1, fun l h1 => hf.2 l fun v hv => h (h1 v hv)⟩

theorem isOpen_normalCore_of_isOpen₅ {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    (U : Subgroup F) (hU : IsOpen (U : Set F)) : IsOpen (U.normalCore : Set F) := by
  have : Finite (F ⧸ U) := U.quotient_finite_of_isOpen hU
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ (U.normalCore_isClosed (U.isClosed_of_isOpen hU))

theorem hodgeTateJets_pass_to_open_subgroups : HodgeTateJetsPassToOpenSubgroups p := by
  intro H0 F _ _ _ _ _ _ ρ V H1 h ρ1 hV hH1 hA he hJ
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen hV).isCompact
  refine augmentationJetsHodgeTate_restrict p ρ h ρ1 (fun v => (v : F)) hH1 (GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.isAction_restrict_subgroup p (ρ := ρ) (h10 := h) ρ1 he hA) he hJ
    fun N hN _ => ?_
  have hMo := GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.isOpen_map_subtype_of_isOpen₂ hV N hN
  refine ⟨(N.map V.subtype).normalCore, isOpen_normalCore_of_isOpen₅ _ hMo, inferInstance, fun j f hf => ?_⟩
  obtain ⟨f', h1, h2⟩ := exists_funsKilledByDiffs_extend p V _ hMo N (Subgroup.inclusion (Subgroup.map_subtype_le N))
    (continuous_subtype_val.subtype_mk _) (fun u => GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.mk_mem_of_map_subtype N u) (fun _ _ => rfl) j f hf
  exact ⟨f', funsKilledByDiffs_anti p (Subgroup.normalCore_le _) j h1, h2⟩

theorem hodgeTateJets_pass_to_closed_subgroups : HodgeTateJetsPassToClosedSubgroups p := by
  intro H0 F _ _ _ _ _ _ ρ D ρ1 hH0 hP hF hA hD hFr he hJ
  haveI : CompactSpace D := isCompact_iff_compactSpace.1 hD.isCompact
  refine augmentationJetsHodgeTate_restrict p ρ le_rfl ρ1 (fun v => (v : F)) hH0 (GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.isAction_restrict_subgroup p (ρ := ρ) (h10 := le_rfl) ρ1 he hA) he hJ fun N hN _ => ?_
  have hGc : IsClosed ((N.map D.subtype : Subgroup F) : Set F) := by
    rw [Subgroup.coe_map]
    exact ((N.isClosed_of_isOpen hN).isCompact.image continuous_subtype_val).isClosed
  obtain ⟨O, hO, hON⟩ := isOpen_induced_iff.1 hN
  have hO1 : (1 : F) ∈ O := by
    have : (1 : D) ∈ Subtype.val ⁻¹' O := hON ▸ N.one_mem
    exact this
  obtain ⟨M, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO hO1
  have hU0 : IsOpen ((N.map D.subtype ⊔ M.toSubgroup : Subgroup F) : Set F) :=
    Subgroup.isOpen_mono le_sup_right M.isOpen'
  obtain ⟨U, hGU, π, hUo, hUU, hπ, hπ1⟩ := ProPTreeDecomposition.FreeSystemCharacters.finiteRankClosedSubgroupRetract_holds p F hP hF (N.map D.subtype) _ hGc hU0 le_sup_left
    (ProPTreeDecomposition.VertexGroupAction.finiteDimensional_modPHom_map_of_freeP p N (OpenSubgroupsFreeSurfaceProP.Final.schreierFreeProP_holds p D (ProPTreeDecomposition.VertexGroupAction.proP_subgroup_of_proP p hP D) hFr N hN))
  let r : U →* D := (Subgroup.inclusion (Subgroup.map_subtype_le N)).comp π
  have hin : ∀ v : D, (v : F) ∈ U → v ∈ N := by
    intro v hv
    have h1 := hUU hv
    haveI := M.isNormal'
    rw [← SetLike.mem_coe, Subgroup.mul_normal] at h1
    obtain ⟨_, ⟨a, ha, rfl⟩, b, hb, e⟩ := h1
    have hb' : a⁻¹ * v ∈ N := by
      rw [← SetLike.mem_coe, ← hON]
      refine hM ?_
      have : ((a⁻¹ * v : D) : F) = b := by
        rw [Subgroup.coe_mul, ← e]
        simp
      rw [this]
      exact hb
    simpa using N.mul_mem ha hb'
  refine ⟨U.normalCore, isOpen_normalCore_of_isOpen₅ U hUo, inferInstance, fun j f hf => ?_⟩
  obtain ⟨f', h1, h2⟩ := exists_funsKilledByDiffs_extend p D U hUo N r ((continuous_subtype_val.comp hπ).subtype_mk _)
    (fun u => by
      obtain ⟨w, hw, e⟩ := (π u).2
      have : r u = w := Subtype.ext e.symm
      exact this ▸ hw)
    (fun v h => Subtype.ext (congrArg (fun z : N.map D.subtype => (z : F)) (hπ1 ⟨v, v, hin v h, rfl⟩))) j f hf
  exact ⟨f', funsKilledByDiffs_anti p U.normalCore_le j h1, h2⟩

end
end AbsoluteGrothendieck.UniformWeights.Jet
