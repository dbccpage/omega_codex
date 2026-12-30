import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.MaximalProPQuotient.FormUnderAutomorphism
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.OpenSubgroupType.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Theorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.IntermediateTheorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.MaximalProPQuotient.WeightCondition

namespace AbsoluteGrothendieck.ClosedGroupLevels.ProPQuotientInvariants
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll Up largest_proL_quotient_holds)
open AbsoluteGrothendieck.ClosedSurfaceTowers.Cv (surfSys_of_pre pre_of_surfSys rel_nil_eq_prod_commutators SurfaceRelationSolutions card_surfaceRelationSolutions)
open AbsoluteGrothendieck.CurveSurfaceGroup (as_rel_map)
open AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem (tp)
open AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.MaximalProPQuotient₂ AbsoluteGrothendieck.LevelTreeComparison.Ba
open AbsoluteGrothendieck.SecondMomentModules (om)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem nu_type : ProfiniteSurfaceLocalTheorem.OpenSubgroupIsSurfaceGroup := ProfiniteSurfaceLocalTheorem.OpenSubgroupType.openSubgroupIsSurfaceGroup_of_hasType CurveGroupType.openSubgroupHasType_holds

theorem nu_cardZ : Nat.card (Multiplicative (ZMod p)) = p := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

theorem isPGroup_multiplicative_zmod₂ : IsPGroup p (Multiplicative (ZMod p)) := IsPGroup.of_card (n := 1) (by rw [nu_cardZ, pow_one])

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
theorem nu_card {g : ℕ} {α β : Fin g → F} (h : CurveSurfaceGroup.Pre p α β (nil F)) (A : Type) [CommGroup A] [Finite A]
    (hA : IsPGroup p A) : Nat.card {χ : F →* A // IsLocallyConstant χ} = Nat.card A ^ g * Nat.card A ^ g := by
  rw [← card_surfaceRelationSolutions A g]
  have hr : ∀ χ : F →* A, rel (fun i => χ (α i)) (fun i => χ (β i)) (nil A) = 1 := fun χ => by
    have := as_rel_map χ α β (nil F)
    rw [h.1, map_one, rel_nil_eq_prod_commutators] at this
    rw [rel_nil_eq_prod_commutators]
    exact this.symm
  refine Nat.card_congr (Equiv.ofBijective (fun χ => (⟨(fun i => χ.1 (α i), fun i => χ.1 (β i)), hr χ.1⟩ : SurfaceRelationSolutions A g))
    ⟨fun χ ψ e => ?_, fun r => ?_⟩)
  · have e1 := congrArg (fun w : SurfaceRelationSolutions A g => w.1.1) e
    have e2 := congrArg (fun w : SurfaceRelationSolutions A g => w.1.2) e
    exact Subtype.ext ((h.2 A hA _ _ _ (hr ψ.1)).unique ⟨χ.2, congrFun e1, congrFun e2, fun c => c.elim0⟩
      ⟨ψ.2, fun _ => rfl, fun _ => rfl, fun c => c.elim0⟩)
  · obtain ⟨t, h0, ha, hb, -⟩ := (h.2 A hA r.1.1 r.1.2 (nil A) r.2).exists
    exact ⟨⟨t, h0⟩, Subtype.ext (Prod.ext (funext ha) (funext hb))⟩

theorem nu_gen {g g' : ℕ} {a b : Fin g → (⊤ : Subgroup F)} {a' b' : Fin g' → (⊤ : Subgroup F)}
    (h : SurfSys p ⊤ g a b) (h' : SurfSys p ⊤ g' a' b') : g = g' := by
  have e := (nu_card (pre_of_surfSys h) _ isPGroup_multiplicative_zmod₂).symm.trans (nu_card (pre_of_surfSys h') _ isPGroup_multiplicative_zmod₂)
  rw [nu_cardZ, ← pow_add, ← pow_add] at e
  have := Nat.pow_right_injective (Fact.out : p.Prime).two_le e
  omega
end

theorem two_mul_cover_genus_eq (i : ℕ) {g : ℕ} (h : 3 ≤ 2 * g + 0) : i * (g - 1) + 1 + (i * (g - 1) + 1) = i * (2 * g + 0 - 2) + 2 := by
  rw [show 2 * g + 0 - 2 = 2 * (g - 1) by omega]
  ring

variable (p)
theorem nu_num : QuotientGenusAndHomologyAction p := by
  intro F _ _ _ _ _ _ g n α β x U F1 _ _ _ _ _ _ q hn h3 hP hU hq
  subst hn
  obtain rfl : x = nil F := Subsingleton.elim _ _
  have hg : 2 ≤ g := by omega
  obtain ⟨α1, β1, h1, hI⟩ := nu_type F g α β U (by omega) hP hU
  have hA := surfSys_of_pre (proP_presentation_maximal_quotient largest_proL_quotient_holds hU hq h1) (two_le_index_mul_genus_sub_one_add_one hU hg)
  refine ⟨⟨_, _, _, rfl, hA⟩, fun g1 n1 a b y ⟨hn1, hS⟩ => ⟨?_, fun ψ κ u hψ hκ hψU hc => ?_⟩⟩
  · rw [hn1, ← nu_gen hA hS, ← two_mul_cover_genus_eq _ h3]; ring
  have hN : (U.index : ℤ_[p]) ≠ 0 := by
    have : Finite (F ⧸ U) := U.quotient_finite_of_isOpen hU
    exact Nat.cast_ne_zero.2 U.index_ne_zero_of_finite
  have key : ∀ (m m' : F → ℤ_[p]), IsHom p ⊤ m → IsHom p ⊤ m' → ∃ l l' : F1 → ℤ_[p],
      IsHom p ⊤ l ∧ IsHom p ⊤ l' ∧
      om p (tp fun i => q (α1 i)) (tp fun i => q (β1 i)) l l' = (U.index : ℤ_[p]) * om p (tp α) (tp β) m m' ∧
      om p (tp fun i => q (α1 i)) (tp fun i => q (β1 i)) (fun z => l (κ z)) (fun z => l' (κ z)) =
        (U.index : ℤ_[p]) * om p (tp α) (tp β) (fun z => m (ψ z)) (fun z => m' (ψ z)) := by
    intro m m' hm hm'
    obtain ⟨l, hl, kl⟩ := exists_isHom_descend_to_proPQuotient largest_proL_quotient_holds hU hq hm
    obtain ⟨l', hl', kl'⟩ := exists_isHom_descend_to_proPQuotient largest_proL_quotient_holds hU hq hm'
    have c : ∀ v : U, κ (q v) = q ⟨_, (hψU v).2 v.2⟩ := fun v => (hc v ⟨_, (hψU v).2 v.2⟩ rfl).symm
    refine ⟨l, l', hl, hl', ?_, ?_⟩
    · rw [← hI p m m' hm hm']
      simp only [om, kl, kl']
    · refine Eq.trans ?_ (hI p _ _ (isHom_comp_continuous_hom ψ.toMonoidHom hψ hm) (isHom_comp_continuous_hom ψ.toMonoidHom hψ hm'))
      simp only [om, c, kl, kl']
  refine ⟨fun H => ?_, fun H m m' hm hm' => ?_⟩
  · obtain ⟨m, m', hm, hm', h0⟩ := OpenSubgroupsFreeSurfaceProP.H2.h2_dual_pair p (surfSys_of_pre (proP_presentation_of_profinite_presentation (p := p) hP) hg)
    obtain ⟨l, l', hl, hl', k1, k2⟩ := key m m' hm hm'
    refine form_comp_eq_mul_of_other_surface_system hA hS κ.toMonoidHom hκ _ (form_comp_eq_mul_of_one_pair hA _ _ hl hl' ?_ (k2.trans ?_))
    · refine k1 ▸ mul_ne_zero hN ?_
      exact h0 ▸ one_ne_zero
    · rw [H m m' hm hm', mul_left_comm, ← k1]
  · obtain ⟨l, l', hl, hl', k1, k2⟩ := key m m' hm hm'
    have k3 := form_comp_eq_mul_of_other_surface_system hS hA κ.toMonoidHom hκ _ H l l' hl hl'
    refine mul_left_cancel₀ hN (k2.symm.trans (k3.trans ?_))
    rw [mul_left_comm, ← k1]

variable {p} in
theorem nu_Op {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] {N A : Subgroup F} (hA : IsOpen (A : Set F)) (h1 : Op p N ≤ A) (h2 : A ≤ N) :
    Op p N = Op p A := by
  have hN := Subgroup.isOpen_mono h2 hA
  have : CompactSpace N := isCompact_iff_compactSpace.1 (N.isClosed_of_isOpen hN).isCompact
  obtain ⟨⟨F1, _, _, _, _, _, _, q, hq⟩, u2⟩ := largest_proL_quotient_holds p F N hN
  have hM := LevelTreeComparison.MaximalProPQuotient.isOpen_map_of_continuous_surjective q hq.1 hq.2.1 (A := A.subgroupOf N) (hA.preimage continuous_subtype_val)
  set M := (A.subgroupOf N).map q
  have : Finite (F1 ⧸ M) := M.quotient_finite_of_isOpen hM
  have : M.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨k, hk⟩ := (u2 F1 q hq).1 M.normalCore (Subgroup.isOpen_of_isClosed_of_finiteIndex _
    (Subgroup.normalCore_isClosed _ (M.isClosed_of_isOpen hM))) inferInstance
  refine LevelTreeComparison.MaximalProPQuotient.proPResidual_eq_of_pow_mem hA h2 k fun g hg => ?_
  obtain ⟨a, ha, e⟩ := M.normalCore_le (M.normalCore.pow_index_mem (q ⟨g, hg⟩))
  have h3 := h1 ((mem_proPResidual_iff_map_eq_one hq (a⁻¹ * ⟨g, hg⟩ ^ p ^ k)).2 (by rw [map_mul, map_inv, e, hk, map_pow, inv_mul_cancel]))
  simpa using A.mul_mem (show (a : F) ∈ A from ha) h3

theorem nu_rk : OpenSubgroupRank p := by
  intro F _ _ _ _ _ _ g n α β x N A hn h3 hP hA h1 h2
  subst hn
  obtain rfl : x = nil F := Subsingleton.elim _ _
  obtain ⟨α1, β1, k1, -⟩ := nu_type F g α β A (by omega) hP hA
  have e := card_locallyConstant_homs_eq_pow_mul_pow k1 (Multiplicative (ZMod p))
  rw [nu_cardZ, ← pow_add, two_mul_cover_genus_eq _ h3] at e
  refine ⟨Eq.trans (Nat.card_congr (Equiv.subtypeEquivRight fun χ => and_iff_left_of_imp fun h d hd => ?_)) e, e⟩
  obtain ⟨⟨F1, _, _, _, _, _, _, q, hq⟩, u2⟩ := largest_proL_quotient_holds p F A hA
  obtain ⟨t, -, ht⟩ := (u2 F1 q hq).2.2.1 _ χ isPGroup_multiplicative_zmod₂ h
  rw [← ht, (mem_proPResidual_iff_map_eq_one hq d).1 (nu_Op hA h1 h2 ▸ hd), map_one]

end
end AbsoluteGrothendieck.ClosedGroupLevels.ProPQuotientInvariants
