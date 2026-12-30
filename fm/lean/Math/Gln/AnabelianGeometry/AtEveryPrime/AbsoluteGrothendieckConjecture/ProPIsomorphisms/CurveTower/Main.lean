import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.CurveTower.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.CurveTower.CuspPlaces

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.CurveTower
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem curve_section_gives_tower_atEveryPrime (h : InAtEveryPrime p) (hZ : Zen_Cut_atEveryPrime p) (hP : Plc_Cut p) : CurveSectionGivesTowerAtEveryPrime p := by
  intro X A M _ _ _ _ _ b S π ε s ac hπ hε hC hs hj ha
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := (hP M X.F X.n X.x b S π ε hπ hε hC).2 ac ha
  have hi : ∀ (σ : A.G1) (z : AlgebraicClosure M), s σ (s σ⁻¹ z) = z := fun σ z => by
    rw [← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  have hcj : ∀ (σ : A.G1) (γ : ClassGroupPTorsion.GaM M), ∃ γ' : ClassGroupPTorsion.GaM M, ∀ z, γ' (s σ z) = s σ (γ z) := fun σ γ =>
    CurveSurfaceGroup.as_conj (M := M) (s σ) (fun z => by
      obtain ⟨z', hz'⟩ := hs.2.1 σ⁻¹ z
      exact ⟨z', by rw [← hz', hi]⟩) γ
  obtain ⟨r, hr⟩ := CurveSurfaceGroup.as_restr (M := KernelFixedField₃ π) s fun σ z => ⟨⟨s σ z, by
    rw [IntermediateField.mem_fixedField_iff]
    intro γ' hγ'
    obtain ⟨γ, h1⟩ := hcj σ⁻¹ γ'
    have h2 : π γ = 1 := by rw [hj _ _ _ h1, (MonoidHom.mem_ker.1 hγ' : π γ' = 1), map_one]
    have h3 := (IntermediateField.mem_fixedField_iff _ _).1 z.2 γ h2
    have h4 := hi σ⁻¹ z
    rw [inv_inv] at h4
    have h5 := h1 (s σ z)
    rw [h4, h3] at h5
    rw [← hi σ (γ' _), ← h5]⟩, rfl⟩
  have hr' : ∀ (σ : A.G1) (z : KernelFixedField₃ π), ((r σ z : KernelFixedField₃ π) : AlgebraicClosure M) = s σ z := fun σ z => (hr σ z).symm
  have hq : ∀ c : Qb p, ((algebraMap (Qb p) (KernelFixedField₃ π) c : KernelFixedField₃ π) : AlgebraicClosure M) =
      algebraMap M (AlgebraicClosure M) (algebraMap (Qb p) M c) :=
    fun c => IsScalarTower.algebraMap_apply (Qb p) M (AlgebraicClosure M) c
  have : IsScalarTower (Qb p) (RatFunc (Qb p)) (KernelFixedField₃ π) := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply (Qb p) M (KernelFixedField₃ π), IsScalarTower.algebraMap_apply (RatFunc (Qb p)) M (KernelFixedField₃ π),
      ← IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) M]
  have hH : compatibleActionsAtEveryPrime M ac r := by
    refine ⟨fun σ d => RingEquiv.ext fun z => Subtype.ext ?_, k1, k2, k3, fun σ c => Subtype.ext ?_, fun z => ?_⟩
    · obtain ⟨γ, rfl⟩ := hπ.2.1 d
      obtain ⟨γ', h1⟩ := hcj σ γ
      rw [RingAut.mul_apply, RingAut.mul_apply, ← hj σ γ γ' h1, ha, hr', hr', ha, h1]
    · rw [hr', hq, hq, hs.1]
    · obtain ⟨U, h1, h2⟩ := hs.2.2 z
      exact ⟨U, h1, fun σ hσ => Subtype.ext ((hr' σ z).trans (h2 σ hσ))⟩
  have hQ : cuspPlaceStabilizersAtEveryPrime ac b := by
    refine ⟨fun c => k4 (b c), k5, fun O => ?_, fun O c hc => ?_⟩
    · obtain ⟨V, h1, h2, -⟩ := k6 O
      by_cases hV : V ∈ S
      · obtain ⟨c, rfl⟩ := (hC.2.1 V).1 hV
        exact Or.inr ⟨c, h1⟩
      · exact Or.inl (h2 hV)
    · obtain ⟨V, h1, -, h2⟩ := k6 O
      exact h2 c (Subtype.ext (h1.symm.trans hc))
  obtain ⟨i, hg⟩ := exists_finiteDimensional_genus_eq_atEveryPrime (compatibleActionsTowerAtEveryPrime hH) (IsScalarTower.toAlgHom (RatFunc (Qb p)) M (KernelFixedField₃ π)) (mem_compatibleActionsTower_base_iff_atEveryPrime hH)
  refine ⟨compatibleActionsRamifiedTowerAtEveryPrime hH hQ, (AlgEquiv.refl : KernelFixedField₃ π ≃ₐ[Qb p] KernelFixedField₃ π), i,
    isFullTower_compatibleActionsTower_atEveryPrime hH hQ (hZ X).1 (h.w.w.cuspCondition₂ X A ⊤ isOpen_univ).1, hg, compatibleActionsTower_action_atEveryPrime hH, fun e z he => ?_⟩
  refine Eq.trans (congrArg Subtype.val (compatibleSemidirectAction_apply_atEveryPrime hH e z)) ?_
  rw [he, map_one]
  exact hr' _ z

end

end AbsoluteGrothendieck.ProPCurveIsomorphisms.CurveTower
