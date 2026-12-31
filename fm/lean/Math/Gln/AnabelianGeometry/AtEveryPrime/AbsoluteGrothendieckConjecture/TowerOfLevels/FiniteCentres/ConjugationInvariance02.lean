import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.FiniteCentres.ConjugationInvariance02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.EtaEquivariance.Main


namespace AbsoluteGrothendieck.LevelTower.Fi
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.LevelTower.Xx
variable {X : CtxAtEveryPrime p}

def isConjInvariantFunctionalAtEveryPrime (V : Subgroup X.F) (𝒴 : ContinuousPadicComplexHoms p V →ₗ[ℂ_[p]] ℂ_[p]) (g : X.F) : Prop :=
  ∀ φ ψ : ContinuousPadicComplexHoms p V, (∀ v w : V, (w : X.F) = g * v * g⁻¹ → (ψ : V → ℂ_[p]) v = (φ : V → ℂ_[p]) w) → 𝒴 ψ = 𝒴 φ

def conjugateHomAtEveryPrime {V : Subgroup X.F} (g : X.F) (hg : ∀ v ∈ V, g * v * g⁻¹ ∈ V) (φ : ContinuousPadicComplexHoms p V) : ContinuousPadicComplexHoms p V :=
  ⟨fun v => (φ : V → ℂ_[p]) ⟨g * v * g⁻¹, hg v v.2⟩, φ.2.1.comp
    (((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _), fun u v => by
      rw [← φ.2.2]
      exact congrArg _ (Subtype.ext (by simp [mul_assoc]))⟩

theorem finiteCentre_Inv_cj_atEveryPrime {V : Subgroup X.F} {𝒴 : ContinuousPadicComplexHoms p V →ₗ[ℂ_[p]] ℂ_[p]} {g : X.F} (h : isConjInvariantFunctionalAtEveryPrime V 𝒴 g)
    (hg : ∀ v ∈ V, g * v * g⁻¹ ∈ V) (φ : ContinuousPadicComplexHoms p V) : 𝒴 (conjugateHomAtEveryPrime g hg φ) = 𝒴 φ :=
  h φ _ fun _ _ hw => congrArg (φ : V → ℂ_[p]) (Subtype.ext hw.symm)

def functionalStabiliserAtEveryPrime (V0 V : Subgroup X.F) (hn : ∀ g ∈ V0, ∀ v ∈ V, g * v * g⁻¹ ∈ V) (𝒴 : ContinuousPadicComplexHoms p V →ₗ[ℂ_[p]] ℂ_[p]) :
    Subgroup X.F where
  carrier := {g | g ∈ V0 ∧ isConjInvariantFunctionalAtEveryPrime V 𝒴 g}
  one_mem' := ⟨one_mem _, fun φ ψ h => congrArg 𝒴 (Subtype.ext (funext fun v => h v v (by simp)))⟩
  mul_mem' := fun {g g'} hg hg' => ⟨mul_mem hg.1 hg'.1, fun φ ψ h => by
    rw [← finiteCentre_Inv_cj_atEveryPrime hg.2 (hn g hg.1) φ]
    refine hg'.2 _ _ fun v w hw => h v _ ?_
    show g * w * g⁻¹ = _
    rw [hw]
    simp [mul_assoc]⟩
  inv_mem' := fun {g} hg => ⟨inv_mem hg.1, fun φ ψ h =>
    (hg.2 ψ φ fun v w hw => (h w v (by rw [hw]; simp [mul_assoc])).symm).symm⟩

theorem finiteCentre_le_St_atEveryPrime {V0 V : Subgroup X.F} (hn : ∀ g ∈ V0, ∀ v ∈ V, g * v * g⁻¹ ∈ V) (𝒴 : ContinuousPadicComplexHoms p V →ₗ[ℂ_[p]] ℂ_[p])
    (h : V ≤ V0) : V ≤ functionalStabiliserAtEveryPrime V0 V hn 𝒴 := fun g hg => ⟨h hg, fun φ ψ h => congrArg 𝒴 (Subtype.ext (funext fun v =>
      (h v (⟨g, hg⟩ * v * (⟨g, hg⟩ : V)⁻¹) rfl).trans (HC_apply_conj₂_atEveryPrime φ.2 _ _)))⟩

theorem norm_le_of_integral_homs_second_atEveryPrime {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) (𝒴 : ContinuousPadicComplexHoms p V →ₗ[ℂ_[p]] ℂ_[p]) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ (l : X.F → ℤ_[p]) (φ : ContinuousPadicComplexHoms p V), IsHom p V l → (∀ v : V, (φ : V → ℂ_[p]) v = GaussFieldAbelConverse.zc p (l v)) →
      ‖𝒴 φ‖ ≤ C) (m : ContinuousPadicComplexHoms p V) (hm : ∀ v, ‖(m : V → ℂ_[p]) v‖ ≤ 1) : ‖𝒴 m‖ ≤ C := by
  obtain ⟨h, a, π, hπ, hx⟩ := exists_basis_expansion_HC_atEveryPrime X hV
  have e : m = ∑ i, (m : V → ℂ_[p]) (a i) • (⟨_, zc_comp_isHom_mem_HC_atEveryPrime (hπ i)⟩ : ContinuousPadicComplexHoms p V) := by
    refine Subtype.ext (funext fun v => ?_)
    rw [hx _ m.2 v]
    simp [mul_comm]
  rw [e, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun i _ => ?_
  rw [map_smul, norm_smul]
  exact (mul_le_mul (hm _) (hb _ _ (hπ i) fun _ => rfl) (norm_nonneg _) zero_le_one).trans_eq (one_mul C)

theorem finiteCentre_norm_atEveryPrime {S V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) (hVS : V ≤ S)
    (hn : ∀ g ∈ S, ∀ v ∈ V, g * v * g⁻¹ ∈ V) (hc : ∀ a ∈ S, ∀ b ∈ S, (a * b)⁻¹ * (b * a) ∈ V)
    (𝒴 : ContinuousPadicComplexHoms p V →ₗ[ℂ_[p]] ℂ_[p]) (hI : ∀ g ∈ S, isConjInvariantFunctionalAtEveryPrime V 𝒴 g) {C : ℝ}
    (hb : ∀ m : ContinuousPadicComplexHoms p V, (∀ v, ‖(m : V → ℂ_[p]) v‖ ≤ 1) → ‖𝒴 m‖ ≤ C) {l : X.F → ℤ_[p]} (hl : IsHom p S l) :
    ∃ n : ℕ, (∀ g ∈ S, g ^ n ∈ V) ∧ ∀ φ : ContinuousPadicComplexHoms p V, (∀ v : V, (φ : V → ℂ_[p]) v = GaussFieldAbelConverse.zc p (l v)) →
      ‖𝒴 φ‖ ≤ ‖(n : ℂ_[p])‖ * C := by
  classical
  have hS : IsOpen (S : Set X.F) := Subgroup.isOpen_mono hVS hV
  have hG := X.hyp.1
  haveI : CompactSpace S := isCompact_iff_compactSpace.1 (S.isClosed_of_isOpen hS).isCompact
  obtain ⟨h, a, ha⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierFreeProP_holds p X.F hG.2.2.1 hG.2.2.2.1 S hS
  let W : Subgroup S := V.subgroupOf S
  haveI : W.Normal := ⟨fun v hv g => hn g g.2 v hv⟩
  have hW : IsOpen (W : Set S) := hV.preimage continuous_subtype_val
  have hW' : IsOpen (W.subgroupOf ⊤ : Set (⊤ : Subgroup S)) := hW.preimage continuous_subtype_val
  haveI : CompactSpace (⊤ : Subgroup S) := isCompact_iff_compactSpace.1 isCompact_univ
  haveI : Finite ((⊤ : Subgroup S) ⧸ W.subgroupOf ⊤) := Subgroup.quotient_finite_of_isOpen _ hW'
  haveI := Fintype.ofFinite ((⊤ : Subgroup S) ⧸ W.subgroupOf ⊤)
  obtain ⟨m, hm, hm1, hs⟩ := finiteCentre_m (p := p) (F := S) (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.proP_subgroup_of_isOpen p hG.2.2.1 hS)
    ⟨h, _, AbsoluteGrothendieck.DeterminantFactorization.Hi.hi_top ha⟩ W ⊤ hW (fun a b => hc a a.2 b b.2) le_top (fun g => l g)
    ⟨hl.1.domRestrict.continuousOn, fun x _ y _ => hl.2 x x.2 y y.2⟩
  let m' : ContinuousPadicComplexHoms p V := ⟨fun v => m ⟨⟨v, hVS v.2⟩, v.2⟩,
    hm.1.comp ((continuous_subtype_val.subtype_mk _).subtype_mk _), fun u v => hm.2 ⟨⟨u, hVS u.2⟩, u.2⟩ ⟨⟨v, hVS v.2⟩, v.2⟩⟩
  refine ⟨W.index, fun g hg => W.pow_index_mem ⟨g, hg⟩, fun φ hφ => ?_⟩
  have e : φ = ∑ i : (⊤ : Subgroup S) ⧸ W.subgroupOf ⊤, conjugateHomAtEveryPrime ((i.out : S) : X.F) (hn _ (i.out : S).2) m' := by
    refine Subtype.ext (funext fun v => ?_)
    rw [hφ, Submodule.coe_sum, Finset.sum_apply]
    exact hs ⟨⟨v, hVS v.2⟩, v.2⟩
  rw [e, map_sum]
  simp only [finiteCentre_Inv_cj_atEveryPrime (hI _ (Subtype.prop _))]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, norm_mul, ← Nat.card_eq_fintype_card,
    show Nat.card ((⊤ : Subgroup S) ⧸ W.subgroupOf ⊤) = W.index from W.relIndex_top_right]
  exact mul_le_mul_of_nonneg_left (hb m' fun v => hm1 _) (norm_nonneg _)

end

end AbsoluteGrothendieck.LevelTower.Fi
