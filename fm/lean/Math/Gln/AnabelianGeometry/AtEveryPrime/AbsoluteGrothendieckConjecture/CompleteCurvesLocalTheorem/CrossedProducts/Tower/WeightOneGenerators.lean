import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Tower.WeightOneGenerators
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Steps.DetectingSubgroup


section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.T2
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime}

theorem form_abelianization_mem_weightSpace_atEveryPrime {M : L0.ModAtEveryPrime X} (z : PtAtEveryPrime M) (hz : (ClosedSurfaceGroupGalois.L0.PtAtEveryPrime.AlgAtEveryPrime z) A) (j : Fin (M.d + 1)) :
    (fun v => form (z.c j) (M.ab v)) ∈ WeightOneHoms₂AtEveryPrime A M.V := by
  obtain ⟨U, hU, h⟩ := hz
  refine ⟨continuousOn_finsetSum _ fun i _ => ((SenOperatorRankOne.Stmt.rankOneBaseCp p).ι_cont.comp_continuousOn
    (Dc.isHom_ab_coord₇_atEveryPrime M i).1).mul continuousOn_const, fun v hv v' hv' => ?_, U, hU, fun u hu v hv =>
    ⟨(h u hu v hv).1, (h u hu v hv).2 j⟩⟩
  simp only [Nl.ab_mul_of_mem₄_atEveryPrime M hv hv', form, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem t2_mono_atEveryPrime (hI : InAtEveryPrime p) (T : PreAtEveryPrime A) {V V' : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    (hV' : IsOpen (V' : Set X.F)) (h : V' ≤ V) : T.FormRatioField₂ V ≤ T.FormRatioField₂ V' := by
  haveI := (hI.gal X A T.toPre0AtEveryPrime V hV).1
  have : T.Frm V ⊆ T.Frm V' := fun g ⟨w, hw, hg⟩ =>
    ⟨w, (((hI.om X A T V hV).1 w hw).2 g hg).2.2.1 V' hV' h⟩
  exact IntermediateField.adjoin.mono _ _ _ fun z ⟨g, hg, g', hg', e⟩ => ⟨g, this hg, g', this hg', e⟩

theorem t2_gen_atEveryPrime (hI : InAtEveryPrime p) (hyy : LimitPointPropertiesAtEveryPrime p) (hqw : TowerStabiliserGroupAtEveryPrime p) (hG : G0AtEveryPrime X) (Φ : FamAtEveryPrime A) (a : Φ.J 0) (T : PreAtEveryPrime A)
    (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0) (q : (Φ.z 0).G.De → X.F) (hT : Φ.IsGeneratedByEquivariantFamily T.toPre0AtEveryPrime f)
    (hτ : Φ.CrossedMapsGeneratorsToChain a T.toPre0AtEveryPrime f τ) (hq : Φ.IsCrossedDecompositionLift T.toPre0AtEveryPrime τ q) (hP : PPAtEveryPrime Φ a T.toPre0AtEveryPrime f τ q) (l : ℕ) :
    ∃ g : Φ.J l → T.KK, (∀ j, T.IsFormOfHom₂ (Φ.V l) (fun v => form ((Φ.z l).c j) ((Φ.M l).ab v)) (g j)) ∧
      g (Φ.ι0 l a) ≠ 0 ∧ ∀ j, f l j = g j / g (Φ.ι0 l a) := by
    have hop : ∀ l, IsOpen (Φ.V l : Set X.F) := fun l => (exists_pair_foxDerivationMatrix₂_atEveryPrime (Φ.M l)).1
    haveI := (hI.gal X A T.toPre0AtEveryPrime _ (hop l)).1
    have halg : isAlgebraicOverSubfield (Φ.z 0).G.FF (τ T.x) := by
      obtain ⟨j, hj⟩ := hT.2.2.2.1
      have h1 := ((hyy X A hG Φ a 0).2 _ (hτ.2.2 0).1).2.2.2.2.2.1 j
      change isAlgebraicOverSubfield _ (τ T.toPre0AtEveryPrime.x)
      rw [hj]
      exact h1
    obtain ⟨L, x0, F, hL, D, hx, hD, -⟩ := hI.finL _ (Φ.z 0).G {τ T.x} fun s hs => Finset.mem_singleton.1 hs ▸ halg
    obtain ⟨W, h1, ⟨S, h2, h3⟩, -⟩ := (hqw X A hG Φ a T.toPre0AtEveryPrime f τ hT hτ).2.2.1 q hq l
    obtain ⟨-, u, hu, hP⟩ := hP
    have hex : ∀ j, ∃ g, T.IsFormOfHom₂ (Φ.V l) (fun v => form ((Φ.z l).c j) ((Φ.M l).ab v)) g ∧
        τ g * D a (τ T.x) = - Φ.CrossedLevelZeroEtaCoordinate u a a * τ (f l j) * (Φ.z 0).G.θ a := by
      intro j
      have hw := form_abelianization_mem_weightSpace_atEveryPrime (Φ.z l) (Φ.alg l) j
      obtain ⟨⟨g, hg, -⟩, h4⟩ := (hI.om X A T _ (hop l)).1 _ hw
      refine ⟨g, hg, ?_⟩
      have h5 := ((h4 g hg).1 _ ((Φ.z l).c j) (Φ.M l).ab (Dc.isHom_ab_coord₇_atEveryPrime _) (fun _ _ => rfl) _ (Φ.z 0).G τ q L x0 F hL D
        hτ.1 hτ.2.1 (hx _ (Finset.mem_singleton_self _)) hD ⟨S, h2, fun σ hσ => by
          have h6 := (h1 σ).1 (h3 σ hσ)
          exact ⟨⟨h6.1.1, h6.2⟩, h6.1.2⟩⟩).2 a
      rw [(hP l).1 j a] at h5
      simpa using h5.symm
    choose g hg e using hex
    have e' := e (Φ.ι0 l a)
    have h1' : τ (f l (Φ.ι0 l a)) = 1 := (hτ.2.2 l).1.1
    rw [h1', mul_one] at e'
    have hne : τ (g (Φ.ι0 l a)) * D a (τ T.x) ≠ 0 := e' ▸ mul_ne_zero (neg_ne_zero.2 hu) (t2_theta _ a)
    refine ⟨g, hg, fun h => left_ne_zero_of_mul hne (by rw [h, map_zero]), fun j => τ.injective ?_⟩
    rw [map_div₀, eq_div_iff (left_ne_zero_of_mul hne)]
    apply mul_right_cancel₀ (right_ne_zero_of_mul hne)
    rw [mul_assoc, e j, e']
    ring

theorem t2_T2_atEveryPrime (hI : InAtEveryPrime p) (hyy : LimitPointPropertiesAtEveryPrime p) (hqw : TowerStabiliserGroupAtEveryPrime p) : TowerFieldIsUnionOfCurveFieldsAtEveryPrime p := by
  intro X A hG Φ a T f τ q hT hτ hq hP
  have hop : ∀ l, IsOpen (Φ.V l : Set X.F) := fun l => (exists_pair_foxDerivationMatrix₂_atEveryPrime (Φ.M l)).1
  have hgen : ∀ l j, f l j ∈ T.FormRatioField₂ (Φ.V l) := fun l j => by
    obtain ⟨g, h1, -, h2⟩ := t2_gen_atEveryPrime hI hyy hqw hG Φ a T f τ q hT hτ hq hP l
    exact IntermediateField.subset_adjoin _ _ ⟨g j, ⟨_, form_abelianization_mem_weightSpace_atEveryPrime (Φ.z l) (Φ.alg l) j, h1 j⟩, _,
      ⟨_, form_abelianization_mem_weightSpace_atEveryPrime (Φ.z l) (Φ.alg l) _, h1 _⟩, h2 j⟩
  have hle : ∀ l m, l ≤ m → T.FormRatioField₂ (Φ.V l) ≤ T.FormRatioField₂ (Φ.V m) := fun l m h => t2_mono_atEveryPrime hI T (hop l) (hop m) (by
    induction h with
    | refl => exact le_rfl
    | step _ ih => exact (Nl.scale_subgroup_succ_le_atEveryPrime _ _).trans ih)
  intro z
  have hz : z ∈ IntermediateField.adjoin (Qb p) {u : T.KK | ∃ l j, u = f l j} := hT.1 ▸ IntermediateField.mem_top
  suffices h : ∃ l, z ∈ T.FormRatioField₂ (Φ.V l) from let ⟨l, h⟩ := h; ⟨_, hop l, h⟩
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨l, j, rfl⟩ := hx
    exact ⟨l, hgen l j⟩
  | algebraMap x => exact ⟨0, IntermediateField.algebraMap_mem _ x⟩
  | add x y _ _ hx hy =>
    obtain ⟨l, hx⟩ := hx
    obtain ⟨m, hy⟩ := hy
    exact ⟨max l m, add_mem (hle _ _ (le_max_left _ _) hx) (hle _ _ (le_max_right _ _) hy)⟩
  | inv x _ hx =>
    obtain ⟨l, hx⟩ := hx
    exact ⟨l, inv_mem hx⟩
  | mul x y _ _ hx hy =>
    obtain ⟨l, hx⟩ := hx
    obtain ⟨m, hy⟩ := hy
    exact ⟨max l m, mul_mem (hle _ _ (le_max_left _ _) hx) (hle _ _ (le_max_right _ _) hy)⟩

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.T2

end
