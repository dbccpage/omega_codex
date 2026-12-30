import Gln.ArtinConjecture.GaloisFields.TraceFormula.UnipotentFibration.SectionCoordinates
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
open NumberField Matrix MeasureTheory
open scoped Classical Pointwise ENNReal
noncomputable section
namespace ArtinGaloisProofs.UnipotentBlockFibration
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs ArtinGaloisProofs.DiagonalConjugationMeasure
open ArtinGalois.AutomorphicHeckeAnalysis.IdentityOrbitIntegral ArtinGalois.AutomorphicHeckeAnalysis.UnfoldingTilingPieces

variable {k : Fld} [NumberField k] [IsCMField k] {N r : ℕ}

theorem am_closed (g : GlobalChoices k) : IsClosed (AntiInvariantAdeles g.c : Set (RamanujanSelberg.Ad k)) := by
  have e : (AntiInvariantAdeles g.c : Set (RamanujanSelberg.Ad k)) = {x | g.c x = -x} := by
    refine Set.Subset.antisymm (fun x hx => ?_) AddSubgroup.subset_closure
    induction hx using AddSubgroup.closure_induction with
    | mem x hx => exact hx
    | zero => simp
    | add a b _ _ ha hb =>
      simp only [Set.mem_setOf_eq] at ha hb ⊢
      rw [map_add, ha, hb, neg_add]
    | neg a _ ha =>
      simp only [Set.mem_setOf_eq] at ha ⊢
      rw [map_neg, ha]
  rw [e]
  exact isClosed_eq g.hc.1 continuous_neg

theorem sigmaFinite_minusMeasure (g : GlobalChoices k) : SigmaFinite g.μm := by
  haveI : LocallyCompactSpace (AntiInvariantAdeles g.c) := (am_closed g).locallyCompactSpace
  haveI : SecondCountableTopology (AntiInvariantAdeles g.c) := TopologicalSpace.Subtype.secondCountableTopology _
  haveI : SigmaCompactSpace (AntiInvariantAdeles g.c) := sigmaCompactSpace_of_locallyCompact_secondCountable
  haveI : BorelSpace (AntiInvariantAdeles g.c) := Subtype.borelSpace _
  haveI := g.hμm.1
  infer_instance

def FmE (g : GlobalChoices k) (N r : ℕ) :
    SectionCoordinates₂ g (N - 2 * r) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k) ≃ᵐ (QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k) where
  toFun := ReindexedSectionCoords g N r
  invFun y := ((fun q => y.1 (sg N r q), fun p => ((isEmpty_YF_zero _).false p).elim), y.2)
  left_inv y := by
    obtain ⟨⟨b1, be⟩, z⟩ := y
    refine Prod.ext (Prod.ext (funext fun q => ?_) (funext fun p => ((isEmpty_YF_zero _).false p).elim)) rfl
    show b1 ((sg N r).symm (sg N r q)) = b1 q
    rw [Equiv.symm_apply_apply]
  right_inv y := by
    obtain ⟨b1, z⟩ := y
    refine Prod.ext (funext fun p => ?_) rfl
    show b1 (sg N r ((sg N r).symm p)) = b1 p
    rw [Equiv.apply_symm_apply]
  measurable_toFun := (measurable_pi_iff.2 fun p => (measurable_pi_apply _).comp measurable_fst.fst).prodMk measurable_snd
  measurable_invFun := ((measurable_pi_iff.2 fun q => (measurable_pi_apply _).comp measurable_fst).prodMk
    (measurable_pi_iff.2 fun p => ((isEmpty_YF_zero _).false p).elim)).prodMk measurable_snd

theorem sectionEquiv_apply_eq_reindexedSectionCoords (g : GlobalChoices k) (y : SectionCoordinates₂ g (N - 2 * r) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) : FmE g N r y = ReindexedSectionCoords g N r y := rfl

theorem measurePreserving_sectionEquiv (g : GlobalChoices k) :
    MeasurePreserving (FmE g N r) ((μY g (N - 2 * r) 0).prod (Measure.pi fun _ : QL.OffBlockIndex N r => g.μ)) (bM g N r) := by
  haveI := sigmaFinite_minusMeasure g
  haveI := g.hμ.1
  haveI : SigmaFinite g.μ := inferInstance
  haveI := isEmpty_YF_zero (N - 2 * r)
  have h1 : MeasurePreserving (Prod.fst : SectionCoordinates₂ g (N - 2 * r) → (QL.InertMiddleCoordinates (N - 2 * r) 0 → AntiInvariantAdeles g.c))
      (μY g (N - 2 * r) 0) (Measure.pi fun _ => g.μm) := by
    refine ⟨measurable_fst, ?_⟩
    simp only [μY]
    rw [Measure.map_fst_prod, Measure.pi_univ]
    simp
  have h2 := measurePreserving_piCongrLeft (fun _ : QL.InertMiddleCoordinates N r => g.μm) (sg N r)
  have hf : ⇑(FmE g N r) = Prod.map (⇑(MeasurableEquiv.piCongrLeft (fun _ => AntiInvariantAdeles g.c) (sg N r)) ∘ Prod.fst) id := by
    funext y
    obtain ⟨⟨b1, be⟩, z⟩ := y
    refine Prod.ext (funext fun p => ?_) rfl
    obtain ⟨q, rfl⟩ := (sg N r).surjective p
    show b1 ((sg N r).symm (sg N r q)) = (MeasurableEquiv.piCongrLeft (fun _ => AntiInvariantAdeles g.c) (sg N r)) b1 (sg N r q)
    rw [Equiv.symm_apply_apply, MeasurableEquiv.coe_piCongrLeft]
    exact (Equiv.piCongrLeft_apply_apply (P := fun _ => AntiInvariantAdeles g.c) (sg N r) b1 q).symm
  haveI : SigmaFinite (μY g (N - 2 * r) 0) := by unfold μY; infer_instance
  rw [hf]
  exact (h2.comp h1).prod (MeasurePreserving.id _)

def W (g : GlobalChoices k) (N r : ℕ) (w : MiddleBlockStabiliser k N r) : (FixedRationalUnipotent g (N - 2 * r)).subgroupOf (FixedAdelicUnipotent g (N - 2 * r)) :=
  ⟨⟨wb N r w.1, mem_unipotentSubgroup_of_mem_rational g (wb_mem_UF g w.2)⟩, Subgroup.mem_subgroupOf.2 (wb_mem_UF g w.2)⟩

theorem W_surj (g : GlobalChoices k) : Function.Surjective (W g N r) := by
  intro γ
  obtain ⟨w, hw, h⟩ := exists_wb_eq_of_mem_UF g (Subgroup.mem_subgroupOf.1 γ.2)
  exact ⟨⟨w, hw⟩, Subtype.ext (Subtype.ext h)⟩

theorem W_inj (g : GlobalChoices k) : Function.Injective (W g N r) := fun w w' h =>
  Subtype.ext (stabiliserBlock_inj w.2 w'.2 (congrArg (fun γ : (FixedRationalUnipotent g (N - 2 * r)).subgroupOf (FixedAdelicUnipotent g (N - 2 * r)) => γ.1.1) h))

theorem countable_rationalUnipotent_subgroupOf (g : GlobalChoices k) : Countable ((FixedRationalUnipotent g (N - 2 * r)).subgroupOf (FixedAdelicUnipotent g (N - 2 * r))) := by
  haveI := countable_k (k := k)
  haveI : Countable (Matrix (Fin N) (Fin N) k) := inferInstanceAs (Countable (Fin N → Fin N → k))
  exact (W_surj (N := N) (r := r) g).countable

def StabiliserFundamentalDomain (g : GlobalChoices k) (N r : ℕ) (e : FixedAdelicUnipotent g (N - 2 * r) × SectionCoordinates₂ g (N - 2 * r) ≃ᵐ AdelicUpperUnipotent k (N - 2 * r))
    (Dm : Set (FixedAdelicUnipotent g (N - 2 * r))) : Set (RamanujanSelberg.G k N) :=
  {y | ∃ c, y = yfull N r c ∧ (FibrationProductCoordinates g N r e c).1.1 ∈ Dm}

theorem mem_E (g : GlobalChoices k) (e : FixedAdelicUnipotent g (N - 2 * r) × SectionCoordinates₂ g (N - 2 * r) ≃ᵐ AdelicUpperUnipotent k (N - 2 * r)) (Dm : Set (FixedAdelicUnipotent g (N - 2 * r)))
    (c : YCo k N r) : yfull N r c ∈ StabiliserFundamentalDomain g N r e Dm ↔ (FibrationProductCoordinates g N r e c).1.1 ∈ Dm :=
  ⟨fun ⟨c', h, h'⟩ => by rw [yfull_inj h]; exact h', fun h => ⟨c, rfl, h⟩⟩

theorem mul_mem_stabiliserFundamentalDomain_iff (g : GlobalChoices k) (e : FixedAdelicUnipotent g (N - 2 * r) × SectionCoordinates₂ g (N - 2 * r) ≃ᵐ AdelicUpperUnipotent k (N - 2 * r))
    (he : IsCoord g (N - 2 * r) e) (Dm : Set (FixedAdelicUnipotent g (N - 2 * r))) (w : MiddleBlockStabiliser k N r) (c : YCo k N r) :
    gQ w.1 * yfull N r c ∈ StabiliserFundamentalDomain g N r e Dm ↔ W g N r w • (FibrationProductCoordinates g N r e c).1.1 ∈ Dm := by
  have h : gQ w.1 * yfull N r c =
      yfull N r ((FibrationProductCoordinates g N r e).symm ((W g N r w • (FibrationProductCoordinates g N r e c).1.1, (FibrationProductCoordinates g N r e c).1.2), (FibrationProductCoordinates g N r e c).2)) := by
    rw [id_main g e he, yfull_fibrationProductCoordinates g e he c, rationalPoint_eq_middleInclusion_stabiliserBlock w.2, ← mul_assoc, ← iG_map_mul]
    rfl
  rw [h, mem_E, MeasurableEquiv.apply_symm_apply]

theorem tile (g : GlobalChoices k) (e : FixedAdelicUnipotent g (N - 2 * r) × SectionCoordinates₂ g (N - 2 * r) ≃ᵐ AdelicUpperUnipotent k (N - 2 * r))
    (he : IsCoord g (N - 2 * r) e) (Dm : Set (FixedAdelicUnipotent g (N - 2 * r))) (c : YCo k N r)
    (hu : ∃! γ : (FixedRationalUnipotent g (N - 2 * r)).subgroupOf (FixedAdelicUnipotent g (N - 2 * r)), γ • (FibrationProductCoordinates g N r e c).1.1 ∈ Dm) :
    ∑' w : MiddleBlockStabiliser k N r, (StabiliserFundamentalDomain g N r e Dm).indicator (fun _ => (1 : ℝ≥0∞)) (gQ w.1 * yfull N r c) = 1 := by
  obtain ⟨γ0, hγ0, huniq⟩ := hu
  obtain ⟨w0, hW0⟩ := W_surj (N := N) (r := r) g γ0
  have key : ∀ w : MiddleBlockStabiliser k N r, (StabiliserFundamentalDomain g N r e Dm).indicator (fun _ => (1 : ℝ≥0∞)) (gQ w.1 * yfull N r c) =
      if W g N r w • (FibrationProductCoordinates g N r e c).1.1 ∈ Dm then 1 else 0 := fun w => by
    rw [Set.indicator_apply]
    simp only [mul_mem_stabiliserFundamentalDomain_iff g e he Dm w c]
  rw [tsum_eq_single w0]
  · rw [key, hW0, if_pos hγ0]
  · intro w hw
    rw [key, if_neg]
    intro hm
    exact hw (W_inj g ((huniq _ hm).trans hW0.symm))

end ArtinGaloisProofs.UnipotentBlockFibration
