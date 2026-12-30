import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.PuncturedCurves.TripodFreeFactor.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.PuncturedCurves.CoordinateAllLevels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GoodReduction.Directions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Reduction.Transport
import Mathlib.FieldTheory.Galois.Profinite

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.NodalCurveReduction ProPGrothendieck.CurveFamilyReduction ProPGrothendieck.SurfaceActionWeightCriterion
section
variable {K Ω : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field Ω] [Algebra K Ω]
theorem inertial_of_preserves_place {M : CoordinatisedFunctionField K} (i : M.F →ₐ[K] Ω) (hI : (i : M.F →+* Ω).IsIntegral) {V : ValuationSubring Ω} (t : V ≠ ⊤) (c : ∀ a, algebraMap K Ω a ∈ V)
    (γ : Ω ≃ₐ[K] Ω) (h : ∀ z, γ z ∈ V ↔ z ∈ V) : Ine γ V := by
  intro z hz
  let P : M.FunctionFieldPlace := ⟨V.comap (i : M.F →+* Ω), fun a => show i _ ∈ V by rw [i.commutes]; exact c a, fun e => t (top_unique fun y _ =>
    mem_of_isIntegral_of_range_le hI (fun f => (e.ge (ValuationSubring.mem_top f) : f ∈ V.comap (i : M.F →+* Ω))) y)⟩
  obtain ⟨s, hs⟩ := exists_residue_allPlacesRational V
  obtain ⟨φ, hK, hφ⟩ := exists_integral_residueField_hom (isResidueMap_place_ev P) hs (fun _ => Iff.rfl) hI
  obtain ⟨a, ha⟩ := (IsAlgClosed.ringHom_bijective_of_isIntegral φ hK).2 (s z)
  have e : V.valuation (z - algebraMap K Ω a) < 1 := by
    have := hφ _ (P.2.1 a)
    rw [place_ev_const, RingHom.coe_coe, i.commutes] at this
    rw [← hs.eq_iff hz (c a), ← ha, this]
  have e' := (valuation_ringEquiv_lt_one_iff₂ γ.toRingEquiv h _).2 e
  change V.valuation (γ _) < 1 at e'
  rw [map_sub, γ.commutes] at e'
  simpa using V.valuation.map_sub_lt e' e
structure finiteNormalLevel (x : Ω) (U : Subgroup (Ω ≃ₐ[K] Ω)) (M : CoordinatisedFunctionField K) (i : M.F →ₐ[K] Ω) : Prop where
  hx : i M.x = x
  int : (i : M.F →+* Ω).IsIntegral
  fix : ∀ f, (∀ γ ∈ U, γ f = f) → ∃ g, i g = f
  cj : ∀ V V' : ValuationSubring Ω, (∀ f, i f ∈ V' ↔ i f ∈ V) → ∃ u ∈ U, ∀ z, u z ∈ V' ↔ z ∈ V
  res : ∀ γ : Ω ≃ₐ[K] Ω, γ x = x → ∃ θ : M.F ≃+* M.F, LiesOverFixingCoordinate (.refl K) θ ∧ ∀ f, i (θ f) = γ (i f)
theorem exists_finiteNormalLevel_et [IsAlgClosed Ω] {x : Ω} (B : Finset K) (U : Subgroup (Ω ≃ₐ[K] Ω)) (ht : Transcendental K x) [Algebra.IsAlgebraic K⟮x⟯ Ω]
    (hA : ∃ A : Finset Ω, ∀ γ : Ω ≃ₐ[K] Ω, γ x = x → (∀ a ∈ A, γ a = a) → γ ∈ U)
    (hU : ∀ P : ValuationSubring Ω, P ≠ ⊤ → (∀ a, algebraMap K Ω a ∈ P) → (∀ b ∈ B, P.valuation (x - algebraMap K Ω b) = 1) → ∀ γ : Ω ≃ₐ[K] Ω, γ x = x → Ine γ P → γ ∈ U) :
    ∃ (M : CoordinatisedFunctionField K) (i : M.F →ₐ[K] Ω), finiteNormalLevel x U M i ∧ M.IsEtaleOutside B := by
  obtain ⟨_, _, _, -, hy, -⟩ := u1_set ht (.refl K)
  obtain ⟨A, hA⟩ := hA
  have := (isGalois_and_compactSpace_of_isAlgClosed (RatFunc K) Ω).1
  have gl : ∀ γ : Ω ≃ₐ[RatFunc K] Ω, γ x = x := fun γ => hy ▸ γ.commutes _
  let r : (Ω ≃ₐ[RatFunc K] Ω) →* (Ω ≃ₐ[K] Ω) := ⟨⟨fun γ => γ.restrictScalars K, rfl⟩, fun _ _ => rfl⟩
  have fd : FiniteDimensional (RatFunc K) (adjoin (RatFunc K) (A : Set Ω)) := finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  let H : OpenSubgroup (Ω ≃ₐ[RatFunc K] Ω) := ⟨U.comap r, Subgroup.isOpen_mono (H₁ := (adjoin (RatFunc K) (A : Set Ω)).fixingSubgroup) (fun γ h => hA _ (gl γ) fun a m => h ⟨a, subset_adjoin _ _ m⟩) (fixingSubgroup_isOpen (adjoin (RatFunc K) (A : Set Ω)))⟩
  have := H.toSubgroup.quotient_finite_of_isOpen H.isOpen
  have : H.toSubgroup.FiniteIndex := H.finiteIndex_of_finite_quotient
  have hc := H.normalCore_isClosed H.isClosed
  have e := InfiniteGalois.fixingSubgroup_fixedField ⟨H.normalCore, hc⟩
  obtain ⟨N, hN⟩ : ∃ N : IntermediateField (RatFunc K) Ω, N.fixingSubgroup = H.normalCore := ⟨_, e⟩
  have fN : FiniteDimensional (RatFunc K) N := (InfiniteGalois.isOpen_iff_finite N).1 (by rw [hN]; exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ hc)
  have ga : IsGalois (RatFunc K) N := (InfiniteGalois.normal_iff_isGalois N).1 (by rw [hN]; infer_instance)
  let M : CoordinatisedFunctionField K := ⟨N⟩
  have : IsGalois (RatFunc K) M.F := ga
  let i : M.F →ₐ[K] Ω := N.val.restrictScalars K
  have gN : IsGalois N Ω := IsGalois.tower_top_of_isGalois (RatFunc K) N Ω
  have hI : (i : M.F →+* Ω).IsIntegral := fun z => (Algebra.IsIntegral.isIntegral (R := N) z :)
  have le : ∀ γ ∈ N.fixingSubgroup, r γ ∈ U := fun γ h => H.normalCore_le (hN ▸ h)
  have cj : ∀ V V' : ValuationSubring Ω, (∀ f, i f ∈ V' ↔ i f ∈ V) → ∃ u ∈ N.fixingSubgroup, ∀ z, u z ∈ V' ↔ z ∈ V := fun V V' h => by
    obtain ⟨g, hg⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := N) V V' (SetLike.ext fun f => (h f).symm)
    exact ⟨g.restrictScalars _, fun f => g.commutes f, hg⟩
  refine ⟨M, i, ⟨hy, hI, fun f h => ⟨⟨f, ?_⟩, rfl⟩, fun V V' h => ?_, fun γ h => ?_⟩, fun P o => u1_et M P fun γ e => ?_⟩
  · rw [← InfiniteGalois.fixedField_fixingSubgroup N]
    exact fun γ => h _ (le _ γ.2)
  · obtain ⟨u, m, hu⟩ := cj V V' h
    exact ⟨r u, le u m, hu⟩
  · obtain ⟨g, hg⟩ := u1_lin hy γ.toRingEquiv γ.commutes h
    refine ⟨(g.restrictNormal N).toRingEquiv, ⟨((g.restrictNormal N).restrictScalars K).commutes, (g.restrictNormal N).commutes _⟩, fun f => ?_⟩
    exact (g.restrictNormal_commutes N f).trans (hg _)
  · obtain ⟨W, w⟩ := exists_valuationSubring_prolongation (i : M.F →+* Ω) P.1
    have l : ∀ f : N, γ.liftNormal Ω f.1 = (γ f).1 := γ.liftNormal_commutes Ω
    obtain ⟨u, m, hu⟩ := cj W (W.comap (γ.liftNormal Ω : Ω →+* Ω)) fun f =>
      (iff_of_eq (congrArg (· ∈ W) (l f))).trans ((w _).trans ((e f).trans (w f).symm))
    have k : γ.liftNormal Ω * u ∈ N.fixingSubgroup := by
      rw [hN]
      intro g
      have a : ∀ z, g z ∈ W.comap (g.symm : Ω →+* Ω) ↔ z ∈ W := fun z => by simp
      have t : W.comap (g.symm : Ω →+* Ω) ≠ ⊤ := fun e => P.2.2 (top_unique fun f _ => (w f).1 ((a _).1 (e.ge (ValuationSubring.mem_top _))))
      have c : ∀ b, algebraMap K Ω b ∈ W.comap (g.symm : Ω →+* Ω) := fun b => by
        rw [← (r g).commutes]; exact (a _).2 (i.commutes b ▸ (w _).2 (P.2.1 b))
      refine hU _ t c (fun b hb => ?_) _ (gl _) (inertial_of_preserves_place i hI t c _ fun z => (a _).trans (hu _))
      have := valuation_ringEquiv_eq_one g.toRingEquiv a _ ((valuation_map_eq_one_iff w (M.x - M.κ b)).2 (valuation_eq_one_of_ev_ne_zero P (by
        rw [place_ev_sub₂ P o.1 (P.2.1 b), place_ev_const, sub_ne_zero]
        exact fun e => o.2 (e ▸ hb))))
      change ValuationSubring.valuation _ (r g (i _)) = 1 at this
      rwa [map_sub, map_sub, i.commutes, (r g).commutes, show r g (i M.x) = x from (congrArg g hy).trans (gl g)] at this
    exact AlgEquiv.ext fun f => Subtype.ext ((l f).symm.trans ((congrArg _ (m f).symm).trans (k f)))
end
end ProPGrothendieck.HyperbolicCurves
