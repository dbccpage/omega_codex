import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.Skeleta.CurveOverLine
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.SurfaceGroupStructure.CanonicalGeneratorsModels
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.CoversOfLine.OpenSubgroupOfLine
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFieldTheorems

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Curve
open Function MulAction Pointwise IntermediateField Layers.Places AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (gen)
open AbsoluteGrothendieck.CurveSurfaceGroup (IsBranchLocusOverLine)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)

theorem smul_eq_self_iff {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (s : Gal(Ω/K))
    (V : ValuationSubring Ω) : s • V = V ↔ ∀ z, z ∈ V ↔ s z ∈ V := by
  rw [SetLike.ext_iff, s.surjective.forall]
  simp [mem_smul_iff]

theorem isClosed_stabilizer (K : Type) {Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    [Algebra.IsAlgebraic K Ω] (V : ValuationSubring Ω) :
    IsClosed (stabilizer Gal(Ω/K) V : Set Gal(Ω/K)) := by
  convert isClosed_setOf_forall_apply (F := K) fun y z => y ∈ V ↔ z ∈ V using 1
  exact Set.ext fun s => smul_eq_self_iff s V

theorem smul_eq_smul {K K' Ω : Type} [Field K] [Field K'] [Field Ω] [Algebra K Ω] [Algebra K' Ω]
    {s : Gal(Ω/K)} {s' : Gal(Ω/K')} (h : ∀ z, s z = s' z) (V : ValuationSubring Ω) : s • V = s' • V := by
  ext z
  simp [ValuationSubring.mem_smul_pointwise_iff_exists, h]

variable (k M : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra k M]
  [A : Algebra (RatFunc k) M] [finite : FiniteDimensional (RatFunc k) M]
  [tower : IsScalarTower k (RatFunc k) M]

theorem exists_small_degree : ∃ t : M, Transcendental k t ∧ Module.finrank k⟮t⟯ M ≤ gen k M + 1 := by
  have := FunctionFieldAdelesRiemannRoch.infinite_places (k := k) (F := M)
  obtain ⟨P⟩ : Nonempty (Res.Place k M) := inferInstance
  let D : FunctionFieldAdelesRiemannRoch.Dv k M := .single P (gen k M + 1)
  obtain ⟨t, htD, ht⟩ : ∃ t ∈ FunctionFieldAdelesRiemannRoch.LL D, Transcendental k t := by
    by_contra! h
    have le : Submodule.span k (FunctionFieldAdelesRiemannRoch.LL D) ≤ k ∙ (1 : M) := Submodule.span_le.2 fun t ht => by
      obtain ⟨c, rfl⟩ := (Weights.CurvePlace.isAlgebraic_iff_mem_range k k).1 (not_not.1 (h t ht))
      exact Submodule.mem_span_singleton.2 ⟨c, (Algebra.algebraMap_eq_smul_one c).symm⟩
    have dim : FunctionFieldAdelesRiemannRoch.dm k (FunctionFieldAdelesRiemannRoch.LL D) ≤ 1 :=
      (Submodule.finrank_mono le).trans (finrank_span_singleton one_ne_zero).le
    have roch := (FunctionFieldAdelesRiemannRoch.rr D).2.2.1
    rw [FunctionFieldAdelesRiemannRoch.deg_single] at roch
    omega
  have poles := htD.resolve_left fun e => ht (e ▸ isAlgebraic_zero)
  have degree := (FunctionFieldAdelesRiemannRoch.poleDivisorDegree_holds₂ t ht).2
  rw [finsum_eq_single _ P fun V hV => by simpa [D, hV.symm] using poles V] at degree
  have := poles P
  rw [Finsupp.single_eq_same] at this
  exact ⟨t, ht, by omega⟩

theorem exists_coordinate {g : ℕ} (hg : gen k M = g) : ∃ (_ : Algebra (RatFunc k) M)
    (_ : FiniteDimensional (RatFunc k) M) (_ : IsScalarTower k (RatFunc k) M),
    gen k M = g ∧ Module.finrank (RatFunc k) M ≤ g + 1 := by
  obtain ⟨t, ht, degree⟩ := exists_small_degree k M
  have := (FunctionFieldAdelesRiemannRoch.poleDivisorDegree_holds₂ t ht).1
  have same := FunctionFieldAdelesRiemannRoch.curveUniqueness_holds₂ k M
  let e := RatFunc.algEquivOfTranscendental t ht
  let i : RatFunc k →ₐ[k] M := k⟮t⟯.val.comp e.toAlgHom
  let A' := i.toRingHom.toAlgebra
  have rank : Module.finrank (RatFunc k) M = Module.finrank k⟮t⟯ M :=
    Algebra.finrank_eq_of_equiv_equiv e.toRingEquiv (.refl M) rfl
  have finite' : FiniteDimensional (RatFunc k) M := .of_finrank_pos (rank ▸ Module.finrank_pos)
  have tower' : IsScalarTower k (RatFunc k) M := .of_algebraMap_eq fun a => (i.commutes a).symm
  have same' := FunctionFieldAdelesRiemannRoch.curveUniqueness_holds₂ k M
  exact ⟨A', finite', tower', ((@same' M _ _ _ A finite _ tower _).1.antisymm (same M).1).trans hg,
    by omega⟩

variable {k M}

theorem exists_infinite_finite (k : Type) [Field k] [CharZero k] [IsAlgClosed k] :
    ∃ v w : Res.Place k (RatFunc k), RatFunc.X ∉ v.1 ∧ RatFunc.X ∈ w.1 := by
  have pole {t : RatFunc k} (ht : Transcendental k t) : ∃ v : Res.Place k (RatFunc k), t ∉ v.1 := by
    by_contra! h
    obtain ⟨c, rfl⟩ := FunctionFieldAdelesRiemannRoch.const_of_regular fun v => (FunctionFieldAdelesRiemannRoch.mem_iff_ord v t).1 (h v)
    exact ht (isAlgebraic_algebraMap c)
  obtain ⟨v, hv⟩ := pole RatFunc.transcendental_X
  obtain ⟨w, hw⟩ := pole (mt IsAlgebraic.inv_iff.1 RatFunc.transcendental_X)
  exact ⟨v, w, hv, (w.1.mem_or_inv_mem _).resolve_right hw⟩

theorem exists_branchPoints (S₀ : Finset (Res.Place k M)) :
    ∃ D₀ : Finset k, ∀ D, D₀ ⊆ D → ∃ S, S₀ ⊆ S ∧ IsBranchLocusOverLine D S := by
  obtain ⟨D₀, S₁, hS, card, mem, unramified, a, ha, h⟩ := CurveSurfaceGroup.exists_isBranchLocusOverLine S₀
  refine ⟨D₀, fun D hD => ?_⟩
  have fin := Res.finite_liesOverInfty_thm.union (D.finite_toSet.biUnion fun a _ =>
    Res.finite_liesOver_thm (F := M) (Polynomial.monic_X_sub_C a) (Polynomial.irreducible_X_sub_C a))
  exact ⟨fin.toFinset, fun v hv => fin.mem_toFinset.2
    (((mem v).1 (hS hv)).imp_right fun ⟨a, ha, h⟩ => Set.mem_biUnion (hD ha) h),
    card.trans (Finset.card_le_card hD), fun v => by simp,
    fun a v ha => unramified a v fun h => ha (hD h), a, hD ha, h⟩

variable {D : Finset k} {S : Finset (Res.Place k M)}

theorem hurwitz {S₀ : Finset (Res.Place k (RatFunc k))} (h₀ : IsBranchLocusOverLine D S₀) (h : IsBranchLocusOverLine D S) :
    (Module.finrank (RatFunc k) M * (S₀.card - 2) : ℤ) = 2 * gen k M + S.card - 2 := by
  have line := CurveSurfaceGroup.riemann_hurwitz_branchLocus_count D S₀ h₀
  rw [Module.finrank_self, (FunctionFieldAdelesRiemannRoch.w63_G0 k (RatFunc k)).2 ⟨_, RatFunc.adjoin_X⟩] at line
  rw [show (S₀.card - 2 : ℤ) = (D.card - 1 : ℕ) by omega, eq_sub_iff_add_eq]
  exact_mod_cast CurveSurfaceGroup.riemann_hurwitz_branchLocus_count D S h

theorem exists_stabilizer_eq {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    {ρ : ClassGroupPTorsion.GaM M →* E} (hρ : Continuous ρ) (hs : Surjective ρ) {ε : ℕ+ → k} (hε : ProfiniteSurfaceGroupLocal.IsCompatiblePrimitiveRootSystem₃ ε)
    {v : Res.Place k M} {γ : ClassGroupPTorsion.GaM M} (hγ : ProfiniteSurfaceGroupLocal.NuA ε v γ) {x : E} (hx : IsConj (ρ γ) x) :
    ∃ V : ValuationSubring (AlgebraicClosure M), V.comap (algebraMap M _) = v.1 ∧
      (stabilizer _ V).map ρ = Cyc x := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  obtain ⟨V, hV, root⟩ := hγ
  obtain ⟨s, rfl⟩ := hs.exists.1 (isConj_iff.1 hx)
  have cyclic : stabilizer _ V = Cyc γ :=
    le_antisymm (fun δ h => ProLQuotientsDensityOne.RestrictionField.qc_gen hε hV root ((smul_eq_self_iff _ _).1 h))
      (ProfiniteSurfaceGroupLocal.Malnormality.procyclic_le_of_isClosed₄ (isClosed_stabilizer M V) ((smul_eq_self_iff _ _).2 hV.2))
  refine ⟨s • V, (comap_smul_eq s V).trans hV.1, ?_⟩
  rw [stabilizer_smul_eq_stabilizer_map_conj, cyclic,
    ProfiniteSurfaceGroupLocal.Malnormality.procyclic_map_of_continuous (MulAut.conj s).toMonoidHom (IsTopologicalGroup.continuous_conj s), ProfiniteSurfaceGroupLocal.Malnormality.procyclic_map_of_continuous ρ hρ]
  simp

variable {Ω : Type} [Field Ω] [Algebra M Ω] [Algebra k Ω] [IsScalarTower k M Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k (RatFunc k) Ω] [IsScalarTower (RatFunc k) M Ω] [IsGalois M Ω] [IsGalois (RatFunc k) Ω]
  [IsAlgClosed Ω] {V : ValuationSubring Ω}

theorem exists_place_under {k : Type} (M : Type) [Field k] [Field M] [Algebra k M] {Ω : Type} [Field Ω]
    [Algebra M Ω] [Algebra k Ω] [IsScalarTower k M Ω] [Algebra.IsAlgebraic M Ω] {V : ValuationSubring Ω}
    (h : IsPlace k V) : ∃ v : Res.Place k M, V.comap (algebraMap M Ω) = v.1 :=
  ⟨⟨_, And.symm ((isPlace_comap M).2 h)⟩, rfl⟩

theorem mem_placesOver (h : IsBranchLocusOverLine D S) {v : Res.Place k M} (hv : V.comap (algebraMap M Ω) = v.1) :
    V ∈ placesOver Ω D ↔ v ∈ S := by
  refine (and_iff_right ((isPlace_comap M).1 (hv ▸ v.2.symm))).trans (.trans (or_congr ?_ ?_) (h.2.1 v).symm)
  · rw [Res.LiesOverInfty, ← not_le, ValuationSubring.valuation_le_one_iff, ← hv,
      ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply, coordinate]
  · simp only [CurveGroupType.Cv.liesOver_X_sub_C_iff_mem_nonunits hv, ValuationSubring.mem_nonunits_iff, coordinate]

theorem represents (h : IsBranchLocusOverLine D S) {K : Type} [Field K] [Algebra K Ω] {i : Gal(Ω/M) →* Gal(Ω/K)}
    (hi : ∀ γ z, i γ z = γ z) {W : Res.Place k M → ValuationSubring Ω}
    (hW : ∀ v, (W v).comap (algebraMap M Ω) = v.1) :
    Represents i.range (fun v : S => W v) (placesOver Ω D) where
  mem v := (mem_placesOver h (hW v)).2 v.2
  exists_smul V hV := by
    obtain ⟨v, hv⟩ := exists_place_under M hV.1
    obtain ⟨γ, e⟩ := exists_smul_eq_of_comap_eq (hW v) hv
    exact ⟨⟨v, (mem_placesOver h hv).1 hV⟩, _, ⟨γ, rfl⟩, (smul_eq_smul (hi γ) _).trans e⟩
  eq_of_smul := by
    rintro v w _ ⟨γ, rfl⟩ e
    refine Subtype.ext (Subtype.ext ?_)
    rw [← hW, ← hW, ← e, smul_eq_smul (hi γ), comap_smul_eq]

theorem exists_restrictScalars_eq (h : IsBranchLocusOverLine D S) (hV : IsPlace k V) (hD : V ∉ placesOver Ω D)
    {δ : Gal(Ω/RatFunc k)} (hδ : δ • V = V) : ∃ γ : Gal(Ω/M), γ.restrictScalars (RatFunc k) = δ := by
  obtain ⟨v, hv⟩ := exists_place_under M hV
  obtain ⟨v₀, hv₀⟩ := exists_place_under (RatFunc k) hV
  rw [mem_placesOver h hv, h.2.1, not_or] at hD
  obtain ⟨a, ha⟩ := CurveSurfaceGroup.exists_one_le_ord_of_not_liesOverInfty v hD.1
  rw [← CurveSurfaceGroup.liesOver_X_sub_C_iff_one_le_ord] at ha
  have isOpen := CurveGroupType.Cv.isOpen_map_of_range_index_ne_zero (AlgEquiv.restrictScalarsHom (RatFunc k) : Gal(Ω/M) →* _) CurveSurfaceGroup.as_res_cont
    ((CurveGroupType.Cv.index_range_restrictScalarsHom_eq_finrank (k := k)).trans_ne Module.finrank_pos.ne') ⊤ isOpen_univ
  rw [← MonoidHom.range_eq_map] at isOpen
  exact CurveGroupType.Cv.mem_of_stabilises_of_unramified hv₀ hv (CurveGroupType.Cv.isUniformizer_X_sub_C_of_liesOver ((CurveGroupType.Cv.liesOver_X_sub_C_iff_mem_nonunits hv₀ a).2 ((CurveGroupType.Cv.liesOver_X_sub_C_iff_mem_nonunits hv a).1 ha)))
    (h.2.2.1 a v (fun h => hD.2 ⟨a, h, ha⟩) ha) _ isOpen (fun γ => ⟨γ, rfl⟩) ((smul_eq_self_iff δ V).1 hδ)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Curve
