import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.CurveToSolutionSubfield
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.SolutionSubfieldToCurve
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.GeometricGroupComparison
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Assembly.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Lifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LargestQuotientMain

noncomputable section
namespace ProPGrothendieck.ProSigmaSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
open CurvesBelowTowersStatements (GeometricFunctionField)
theorem unramifiedKernel_le_ker_of_unramified {K Ω Q : Type} [Field K] [Field Ω] [Algebra K Ω]
    [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q]
    {M : IntermediateField K Ω} (T : BranchedGaloisCover (algebraicClosure K Ω) Q) (e : T.KK →ₐ[algebraicClosure K Ω] Ω) {P : Set ℕ}
    (hp : ∀ U : OpenNormalSubgroup Q, ∀ q, q.Prime → q ∣ U.toSubgroup.index → q ∈ P) (hc : Cv M ∅)
    (he : (fx (algebraicClosure K Ω) T.af ⊤).map e = GeometricFunctionField M) {i : Ge M →* Q} (h1 : Continuous i) (h2 : Function.Surjective i)
    (hr : Rep M i T e) (hu : ∀ (O : Place (algebraicClosure K Ω) T.KK) (d : Q), ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d O O → d = 1) :
    NuS M ∅ P ≤ i.ker := fun s hs => by
  have hin : ∀ V, IsPlaceTrivialOnConstants K V → ∀ t : Ge M, (∀ x ∈ V, V.valuation (t.1 x - x) < 1) → i t = 1 := fun V hV t ht => by
    have a1 : ∀ x ∈ V, t.1 x ∈ V := fun x hx => by
      have := V.add_mem _ _ ((V.valuation_le_one_iff _).1 (ht x hx).le) hx
      rwa [sub_add_cancel] at this
    have a2 : ∀ x, t.1 x ∈ V → x ∈ V := fun x hx => by
      by_contra hn
      have x0 : x ≠ 0 := fun h => hn (h ▸ V.zero_mem)
      have b1 : x⁻¹ ∈ V := (V.mem_or_inv_mem x).resolve_left hn
      have b2 : V.valuation x⁻¹ < 1 := by
        rw [map_inv₀]
        exact inv_lt_one_of_one_lt₀ (lt_of_not_ge fun h => hn ((V.valuation_le_one_iff _).1 h))
      have b3 := V.valuation.map_add_lt (ht _ b1) b2
      rw [sub_add_cancel, map_inv₀, map_inv₀] at b3
      have b4 : V.valuation (t.1 x) ≠ 0 := by simpa using x0
      exact absurd ((inv_lt_one₀ (zero_lt_iff.2 b4)).1 b3) (not_lt.2 ((V.valuation_le_one_iff _).2 hx))
    refine hu ⟨V.comap e.toRingHom, fun c => ?_, fun h => hV.1 (eq_top_iff.2 fun x _ => ?_)⟩ _ fun z => ?_
    · show e _ ∈ V
      rw [e.commutes]
      exact hV.2 _ (mem_algebraicClosure_iff.1 c.2)
    · have a3 : ∀ z, e.toRingHom z ∈ V := fun z => (h ▸ trivial : z ∈ V.comap e.toRingHom)
      let _ : Algebra T.KK Ω := e.toRingHom.toAlgebra
      have a4 : IsIntegral V x := IsIntegral.map_of_comp_eq (R := T.KK) (S := Ω) (T := V) (U := Ω)
        (e.toRingHom.codRestrict V a3) (RingHom.id Ω) (RingHom.ext fun _ => rfl) (isIntegral_tower_embedding T e hc he x)
      obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 a4
      exact y.2
    · show e z ∈ V ↔ e _ ∈ V
      rw [hr.2]
      exact ⟨a1 _, a2 _⟩
  by_contra hn
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := {i s}ᶜ) isOpen_compl_singleton
    (fun h => hn (Eq.symm h))
  have hN' : N.toSubgroup.Normal := N.isNormal'
  have : s ∈ N.toSubgroup.comap i := by
    refine Subgroup.mem_sInf.1 hs _ ⟨hN'.comap i, N.isOpen'.preimage h1, ?_, fun V hV _ t ht => ?_⟩
    · rw [Subgroup.index_comap_of_surjective _ h2]
      exact hp N
    · show i t ∈ N.toSubgroup
      rw [hin V hV t ht]; exact one_mem _
  exact hN this rfl
def isCompleteCurveBelowWithGroup {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) (P : Set ℕ) {Q : Type} [Group Q]
    (h : Ge L →* Q) (M : IntermediateField K Ω) : Prop :=
  M ≤ L ∧ Algebra.trdeg K M = 1 ∧ ∃ i : Ge M →* Q, i.ker = NuS M ∅ P ∧ ∀ (s : Ge L) (t : Ge M), (∀ x, t.1 x = s.1 x) → i t = h s
theorem exists_sol_of_completeCurveBelow (r : ProSigmaQuotientTowers) (b1 : B1) : ForallProSigmaSurfaceQuotients fun p _ P K Ω _ _ _ _ L _ _ g _ _ h =>
    ∀ [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)],
    Nonempty (algebraicClosure K Ω →+* Qb p) → ∀ T e, Rep L h T e → ∀ M, isCompleteCurveBelowWithGroup L P h M →
      ∃ K1, T.Sol g K1 ∧ (K1 ⊓ fx (algebraicClosure K Ω) T.af ⊤).map e = GeometricFunctionField M := by
  intro p _ P K Ω Q _ _ _ _ _ L C _ _ _ _ g a b h hp hP hL hS q1 q2 q3 q4 _ _ hι T e hR M ⟨hML, hM, i, hik, hi⟩
  have hC : Cv M ∅ := Cv_of_le_of_trdeg_eq_one hL hML hM
  have := hL.2.2.2.1
  have := hC.2.2.2.1
  have i1 := continuous_geometricGroup_hom_of_compatible hL.1 h i q1 hi
  have i2 : Function.Surjective i := fun q => by
    obtain ⟨s, rfl⟩ := q2 q
    obtain ⟨t, ht⟩ := exists_geometricGroup_eq_of_le hML s
    exact ⟨t, hi s t ht⟩
  have i4 : (i.ker.map (Ge M).subtype).Normal :=
    hik ▸ (kl_main p P K Ω M M le_rfl ∅ _ hC.1 hC.1 hM Set.finite_empty rfl).2.1
  obtain ⟨⟨_, _, -⟩, ⟨T1, e1, hR1⟩, hT⟩ := r K Ω M ∅ hC P Q i i1 i2 hik.ge
  have hF : T1.IsFreeOnPlacesWithGenus g := ((b1 p P K Ω Q M ∅ g a b i hp hP hC hS i1 i2 hik.ge i4).2.2.2.2 hι T1 e1 hR1).2 hik
  obtain ⟨θ, hθ⟩ := exists_algHom_factor_of_mem_range e1 e fun z => (hR.1 _).2 fun s hs => by
    obtain ⟨t, ht⟩ := exists_geometricGroup_eq_of_le hML s
    rw [← ht]
    exact (hR1.1 _).1 ⟨z, rfl⟩ t ((hi s t ht).trans hs)
  have hm : T1.Mor T θ := by
    intro d z
    obtain ⟨s, rfl⟩ := q2 d
    obtain ⟨t, ht⟩ := exists_geometricGroup_eq_of_le hML s
    apply e.injective
    show e _ = e _
    rw [hθ, hR.2, hθ, ← hi s t ht, hR1.2, ht]
  refine ⟨θ.fieldRange, ⟨T1, θ, hF, hm, rfl⟩, ?_⟩
  rw [← (hT T1 e1 hR1).1]
  have key : ∀ z, θ z ∈ fx _ T.af ⊤ ↔ z ∈ fx _ T1.af ⊤ := fun z => by
    rw [tower_mem_fixedField_top_iff, tower_mem_fixedField_top_iff]
    refine forall_congr' fun d => ?_
    rw [← hm d z]
    exact θ.injective.eq_iff
  ext x
  constructor
  · rintro ⟨y, ⟨⟨z, rfl⟩, hy⟩, rfl⟩
    exact ⟨z, (key z).1 hy, (hθ z).symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨θ z, ⟨⟨z, rfl⟩, (key z).2 hz⟩, hθ z⟩
theorem exists_completeCurveBelow_of_sol (b1 : B1) (un : allProSigmaSurfaceSolutionUnique) : ForallProSigmaSurfaceQuotients fun p _ P K Ω _ _ _ _ L _ _ g _ _ h =>
    ∀ [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)],
    Nonempty (algebraicClosure K Ω →+* Qb p) → ∀ T e, Rep L h T e → (∃ K1, T.Sol g K1) → ∃ M, isCompleteCurveBelowWithGroup L P h M := by
  intro p _ P K Ω Q _ _ _ _ _ L C _ _ _ _ g a b h hp hP hc hs q1 q2 q3 q4 _ _ hι T e hr ⟨K1, hK⟩
  obtain ⟨_, _, hsg, -⟩ := b1 p P K Ω Q L C g a b h hp hP hc hs q1 q2 q3 q4
  have r2 := (restrictionToConstantsOpenSurjective_holds K Ω L C hc).2.2.2.1
  obtain ⟨⟨n, hn⟩, -, g3, -⟩ := geometricGroup_comparison p K Ω L C hc
  have k1 : ∀ s : Ω ≃ₐ[L] Ω, ∀ z ∈ K1, ∃ w ∈ K1, e w = s (e z) := fun s z hz => by
    obtain ⟨σ, τ, κ, ho, hτ, -⟩ := galoisActsOnTower_holds K Ω L C hc Q h T e q2 q4 hr s
    obtain ⟨K2, hK2, h2⟩ := (inF.twistAux₂ _ Q T σ τ κ ∅ ho).2 g K1 hK
    rw [← (un p P _ Q a b hsg hι T K1 hK).2 K2 hK2] at h2
    exact ⟨τ z, (h2 z).2 hz, hτ z⟩
  obtain ⟨T1, θ, hf, hm, rfl⟩ := hK
  have ea : ∀ s z, (e.comp θ) (T1.af (h s) z) = s.1 ((e.comp θ) z) := fun s z => by
    rw [AlgHom.comp_apply, hm, hr.2]; rfl
  have eb : ∀ (s : Ω ≃ₐ[L] Ω) z, s ((e.comp θ) z) ∈ Set.range (e.comp θ) := fun s z => by
    obtain ⟨_, ⟨w, rfl⟩, hw⟩ := k1 s (θ z) ⟨z, rfl⟩
    exact ⟨w, hw⟩
  generalize e.comp θ = ε at ea eb
  have ec : ∀ z, z ∈ fx (algebraicClosure K Ω) T1.af ⊤ ↔ ε z ∈ GeometricFunctionField L := fun z => by
    rw [tower_mem_fixedField_top_iff, g3, q2.forall]
    exact forall_congr' fun s => by rw [← ea]; exact ε.injective.eq_iff.symm
  obtain ⟨M, hM, hcM, he⟩ := exists_curve_below_of_stable_subfield hc hn ((fx (algebraicClosure K Ω) T1.af ⊤).map ε)
    (by rintro _ ⟨z, hz, rfl⟩; exact (ec z).1 hz)
    (fun hb => by
      obtain ⟨y, hy, ht⟩ := gal_tr hf.1
      have : ε y ∈ (⊥ : IntermediateField (algebraicClosure K Ω) Ω) := hb ▸ ⟨y, hy, rfl⟩
      obtain ⟨c, hc⟩ := mem_bot.1 this
      rw [← ε.commutes] at hc
      exact ht (ε.injective hc ▸ isAlgebraic_algebraMap c))
    (by
      rintro s _ ⟨z, hz, rfl⟩
      obtain ⟨w, hw⟩ := eb s z
      exact ⟨w, (ec w).2 (hw ▸ map_mem_constantExtension L s ((ec z).1 hz)), hw⟩)
  obtain ⟨i, i1, ir⟩ := exists_continuous_hom_representing_tower T1 ε hcM he.symm
  have i3 : ∀ (s : Ge L) (t : Ge M), (∀ x, t.1 x = s.1 x) → i t = h s := fun s t hst =>
    deck_eq_of_embedded_action_eq T1 ε fun z => by rw [ir.2, ea, hst]
  have i2 : Function.Surjective i := fun d => by
    obtain ⟨s, rfl⟩ := q2 d
    exact ⟨⟨algEquivOverSubfieldOfLe hM s.1, (FinitelyGeneratedFields.mem_geometricGroup_iff_fixes_algebraic M _).2 ((FinitelyGeneratedFields.mem_geometricGroup_iff_fixes_algebraic L _).1 s.2)⟩, i3 _ _ fun _ => rfl⟩
  have i4 : ∀ (u : Ω ≃ₐ[M] Ω) z, u (ε z) ∈ Set.range ε := fun u z => by
    obtain ⟨s, hs⟩ := r2 ((u.restrictScalars K).algebraicClosure)
    have hs' : ∀ y, IsAlgebraic K y → s y = u y := fun y hy => hs ⟨y, mem_algebraicClosure_iff.2 hy⟩
    have ht : (algEquivOverSubfieldOfLe hM s)⁻¹ * u ∈ Ge M := (FinitelyGeneratedFields.mem_geometricGroup_iff_fixes_algebraic M _).2 fun y hy => by
      show s.symm (u y) = y
      rw [← hs' y hy, s.symm_apply_apply]
    have e1 : ε (T1.af (i ⟨_, ht⟩) z) = s.symm (u (ε z)) := ir.2 ⟨_, ht⟩ z
    have := eb s (T1.af (i ⟨_, ht⟩) z)
    rwa [e1, s.apply_symm_apply] at this
  exact ⟨M, hM, hcM.2.1, i, ((b1 p P K Ω Q M ∅ g a b i hp hP hcM hs i1 i2
    (unramifiedKernel_le_ker_of_unramified T1 ε hsg.2.2.2 hcM he.symm i1 i2 ir hf.2) (ker_map_normal_of_Rep T1 ε ir i4)).2.2.2.2 hι T1 ε ir).1 hf, i3⟩
theorem b3_of (r : ProSigmaQuotientTowers) (b : B1) (u : allProSigmaSurfaceSolutionUnique) : B3 := by
  intro p _ P K Ω Q _ _ _ _ _ L C _ _ _ _ g a c h hp hP hL hS q1 q2 q3 q4 _ _ hι T e hR
  have hA' := exists_sol_of_completeCurveBelow r b p P K Ω Q L C g a c h hp hP hL hS q1 q2 q3 q4 hι T e hR
  show (∃! M, isCompleteCurveBelowWithGroup L P h M) ↔ _
  constructor
  · rintro ⟨M, hM, -⟩
    obtain ⟨K1, hK, -⟩ := hA' M hM
    exact ⟨K1, hK⟩
  · intro hK
    obtain ⟨_, _, hSg, -⟩ := b p P K Ω Q L C g a c h hp hP hL hS q1 q2 q3 q4
    have hs := (restrictionToConstantsOpenSurjective_holds K Ω L C hL).2.2.2.1
    have hle : ∀ M M', isCompleteCurveBelowWithGroup L P h M → isCompleteCurveBelowWithGroup L P h M' → M ≤ M' := by
      intro M M' hM hM' x hx
      obtain ⟨K1, hK1, e1⟩ := hA' M hM
      obtain ⟨K2, hK2, e2⟩ := hA' M' hM'
      have e3 : K1 = K2 := (u p P _ Q a c hSg hι T K1 hK1).2 K2 hK2
      have := (Cv_of_le_of_trdeg_eq_one hL hM'.1 hM'.2.1).2.2.2.1
      refine mem_of_mem_of_mem_constantExtension hM'.1 hs x (hM.1 hx) ?_
      rw [← e2, ← e3, e1]
      exact IntermediateField.subset_adjoin _ _ hx
    obtain ⟨M, hM⟩ := exists_completeCurveBelow_of_sol b u p P K Ω Q L C g a c h hp hP hL hS q1 q2 q3 q4 hι T e hR hK
    exact ⟨M, hM, fun M' hM' => le_antisymm (hle _ _ hM' hM) (hle _ _ hM hM')⟩
end ProPGrothendieck.ProSigmaSurfaceGroups
