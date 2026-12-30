import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.StabiliserFields.UnramifiedCharacterCount
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.QuotientComparison.PlaceRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.QuotientComparison.RiemannHurwitz
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.PlaceOrbits

namespace AbsoluteGrothendieck.LevelTreeComparison.Fd
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.QuotientComparison

theorem exists_fixedField_riemannHurwitz (hR : ProPCurveIsomorphisms.RiemannHurwitzWithPoints) {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    {KK : Type} [Field KK] [Algebra k KK] {af : G →* RingAut KK} (hLin : Lin k af) (hfa : ∀ f : G, af f = 1 → f = 1)
    {U : Subgroup G} (hU : IsOpen (U : Set G)) (hUn : U.Normal) {M1 : Type} [Field M1] [Algebra (RatFunc k) M1]
    [FiniteDimensional (RatFunc k) M1] [Algebra k M1] [IsScalarTower k (RatFunc k) M1] (j1 : M1 →ₐ[k] KK)
    (hF1 : Fix (af.comp U.subtype) j1) {m n1 : ℕ} (O : Fin m → Place k KK) (O1 : Fin n1 → Place k KK)
    (hinj : ∀ (c c' : Fin m) (f : G), MapsPlaceTo af f (O c) (O c') → c = c')
    (hov : ∀ (c : Fin m) (f : G) (P : Place k KK), MapsPlaceTo af f (O c) P → ∃ (b : Fin n1) (u : U), MapsPlaceTo af u (O1 b) P)
    (hfree : ∀ P : Place k KK, (∃ (c : Fin m) (f : G), MapsPlaceTo af f (O c) P) ∨ ∀ u ∈ U, MapsPlaceTo af u P P → u = 1) :
    ∃ (M : Type) (_ : Field M) (_ : Algebra (RatFunc k) M) (_ : FiniteDimensional (RatFunc k) M) (_ : Algebra k M)
      (_ : IsScalarTower k (RatFunc k) M) (_ : Algebra M M1) (_ : IsScalarTower k M M1) (_ : FiniteDimensional M M1)
      (j : M →ₐ[k] KK) (S : Finset (Place k M)) (S' : Finset (Place k M1)),
      Fix af j ∧ (∀ a : M, j1 (algebraMap M M1 a) = j a) ∧ S.card = m ∧ S'.card ≤ n1 ∧
      (∀ (P : Place k KK) (V : Place k M), P.1.comap (j : M →+* KK) = V.1 →
        (V ∈ S ↔ ∃ (c : Fin m) (f : G), MapsPlaceTo af f (O c) P)) ∧
      (∀ (W : Place k M1) (V : Place k M), V ∈ S → W.1.comap (algebraMap M M1) = V.1 → W ∈ S') ∧
      (∀ f : G, (∀ a : M1, af f (j1 a) = j1 a) → f ∈ U) ∧
      (U.index : ℤ) * (2 * (FunctionFieldAdelesRiemannRoch.gen k M : ℤ) - 2 + m) ≤ 2 * (FunctionFieldAdelesRiemannRoch.gen k M1 : ℤ) - 2 + n1 ∧
      ((U.index : ℤ) * (2 * (FunctionFieldAdelesRiemannRoch.gen k M : ℤ) - 2 + m) = 2 * (FunctionFieldAdelesRiemannRoch.gen k M1 : ℤ) - 2 + n1 →
        ∀ P : Place k KK, (∃ (c : Fin m) (f : G), MapsPlaceTo af f (O c) P) ∨ ∀ f : G, MapsPlaceTo af f P P → f = 1) := by
  classical
  haveI : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen hU).isCompact
  have hToRemainingCoordinates : Lin k (af.comp U.subtype) :=
    ⟨fun f c => hLin.1 f c, fun z => (hLin.2 z).preimage continuous_subtype_val⟩
  have HF : FixedFieldActionHypotheses k U (MonoidHom.id U) af (af.comp U.subtype) j1 :=
    ⟨hLin.1, fun _ => rfl, fun u => ⟨u, rfl⟩, fun f => ⟨fun h => by rw [hfa f h]; exact one_mem _, by
      rintro ⟨u, hu, rfl⟩
      rw [show u = 1 from hu]; exact map_one _⟩, hUn, hF1, hToRemainingCoordinates.2⟩
  obtain ⟨hfr, hfd⟩ := cm_M0_finrank HF hU
  haveI := hfd
  obtain ⟨i1, i2, i3⟩ := cm_qr (cm_M0 HF)
  have hFix := cm_fix HF
  obtain ⟨-, o02, o03⟩ := CompactGroupGalois.compact_group_place_orbits k (cm_M0 HF) G KK af (cm_j HF) hLin hFix
  obtain ⟨o11, o12, o13⟩ := CompactGroupGalois.compact_group_place_orbits k M1 U KK _ j1 hToRemainingCoordinates hF1
  let r0 := cm_res (cm_j HF) o02
  let r1 := cm_res j1 o12
  have hr0 : ∀ P, (r0 P).1 = P.1.comap (cm_j HF : cm_M0 HF →+* KK) := cm_res_spec _ o02
  have hr1 : ∀ P, (r1 P).1 = P.1.comap (j1 : M1 →+* KK) := cm_res_spec _ o12
  have hr01 : ∀ P, (r1 P).1.comap (algebraMap (cm_M0 HF) M1) = (r0 P).1 := fun P => by
    rw [hr0, hr1]; ext m; exact Iff.rfl
  have hr0eq : ∀ P P', r0 P = r0 P' ↔ ∃ f, MapsPlaceTo af f P P' := fun P P' =>
    ⟨fun h => (o03 P P').1 (by rw [← hr0, ← hr0, h]), fun h => Subtype.ext (by rw [hr0, hr0]; exact (o03 P P').2 h)⟩
  have hr1eq : ∀ P P', (∃ f : U, MapsPlaceTo af f P P') → r1 P = r1 P' := fun P P' h =>
    Subtype.ext (by rw [hr1, hr1]; exact (o13 P P').2 h)
  let S : Finset (Place k (cm_M0 HF)) := Finset.univ.image fun c => r0 (O c)
  have hinjS : Function.Injective fun c => r0 (O c) := fun c c' hcc => by
    obtain ⟨f, hf⟩ := (hr0eq _ _).1 hcc
    exact hinj c c' f hf
  have hSc : S.card = m := by
    rw [Finset.card_image_of_injective _ hinjS, Finset.card_univ, Fintype.card_fin]
  have hmemS : ∀ P, r0 P ∈ S ↔ ∃ c f, MapsPlaceTo af f (O c) P := fun P => by
    constructor
    · intro h; obtain ⟨c, -, hc⟩ := Finset.mem_image.1 h; exact ⟨c, (hr0eq _ _).1 hc⟩
    · rintro ⟨c, f, hf⟩; exact Finset.mem_image.2 ⟨c, Finset.mem_univ _, (hr0eq _ _).2 ⟨f, hf⟩⟩
  let S' : Finset (Place k M1) := Finset.univ.image fun b => r1 (O1 b)
  have hW : ∀ W : Place k M1, ∃ P, W = r1 P := fun W => by
    obtain ⟨P, hP⟩ := o11 W
    exact ⟨P, Subtype.ext (by rw [hr1]; exact hP.symm)⟩
  have hcov : ∀ (W : Place k M1) (V : Place k (cm_M0 HF)), V ∈ S →
      W.1.comap (algebraMap (cm_M0 HF) M1) = V.1 → W ∈ S' := by
    intro W V hV hWV
    obtain ⟨P, rfl⟩ := hW W
    have e0 : r0 P = V := Subtype.ext (by rw [← hr01]; exact hWV)
    obtain ⟨c, f, hf⟩ := (hmemS P).1 (e0 ▸ hV)
    obtain ⟨b, u, hb⟩ := hov c f P hf
    exact Finset.mem_image.2 ⟨b, Finset.mem_univ _, hr1eq _ _ ⟨u, hb⟩⟩
  have hS'c : S'.card ≤ n1 := by
    have := Finset.card_image_le (s := (Finset.univ : Finset (Fin n1))) (f := fun b => r1 (O1 b))
    rwa [Finset.card_univ, Fintype.card_fin] at this
  have hcS : (S'.card : ℤ) ≤ n1 := by exact_mod_cast hS'c
  have hi : 0 < U.index := Nat.pos_of_ne_zero (by
    have := Subgroup.quotient_finite_of_isOpen U hU; exact Subgroup.index_ne_zero_of_finite)
  have hrh := hR k (cm_M0 HF) M1 S S' (fun W V hV h => hcov W V hV h)
  rw [hfr, hSc] at hrh
  refine ⟨cm_M0 HF, inferInstance, i1, i2, inferInstance, i3, inferInstance, inferInstance, hfd, cm_j HF, S, S',
    hFix, fun _ => rfl, hSc, hS'c, fun P V hPV => ?_, hcov, fun f hf => Phi_faith HF f (RingEquiv.ext fun a =>
      fixedFieldEmbedding_injective (j1 := j1) (by rw [cm_Phi_spec]; exact hf a)), by linarith, fun heq P => ?_⟩
  · rw [show V = r0 P from Subtype.ext (by rw [hr0]; exact hPV.symm)]; exact hmemS P
  have hc := cm_card HF
  haveI : Fintype (cm_Phi HF).range := @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero (by rw [hc]; omega))
  have hcard : Fintype.card (cm_Phi HF).range = U.index := by rw [← Nat.card_eq_fintype_card, hc]
  have htr : ∀ W W' : Place k M1, W.1.comap (algebraMap (cm_M0 HF) M1) = W'.1.comap (algebraMap (cm_M0 HF) M1) →
      ∃ h : (cm_Phi HF).range, W' = cm_mv (range_subtype_fixedFieldAction_fixes_algebraMap HF) h W := by
    intro W W' hWW
    obtain ⟨P, rfl⟩ := hW W
    obtain ⟨P', rfl⟩ := hW W'
    obtain ⟨f, hf⟩ := (hr0eq P P').1 (Subtype.ext (by rw [← hr01, ← hr01]; exact hWW))
    rw [cm_Mv_iff hLin.1] at hf
    exact ⟨fixedFieldAutOfElement HF f, by rw [hf]; exact cm_r1_mv HF o12 f P⟩
  by_cases hPS : r0 P ∈ S
  · exact Or.inl ((hmemS P).1 hPS)
  refine Or.inr fun f hf => ?_
  have hfix1 : cm_mv (range_subtype_fixedFieldAction_fixes_algebraMap HF) (fixedFieldAutOfElement HF f) (r1 P) = r1 P := by
    rw [← cm_r1_mv HF o12 f P, (cm_st hLin.1 f P).1 hf]
  have h1' := riemannHurwitz_of_places_over_finset hR (cm_M0 HF) (cm_Phi HF).range (range_subtype_fixedFieldAction_fixes_algebraMap HF) (hfr.trans hcard.symm) htr S S' hcov
    (by rw [hcard, hSc]; linarith) (r1 P) (r0 P) (hr01 P) hPS (fixedFieldAutOfElement HF f) hfix1
  rcases hfree P with h | h
  · exact absurd ((hmemS P).2 h) hPS
  · exact h f (Phi_faith HF f (congrArg Subtype.val h1')) hf

end
end AbsoluteGrothendieck.LevelTreeComparison.Fd
