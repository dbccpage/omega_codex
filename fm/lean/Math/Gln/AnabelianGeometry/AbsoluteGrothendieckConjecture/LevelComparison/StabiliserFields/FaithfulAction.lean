import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.StabiliserFields.OvergroupCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.StabiliserFields.RiemannHurwitz

namespace AbsoluteGrothendieck.LevelTreeComparison.Fd
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.QuotientComparison
variable (p : ℕ) [Fact p.Prime]

theorem fd_A (hI : fd_In p) (hp : p ≠ 2) {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    {KK : Type} [Field KK] [Algebra (Qb p) KK] {af : G →* RingAut KK} (hLin : Lin (Qb p) af)
    (hfa : ∀ f : G, af f = 1 → f = 1) {U : Subgroup G} (hU : IsOpen (U : Set G)) (hUn : U.Normal)
    {M1 : Type} [Field M1] [Algebra (RatFunc (Qb p)) M1] [FiniteDimensional (RatFunc (Qb p)) M1] [Algebra (Qb p) M1] [IsScalarTower (Qb p) (RatFunc (Qb p)) M1]
    (j1 : M1 →ₐ[Qb p] KK) (hF1 : Fix (af.comp U.subtype) j1) {m n1 : ℕ} (O : Fin m → Place (Qb p) KK)
    (O1 : Fin n1 → Place (Qb p) KK) (hm : 1 ≤ m)
    (hinj : ∀ (c c' : Fin m) (f : G), MapsPlaceTo af f (O c) (O c') → c = c')
    (hov : ∀ (c : Fin m) (f : G) (P : Place (Qb p) KK), MapsPlaceTo af f (O c) P → ∃ (b : Fin n1) (u : U), MapsPlaceTo af u (O1 b) P)
    (hfree : ∀ P : Place (Qb p) KK, (∃ (c : Fin m) (f : G), MapsPlaceTo af f (O c) P) ∨ ∀ u ∈ U, MapsPlaceTo af u P P → u = 1)
    (hT : ∀ (f : G) (n : ℕ), n ≠ 0 → f ^ n = 1 → ∃ b : ℕ, Nat.Coprime p b ∧ f ^ b = 1)
    (hrk : Nat.card (LocallyConstantCharacterModP p U) = p ^ (2 * FunctionFieldAdelesRiemannRoch.gen (Qb p) M1 + n1 - 1)) :
    ∃ (M : Type) (_ : Field M) (_ : Algebra (RatFunc (Qb p)) M) (_ : FiniteDimensional (RatFunc (Qb p)) M)
      (_ : Algebra (Qb p) M) (_ : IsScalarTower (Qb p) (RatFunc (Qb p)) M) (j : M →ₐ[Qb p] KK),
      Fix af j ∧ Nat.card (LocallyConstantCharacterModP p G) = p ^ (2 * FunctionFieldAdelesRiemannRoch.gen (Qb p) M + m - 1) ∧
      (U.index : ℤ) * (2 * (FunctionFieldAdelesRiemannRoch.gen (Qb p) M : ℤ) - 2 + m) ≤ 2 * (FunctionFieldAdelesRiemannRoch.gen (Qb p) M1 : ℤ) - 2 + n1 ∧
      ((U.index : ℤ) * (2 * (FunctionFieldAdelesRiemannRoch.gen (Qb p) M : ℤ) - 2 + m) = 2 * (FunctionFieldAdelesRiemannRoch.gen (Qb p) M1 : ℤ) - 2 + n1 →
        (∀ P : Place (Qb p) KK, (∃ (c : Fin m) (f : G), MapsPlaceTo af f (O c) P) ∨ ∀ f : G, MapsPlaceTo af f P P → f = 1) ∧
        ∃ y : Fin (2 * FunctionFieldAdelesRiemannRoch.gen (Qb p) M + m - 1) → G, (Subgroup.closure (Set.range y)).topologicalClosure = ⊤) := by
  obtain ⟨M, _, _, _, _, _, _, _, _, j, S, S', hFix, hj, hSc, hS'c, hmem, hcov, hG, hle, heq⟩ :=
    exists_fixedField_riemannHurwitz hI.rhi hLin hfa hU hUn j1 hF1 O O1 hinj hov hfree
  obtain ⟨ι, ρ, hρ, hs, hι, h1, -, h3, -⟩ := CompactGroupGalois.absoluteGalois_surjective_onto_group (Qb p) M G G KK af j (MonoidHom.id G) hLin hFix continuous_id
    (fun f => ⟨f, rfl⟩) hfa
  have hrel : ∀ (γ : GaM M) (z : KK), ι (af (ρ γ) z) = γ (ι z) := fun γ z => by
    obtain ⟨f, hf⟩ := h1 γ
    rw [h3 γ f hf]; exact hf z
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap (Qb p) M).injective
  have : IsSepClosure M (AlgebraicClosure M) := IsSepClosure.of_isAlgClosure_of_perfectField M _
  have : IsGalois M (AlgebraicClosure M) := inferInstance
  have hS : S.Nonempty := Finset.card_pos.1 (by omega)
  have hToRemainingCoordinates : Lin (Qb p) (af.comp U.subtype) :=
    ⟨fun f c => hLin.1 f c, fun z => (hLin.2 z).preimage continuous_subtype_val⟩
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen hU).isCompact
  have hS' : S'.Nonempty := by
    obtain ⟨W, hW⟩ := (CompactGroupGalois.compact_group_place_orbits (Qb p) M1 U KK _ j1 hToRemainingCoordinates hF1).2.1 (O ⟨0, hm⟩)
    obtain ⟨V, hV⟩ := (CompactGroupGalois.compact_group_place_orbits (Qb p) M G KK af j hLin hFix).2.1 (O ⟨0, hm⟩)
    refine ⟨W, hcov W V ((hmem _ V hV).2 ⟨_, 1, fun z => by rw [cm_one]⟩) ?_⟩
    rw [← hW, ← hV]; ext a
    show j1 (algebraMap M M1 a) ∈ (O ⟨0, hm⟩).1 ↔ j a ∈ (O ⟨0, hm⟩).1
    rw [hj]
  have hine : ∀ (V : Place (Qb p) M) (O' : ValuationSubring (AlgebraicClosure M)) (δ : GaM M), V ∉ S →
      CurveSurfaceGroup.Ine V O' δ → ∃ P : Place (Qb p) KK, MapsPlaceTo af (ρ δ) P P ∧ ¬ ∃ (c : Fin m) (f : G), MapsPlaceTo af f (O c) P :=
    fun V O' δ hV hδ => by
      obtain ⟨P, hP, hPV⟩ := exists_place_comap_eq_of_valuationSubring j ι hι hδ.1
      exact ⟨P, fun z => by rw [hP, hP, hrel]; exact hδ.2 _, fun h => hV ((hmem P V hPV).2 h)⟩
  have hi : U.index ≠ 0 := by
    have := Subgroup.quotient_finite_of_isOpen U hU; exact Subgroup.index_ne_zero_of_finite
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, j, hFix, ?_, hle,
    fun he => ⟨heq he, ?_⟩⟩
  · rw [← hSc, ← fd_cnt p hI hp M (AlgebraicClosure M) S hS]
    refine (fd_card_q p ρ hρ hs (IsHomUnramifiedOutside S) fun χ hχ => ⟨fun hun γ hγ => ?_, fun h V O' δ hV hδ => ?_⟩).symm
    · refine fd_full p hI hp hLin hU hFix hF1 hj hS' hcov hG (fun P V hPV hV => ?_) ?_ ι ρ hρ hι hrel hs χ hχ hun γ hγ
      · exact (hfree P).resolve_left fun h => hV ((hmem P V hPV).2 h)
      · rw [hrk]; exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
    · obtain ⟨ψ, -, hψ⟩ := fd_desc ρ hρ hs χ hχ h
      obtain ⟨P, hP, hn⟩ := hine V O' δ hV hδ
      obtain ⟨b, hb, h1⟩ := hT (ρ δ) U.index hi ((hfree P).resolve_left hn _ (U.pow_index_mem _)
        (cm_pow_st hLin.1 hP _))
      rw [← hψ]; exact fd_kill p ψ hb (by rw [h1, map_one])
  · rw [← hSc]
    refine hI.gen (Qb p) M (AlgebraicClosure M) G ρ S (hI.card p) hS hρ hs fun γ hγ =>
      CompactGroupGalois.map_eq_one_of_inertia_trivial_outside S hρ (fun V O' δ hV hδ => ?_) γ hγ
    obtain ⟨P, hP, hn⟩ := hine V O' δ hV hδ
    exact (heq he P).resolve_left hn _ hP

end
end AbsoluteGrothendieck.LevelTreeComparison.Fd
