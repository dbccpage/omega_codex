import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.Example

noncomputable section
namespace ProPGrothendieck.ProSigmaSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField CurvesBelowTowersStatements
open AbsoluteGrothendieck.L0 (Qb)
theorem mem_onto {P : Set ℕ} (h2 : 2 ∉ P) {A Ω Q : Type} [Field A] [CharZero A] [Field Ω] [Algebra A Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic A Ω]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
    (hQ : ∀ U : OpenNormalSubgroup Q, ∀ q, q.Prime → q ∣ U.toSubgroup.index → q ∈ P) (π : (Ω ≃ₐ[A] Ω) →* Q) (hc : Continuous π)
    (hs : Function.Surjective π) (E : IntermediateField A Ω) (hE : Module.finrank A E = 2) (q : Q) :
    ∃ γ : Ω ≃ₐ[A] Ω, (∀ y ∈ E, γ y = y) ∧ π γ = q := by
  obtain ⟨_, _⟩ := isGalois_and_compactSpace_of_isAlgClosed A Ω
  have : FiniteDimensional A E := Module.finite_of_finrank_pos (by rw [hE]; norm_num)
  rw [finrank_eq_fixingSubgroup_index] at hE
  have hn := Subgroup.normal_of_index_eq_two hE
  have hd : (E.fixingSubgroup.map π).index ∣ 2 := hE ▸ E.fixingSubgroup.index_map_dvd hs
  have : (E.fixingSubgroup.map π).FiniteIndex := ⟨fun e => by rw [e] at hd; norm_num at hd⟩
  have e := ((Nat.dvd_prime Nat.prime_two).1 hd).resolve_right fun e => h2 (hQ ⟨⟨E.fixingSubgroup.map π, Subgroup.isOpen_of_isClosed_of_finiteIndex _
    ((fixingSubgroup_isClosed E).isCompact.image hc).isClosed⟩, hn.map π hs⟩ 2 Nat.prime_two (dvd_of_eq e.symm))
  obtain ⟨γ, hγ, rfl⟩ : q ∈ E.fixingSubgroup.map π := (Subgroup.index_eq_one.1 e).ge trivial
  exact ⟨γ, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hγ, rfl⟩

theorem mem_core (k : CompleteCurveProPGroup) (rs : ProSigmaQuotientTowers) (qp : SurfaceProPQuotientExists) (p : ℕ) [Fact p.Prime] (P : Set ℕ) (h2 : p ≠ 2) (hp : p ∈ P) {g : ℕ} (hg : 2 ≤ g)
    {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [CharZero (algebraicClosure K Ω)]
    [IsAlgClosed (algebraicClosure K Ω)] {M L : IntermediateField K Ω} (hι : Nonempty (algebraicClosure K Ω →+* Qb p))
    (hML : M ≤ L) (hM : Cv M ∅) (hL : Cv L ∅) (hG : IsFunctionFieldOfGenus (algebraicClosure K Ω) (GeometricFunctionField M) g)
    (hr : 2 ∉ P → relfinrank (GeometricFunctionField M) (GeometricFunctionField L) = 2) (he : 2 ∈ P → L ≤ M) :
    ∃ (Q : Type) (_ : Group Q) (_ : TopologicalSpace Q) (_ : IsTopologicalGroup Q) (_ : T2Space Q) (a b : Fin g → Q) (h : Ge L →* Q),
      SfS P a b ∧ Continuous h ∧ Function.Surjective h ∧ NuS L ∅ P ≤ h.ker ∧ (h.ker.map (Ge L).subtype).Normal ∧
      (2 ∉ P → ¬ h.ker ≤ NuS L ∅ P) ∧ ∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F) (_ : T2Space F)
        (α β : Fin g → F) (f : Ge L →* F) (C : Set (ValuationSubring L)), Cv L C ∧ IsProPSurfaceGroup p α β ∧ IsStableUnramifiedProPQuotient L C p f ∧ IsCompleteCurveBelow L p f M ∧
          ∀ s u, ActsOnSecondHomologyBy₂ L p a b h s u ↔ ActsOnSecondHomologyBy₂ L p α β f s u := by
  obtain ⟨Q, _, _, _, _, a, b, i, hS, ic, is, ik⟩ := k K Ω M ∅ hM p P g hι hG hg
  have := hM.2.2.2.1
  have := hL.2.2.2.1
  obtain ⟨r, rc, re⟩ := im_res hML
  obtain ⟨-, nm, -, kl, -⟩ := kl_main p P K Ω M L hML ∅ ∅ hM.1 hL.1 hM.2.1 Set.finite_empty rfl
  have hk : (i.comp r).ker = (NuS M ∅ P).comap r := by rw [← ik, MonoidHom.comap_ker]
  have hc : Continuous (i.comp r) := ic.comp rc
  have ht : ∀ (s : Ge L) (t : Ge M), (∀ x, t.1 x = s.1 x) → t = r s := fun s t e =>
    Subtype.ext (AlgEquiv.ext fun y => (e y).trans (re s y).symm)
  have hs : Function.Surjective (i.comp r) := fun q => by
    obtain ⟨t, h1, rfl⟩ : ∃ t : Ge M, (∀ y ∈ L, t.1 y = y) ∧ i t = q := by
      by_cases e : 2 ∈ P
      · obtain ⟨t, rfl⟩ := is q
        exact ⟨t, fun y hy => t.1.commutes ⟨y, he e hy⟩, rfl⟩
      obtain ⟨-, hA, -, -, ψ, -, hψ, -, hψe, -⟩ := geometricGroup_comparison p K Ω M ∅ hM
      have hle : GeometricFunctionField M ≤ GeometricFunctionField L := adjoin.mono _ _ _ hML
      have : CharZero (GeometricFunctionField M) := charZero_of_injective_algebraMap (algebraMap (algebraicClosure K Ω) _).injective
      obtain ⟨γ, h1, h3⟩ := mem_onto e (rs K Ω M ∅ hM P Q i ic is ik.ge).1.2.2 (i.comp ψ.toMonoidHom) (ic.comp hψ) (is.comp ψ.surjective)
        (extendScalars hle) ((relfinrank_eq_finrank_of_le hle).symm.trans (hr e)) q
      exact ⟨ψ γ, fun y hy => (hψe γ y).trans (h1 y (subset_adjoin _ _ hy : y ∈ GeometricFunctionField L)), h3⟩
    obtain ⟨s, hs⟩ := exists_geometricGroup_eq_of_fixes (M := L) t h1
    exact ⟨s, congrArg i (ht s t fun x => (hs x).symm).symm⟩
  have hu : NuS L ∅ P ≤ (i.comp r).ker := fun t m => hk.ge ((kl t (r t) (re t)).1 m)
  have hn : ((i.comp r).ker.map (Ge L).subtype).Normal := hk ▸ normal_map_comap_geometric hML r re _ nm
  obtain ⟨F, _, _, _, _, q, C, c1, c2, c3, c4, c5⟩ := qp p P K Ω Q L ∅ g a b (i.comp r) h2 hp hL hS hc hs hu hn
  have c6 := c5 M i ic is ik hM
  refine ⟨Q, _, _, ‹_›, ‹_›, a, b, i.comp r, hS, hc, hs, hu, hn, fun e H => ?_, F, _, _, ‹_›, ‹_›, _, _, _, C, c1, c2, c3,
    ⟨hML, hM.2.1, q.comp i, c6, fun s t e => by rw [ht s t e]; rfl⟩, c4⟩
  obtain ⟨Q', _, _, _, _, -, -, h', -, -, ⟨-, -, i', k1, k2⟩, k3⟩ := im_core inF pk geometricGroup_comparison prp_holds p h2 hg hι hML hM hL hG (hr e)
  exact k3 fun s m => (c5 L _ hc hs (le_antisymm H hu) hL).le (c6.ge (k1.le ((k2 s (r s) (re s)).trans m)) :)

theorem exists_complete_curve_or_double_cover (P : Set ℕ) (F : Type) [Field F] [CharZero F] (g : ℕ) : ∃ (K Ω : Type) (_ : Field K) (_ : Algebra F K) (_ : FiniteDimensional F K)
    (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω) (_ : CharZero (algebraicClosure K Ω)) (_ : IsAlgClosed (algebraicClosure K Ω))
    (M L : IntermediateField K Ω), M ≤ L ∧ Cv M ∅ ∧ Cv L ∅ ∧ IsFunctionFieldOfGenus (algebraicClosure K Ω) (GeometricFunctionField M) g ∧
      (2 ∉ P → relfinrank (GeometricFunctionField M) (GeometricFunctionField L) = 2) ∧ (2 ∈ P → L ≤ M) := by
  obtain ⟨K, Ω, _, _, hK, _, _, i1, i2, i3, M, L, hML, hM, hL, hG, hr⟩ := curveWithDoubleCoverExists_holds F g
  by_cases e : 2 ∈ P
  · exact ⟨K, Ω, _, _, hK, _, _, i1, i2, i3, M, M, le_rfl, hM, hM, hG, fun n => absurd e n, fun _ => le_rfl⟩
  · exact ⟨K, Ω, _, _, hK, _, _, i1, i2, i3, M, L, hML, hM, hL, hG, fun _ => hr, fun n => absurd n e⟩

theorem surfaceExamplesOverNumberFields_of_towers (k : CompleteCurveProPGroup) (r : ProSigmaQuotientTowers) (q : SurfaceProPQuotientExists) : SurfaceExamplesOverNumberFields := by
  intro p P g hq h2 hp hg A
  have : Fact p.Prime := ⟨hq⟩
  obtain ⟨K, Ω, _, iK, hK, _, _, _, _, _, M, L, hML, hM, hL, hG, hr, he⟩ := exists_complete_curve_or_double_cover P ℚ g
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  obtain rfl : iK = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have : Algebra.IsAlgebraic ℚ (algebraicClosure K Ω) := Algebra.IsAlgebraic.trans ℚ K _
  obtain ⟨Q, _, _, _, _, a, b, h, hS, hc, hs, hu, hn, hne, -⟩ := mem_core k r q p P h2 hp hg
    ⟨(IsAlgClosed.lift : algebraicClosure K Ω →ₐ[ℚ] Qb p).toRingHom⟩ hML hM hL hG hr he
  obtain ⟨s, e⟩ := intermediateField_fg_of_finiteDimensional (⊤ : IntermediateField ℚ K)
  refine A p P K Ω Q L ∅ g a b h h2 hp hL hS hc hs hu hn rfl rfl rfl ⟨⟨s, top_unique fun x _ => ?_⟩, hne⟩
  exact (adjoin_le_iff.2 Subfield.subset_closure : adjoin ℚ (s : Set K) ≤ (Subfield.closure (s : Set K)).toIntermediateField
    fun c => SubfieldClass.ratCast_mem _ c) (e.ge trivial)

theorem proSigma_surface_example_of_towers (k : CompleteCurveProPGroup) (r : ProSigmaQuotientTowers) (q : SurfaceProPQuotientExists) (_b1 : B1) (_b3 : B3) (_u : allProSigmaSurfaceSolutionUnique) (pl : ProSigmaSurfacePadicSubfieldCase) : MemP := by
  classical
  intro p P g hq h2 hp hg A
  have : Fact p.Prime := ⟨hq⟩
  obtain ⟨K, Ω, _, _, hK, _, _, _, _, _, M, L, hML, hM, hL, hG, hr, he⟩ := exists_complete_curve_or_double_cover P ℚ_[p] g
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  let _ : Algebra ℚ_[p] (algebraicClosure K Ω) := ((algebraMap K _).comp (algebraMap ℚ_[p] K)).toAlgebra
  have : IsScalarTower ℚ_[p] K (algebraicClosure K Ω) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨ι⟩ := nonempty_algEquiv_padicAlgClosure p K (algebraicClosure K Ω)
  have hι : Nonempty (algebraicClosure K Ω →+* Qb p) := ⟨ι.toRingEquiv.toRingHom⟩
  obtain ⟨Q, _, _, _, _, a, b, h, hS, hc, hs, hu, hn, hne, F, _, _, _, _, α, β, f, C, c1, c2, c3, c4, c5⟩ :=
    mem_core k r q p P h2 hp hg hι hML hM hL hG hr he
  have hl : Lc p ι.toRingEquiv.toRingHom := finiteDimensional_adjoin_range_algHom (B := ℚ_[p]) (ι.toAlgHom.comp (IsScalarTower.toAlgHom ℚ_[p] K _))
  obtain ⟨_, _, hSg⟩ := surfaceQuotientIsProfinite_holds p K Ω F L C g α β f h2 c1 c2 c3
  obtain ⟨⟨T, e, hT⟩, -, h3⟩ := surfaceQuotientTowerComparison_holds p K Ω F L C g α β f h2 c1 c2 c3
  obtain ⟨K1, h1, -⟩ := curve_gives_solutionSubfield_of_genusOverAlgebraicClosure prp_holds rep_holds_curveGroupHom genusOverAlgebraicClosure_holds p K Ω F L C g α β f h2 c1 c2 c3 hι T e hT M c4
  have hv : InertiaInfiniteOnSecondHomology L p a b h ι.toRingEquiv.toRingHom := fun U => ((localSurfaceQuotientCriterion_holds₂ p K Ω F L C g α β f h2 c1 c2 c3 _ hl).1
    ((surfaceQuotient_curveDescent inQ p K Ω F L C g α β f h2 c1 c2 c3 hι T e hT).2 ⟨K1, h1⟩) U).imp fun s o => ⟨o.1, fun v => o.2.1 ((c5 s 1).1 v), o.2.2⟩
  obtain ⟨B, hB⟩ := small_lift_actsOnSecondHomologyBy_cyclotomicCharacter inF inQ hSg ι T h1
  have := hL.2.2.2.1
  obtain ⟨U, hU⟩ := exists_openSubgroup_galois_fixes_finset (L := L) (B.image e)
  refine A p P K Ω Q L ∅ g a b h h2 hp hL hS hc hs hu hn rfl rfl rfl _ ⟨hl, ⟨K, _, ‹_›, intermediateField_fg_of_finiteDimensional ⊤, ⟨RingHom.id K⟩⟩,
    (pl p P K Ω Q L ∅ g a b h h2 hp hL hS hc hs hu hn _ hl).2 hv, hv, hne, U, fun s hs => ?_⟩
  obtain ⟨σ, τ, κ, o, hτ, hu⟩ := h3 T e hT s
  let σ0 := (algebraicClosure.algEquivOfAlgEquiv (s.restrictScalars K)).restrictScalars ℚ_[p]
  have hσ : ∀ c, algebraMap _ Ω (σ0.toRingEquiv c) = s.toRingEquiv (algebraMap _ Ω c) := fun _ => rfl
  rw [c5, hu, chi_eq p _ _ _ hσ]
  refine hB σ0 τ κ ⟨fun c => e.injective ?_, o.2.1, fun z hz => e.injective ((hτ z).trans (hU s hs _ (Finset.mem_image_of_mem _ hz)))⟩
  exact (hτ _).trans (((congrArg s (e.commutes c)).trans (hσ c).symm).trans (e.commutes _).symm)
end ProPGrothendieck.ProSigmaSurfaceGroups
