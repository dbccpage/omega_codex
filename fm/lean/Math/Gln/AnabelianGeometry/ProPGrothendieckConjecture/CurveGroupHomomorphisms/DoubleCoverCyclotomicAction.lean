import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.DoubleCover
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.SmallLifts
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ExtendedStatement

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField CurvesBelowTowersStatements
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
theorem small_lift_actsOnSecondHomologyBy_cyclotomicCharacter (F : InF) (Z : PadicConstantsStatements) {p : ℕ} [Fact p.Prime] {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra ℚ_[p] k]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    {g : ℕ} {a b : Fin g → (⊤ : Subgroup Q)} (hS : IsOddProPSurfaceGroup p a b) (ι : k ≃ₐ[ℚ_[p]] Qb p) (T : BranchedGaloisCover k Q) {K1} (h : T.Sol g K1) :
    ∃ B : Finset T.KK, ∀ (σ : k ≃ₐ[ℚ_[p]] k) τ κ, T.LiesOverWithActionFixing σ τ κ B → ActsOnSecondHomologyBy p a b κ (cyclotomicCharacter k p σ.toRingEquiv : ℤ_[p]ˣ) := by
  classical
  obtain ⟨U, J, e⟩ := F.bcx k (Qb p) Q ι.toRingEquiv.toRingHom T
  obtain ⟨-, B1, H⟩ := Z.auxiliary_statement_holds₄ p Q a b hS U _ (F.up k (Qb p) Q _ T U J g K1 e h)
  obtain ⟨B, c, hB⟩ := exists_finsets_fixing_finset_constantExtension e B1
  refine ⟨B ∪ c.image fun x => algebraMap k T.KK (ι.symm x), fun σ τ κ o => ?_⟩
  let s : padicAbsGaloisGroup p := (ι.symm.trans σ).trans ι
  have hs : ∀ c, ι.toRingEquiv.toRingHom (σ.toRingEquiv c) = s.toRingEquiv (ι.toRingEquiv.toRingHom c) := fun c => by
    show ι (σ c) = ι (σ (ι.symm (ι c)))
    rw [ι.symm_apply_apply]
  obtain ⟨t, ot, ht⟩ := exists_lift_constantExtension_of_lift (F.gluing₂ k (Qb p) Q) e σ.toRingEquiv s.toRingEquiv hs o
  rw [← chi_eq p _ σ.toRingEquiv s.toRingEquiv hs]
  refine (H s t κ ⟨ot.1, ot.2.1, hB t (fun z hz => by rw [ht, o.2.2 z (by simp [hz])]) fun x hx => ?_⟩).2
  have h1 := e.cst (ι.symm x)
  have h2 : ι.toRingEquiv.toRingHom (ι.symm x) = x := ι.apply_symm_apply x
  rw [h2] at h1
  rw [← h1, ht, o.2.2 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))]
theorem exists_openSubgroup_galois_fixes_finset {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] [Algebra.IsAlgebraic L Ω] (S : Finset Ω) :
    ∃ U : OpenSubgroup (Ω ≃ₐ[L] Ω), ∀ s ∈ U, ∀ x ∈ S, s x = x :=
  ⟨⟨fixingSubgroup _ (S : Set Ω), Subgroup.isOpen_of_mem_nhds _ (g := 1)
    ((mem_nhds_one_galois_iff_exists_finset _).2 ⟨S, fun _ h => (_root_.mem_fixingSubgroup_iff _).2 h⟩)⟩, fun _ hs => (_root_.mem_fixingSubgroup_iff _).1 hs⟩
theorem nonempty_algEquiv_padicAlgClosure (p : ℕ) [Fact p.Prime] (K k : Type) [Field K] [Field k] [IsAlgClosed k] [Algebra ℚ_[p] K] [Algebra K k] [Algebra ℚ_[p] k]
    [IsScalarTower ℚ_[p] K k] [FiniteDimensional ℚ_[p] K] [Algebra.IsAlgebraic K k] : Nonempty (k ≃ₐ[ℚ_[p]] Qb p) :=
  have : IsAlgClosure ℚ_[p] k := ⟨inferInstance, Algebra.IsAlgebraic.trans ℚ_[p] K _⟩
  ⟨IsAlgClosure.equiv ℚ_[p] _ _⟩
theorem doubleCoverCyclotomicAction_of_curveWithDoubleCover (F : InF) (Z : PadicConstantsStatements) (_H : ConstantDescentStatements) (hk : allMaximalProPQuotientType) (hb : CurvesBelowTowersStatements.CurveTowerComparison) (hp : CurvesBelowTowersStatements.CompleteQuotientIsProP) (_hl : RestrictionToConstantsOpenSurjective) (hn : CurveWithDoubleCoverExists) (b0 : SurfaceQuotientIsProfinite) (b1 : SurfaceQuotientTowerComparison)
    (ha : CurvesBelowTowersStatements.B3A) : SubPadicHypothesesMetProperly := by
  classical
  intro p g hq h2 hg A
  have : Fact p.Prime := ⟨hq⟩
  obtain ⟨K, Ω, _, _, hK, _, _, _, _, _, M, L, hML, hM, hL, hG, hr⟩ := hn ℚ_[p] g
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  let _ : Algebra ℚ_[p] (algebraicClosure K Ω) := ((algebraMap K _).comp (algebraMap ℚ_[p] K)).toAlgebra
  have : IsScalarTower ℚ_[p] K (algebraicClosure K Ω) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨ι⟩ := nonempty_algEquiv_padicAlgClosure p K (algebraicClosure K Ω)
  have hι : Nonempty (algebraicClosure K Ω →+* Qb p) := ⟨ι.toRingEquiv.toRingHom⟩
  obtain ⟨Q, _, _, _, _, a, b, h, hS, hQ, hC, hne⟩ := im_core F hk hb hp p h2 hg hι hML hM hL hG hr
  obtain ⟨_, _, hSg⟩ := b0 p K Ω Q L ∅ g a b h h2 hL hS hQ
  obtain ⟨⟨T, e, hT⟩, -, h3⟩ := b1 p K Ω Q L ∅ g a b h h2 hL hS hQ
  obtain ⟨K1, h1, -⟩ := ha p K Ω Q L ∅ g a b h h2 hL hS hQ hι T e hT M hC
  obtain ⟨B, hB⟩ := small_lift_actsOnSecondHomologyBy_cyclotomicCharacter F Z hSg ι T h1
  have := hL.2.2.2.1
  obtain ⟨U, hU⟩ := exists_openSubgroup_galois_fixes_finset (L := L) (B.image e)
  refine hne (A p K Ω Q L ∅ g a b h h2 hL hS hQ rfl rfl ⟨K, _, ‹_›, intermediateField_fg_of_finiteDimensional ⊤, ⟨RingHom.id K⟩⟩ ⟨U, fun s hs => ?_⟩)
  obtain ⟨σ, τ, κ, o, hτ, hu⟩ := h3 T e hT s
  let σ0 := (algebraicClosure.algEquivOfAlgEquiv (s.restrictScalars K)).restrictScalars ℚ_[p]
  have hσ : ∀ c, algebraMap _ Ω (σ0.toRingEquiv c) = s.toRingEquiv (algebraMap _ Ω c) := fun _ => rfl
  rw [hu, chi_eq p _ _ _ hσ]
  refine hB σ0 τ κ ⟨fun c => e.injective ?_, o.2.1, fun z hz => e.injective ((hτ z).trans (hU s hs _ (Finset.mem_image_of_mem _ hz)))⟩
  exact (hτ _).trans (((congrArg s (e.commutes c)).trans (hσ c).symm).trans (e.commutes _).symm)
end ProPGrothendieck
