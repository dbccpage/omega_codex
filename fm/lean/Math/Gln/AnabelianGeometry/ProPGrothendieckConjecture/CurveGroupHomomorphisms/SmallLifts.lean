import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.TowerMapDescent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.SmallAutomorphisms

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
section
variable {k k' Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']
  [Group Q] [TopologicalSpace Q] {ι : k →+* k'} {T : BranchedGaloisCover k Q} {U : BranchedGaloisCover k' Q} {J : T.KK →+* U.KK}

theorem exists_finsets_fixing_element_constantExtension (e : T.Ext ι U J) (y : U.KK) : ∃ (B0 : Finset T.KK) (c : Finset k'), ∀ f : RingAut U.KK,
    (∀ z ∈ B0, f (J z) = J z) → (∀ x ∈ c, f (algebraMap k' _ x) = algebraMap k' _ x) → f y = y := by
  classical
  have hy : y ∈ adjoin k' (Set.range J) := e.gen ▸ mem_top
  induction hy using adjoin_induction with
  | mem x hx => obtain ⟨z, rfl⟩ := hx; exact ⟨{z}, ∅, fun f h _ => h z (Finset.mem_singleton_self z)⟩
  | algebraMap c => exact ⟨∅, {c}, fun f _ h => h c (Finset.mem_singleton_self c)⟩
  | add x y _ _ hx hy =>
    obtain ⟨B, c, h⟩ := hx
    obtain ⟨B', c', h'⟩ := hy
    refine ⟨B ∪ B', c ∪ c', fun f h1 h2 => ?_⟩
    rw [Finset.forall_mem_union] at h1 h2
    rw [map_add, h f h1.1 h2.1, h' f h1.2 h2.2]
  | inv x _ hx =>
    obtain ⟨B, c, h⟩ := hx
    exact ⟨B, c, fun f h1 h2 => by rw [map_inv₀, h f h1 h2]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨B, c, h⟩ := hx
    obtain ⟨B', c', h'⟩ := hy
    refine ⟨B ∪ B', c ∪ c', fun f h1 h2 => ?_⟩
    rw [Finset.forall_mem_union] at h1 h2
    rw [map_mul, h f h1.1 h2.1, h' f h1.2 h2.2]

theorem exists_small_lift_constantExtension (hg : LinearDisjointnessGluing k k' Q) (e : T.Ext ι U J) (B : Finset U.KK) : ∃ (B0 : Finset T.KK) (c : Finset k'),
    ∀ (σ0 : k ≃+* k) (σ : k' ≃+* k') τ κ, T.LiesOverWithActionFixing σ0 τ κ B0 → (∀ x, ι (σ0 x) = σ (ι x)) → (∀ x ∈ c, σ x = x) →
      ∃ τ', U.LiesOverWithActionFixing σ τ' κ B := by
  classical
  choose B0 c h using exists_finsets_fixing_element_constantExtension e
  refine ⟨B.biUnion B0, B.biUnion c, fun σ0 σ τ κ ho hι hc => ?_⟩
  obtain ⟨f, ⟨h4, h5⟩, -⟩ := (hg ι T T U U J J e e).1 (τ : T.KK →+* T.KK) σ0 σ ho.1 hι
  have h4 : ∀ z, f (J z) = J (τ z) := h4
  have hs : Function.Surjective f := fun y => by
    have hy : y ∈ adjoin k' (Set.range J) := e.gen ▸ mem_top
    change y ∈ f.fieldRange
    induction hy using adjoin_induction with
    | mem x hx => obtain ⟨z, rfl⟩ := hx; exact ⟨J (τ.symm z), by rw [h4, RingEquiv.apply_symm_apply]⟩
    | algebraMap x => exact ⟨algebraMap k' _ (σ.symm x), by rw [h5, RingEquiv.apply_symm_apply]⟩
    | add x y _ _ hx hy => exact add_mem hx hy
    | inv x _ hx => exact inv_mem hx
    | mul x y _ _ hx hy => exact mul_mem hx hy
  refine ⟨RingEquiv.ofBijective f ⟨f.injective, hs⟩, h5, fun d z => ?_, fun y hy => h y _ (fun z hz => ?_) fun x hx => ?_⟩
  · refine th_ext e (f.comp (U.af d : U.KK →+* U.KK)) ((U.af (κ d) : U.KK →+* U.KK).comp f) (fun z => ?_) (fun x => ?_) z
    · change f (U.af d (J z)) = U.af (κ d) (f (J z))
      rw [← e.eqv, h4, h4, ho.2.1, e.eqv]
    · change f (U.af d _) = U.af (κ d) (f _)
      rw [U.lin.1, h5, U.lin.1]
  · change f _ = _
    rw [h4, ho.2.2 z (Finset.mem_biUnion.2 ⟨y, hy, hz⟩)]
  · change f _ = _
    rw [h5, hc x (Finset.mem_biUnion.2 ⟨y, hy, hx⟩)]
end

theorem exists_openSubgroup_fixing_finset₂ {F E : Type} [Field F] [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] (S : Finset E) :
    ∃ U : OpenSubgroup (E ≃ₐ[F] E), ∀ s ∈ U, ∀ x ∈ S, s x = x := by
  have : FiniteDimensional F (adjoin F (S : Set E)) :=
    finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  exact ⟨⟨_, (adjoin F (S : Set E)).fixingSubgroup_isOpen⟩, fun s hs x hx =>
    (mem_fixingSubgroup_iff _ _).1 hs x (subset_adjoin _ _ hx)⟩

section
variable {K Ω Q : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {L : IntermediateField K Ω} [Group Q]
  [TopologicalSpace Q] [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)] {C : Set (ValuationSubring L)}
  {T : BranchedGaloisCover (algebraicClosure K Ω) Q} {e : T.KK →ₐ[algebraicClosure K Ω] Ω} {P : (Ω ≃ₐ[L] Ω) → MulAut Q → Prop}

omit [CharZero K] [IsAlgClosed Ω] in
theorem small_lift_of_small_galois_element (hc : Cv L C) (hb : ∀ s : Ω ≃ₐ[L] Ω, ∃ σ τ κ, T.LiesOverWithActionFixing σ τ κ ∅ ∧ (∀ z, e (τ z) = s (e z)) ∧ P s κ)
    (B : Finset T.KK) : ∃ U : OpenSubgroup (Ω ≃ₐ[L] Ω), ∀ s ∈ U, ∃ σ τ κ, T.LiesOverWithActionFixing σ τ κ B ∧
      (∀ x : algebraicClosure K Ω, s (x : Ω) = (σ x : Ω)) ∧ P s κ := by
  classical
  have := hc.2.2.2.1
  obtain ⟨U, hU⟩ := exists_openSubgroup_fixing_finset₂ (F := L) (B.image e)
  refine ⟨U, fun s hs => ?_⟩
  obtain ⟨σ, τ, κ, ho, h1, h2⟩ := hb s
  refine ⟨σ, τ, κ, ⟨ho.1, ho.2.1, fun z hz => e.toRingHom.injective ?_⟩, fun x => ?_, h2⟩
  · exact (h1 z).trans (hU s hs _ (Finset.mem_image_of_mem _ hz))
  · have := h1 (algebraMap _ _ x)
    rw [ho.1, e.commutes, e.commutes] at this
    exact this.symm

theorem smallLift_key (hl : RestrictionToConstantsOpenSurjective) (hc : Cv L C) (hb : ∀ s : Ω ≃ₐ[L] Ω, ∃ σ τ κ, T.LiesOverWithActionFixing σ τ κ ∅ ∧ (∀ z, e (τ z) = s (e z)) ∧ P s κ)
    (U0 : OpenSubgroup (Ω ≃ₐ[L] Ω)) (B : Finset T.KK) : ∃ c : Finset (algebraicClosure K Ω),
    ∀ σ : algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω, (∀ x ∈ c, σ x = x) → ∃ s ∈ U0,
      (∀ x : algebraicClosure K Ω, s (x : Ω) = (σ x : Ω)) ∧ ∃ τ κ, T.LiesOverWithActionFixing σ τ κ B ∧ P s κ := by
  obtain ⟨U, hU⟩ := small_lift_of_small_galois_element hc hb B
  obtain ⟨c, h⟩ := (hl K Ω L C hc).2.2.2.2 (U0 ⊓ U)
  refine ⟨c, fun σ hσ => ?_⟩
  obtain ⟨s, hs, h1⟩ := h σ hσ
  rw [OpenSubgroup.mem_inf] at hs
  obtain ⟨σ', τ, κ, ho, h2, h3⟩ := hU s hs.2
  obtain rfl : σ' = σ := funext fun x => Subtype.ext ((h2 x).symm.trans (h1 x))
  exact ⟨s, hs.1, h1, τ, κ, ho, h3⟩

theorem tower_stable_of_cyclotomicCharacter_relation (p : ℕ) [Fact p.Prime] (hl : RestrictionToConstantsOpenSurjective) (hc : Cv L C)
    (hb : ∀ s : Ω ≃ₐ[L] Ω, ∃ σ τ κ, T.LiesOverWithActionFixing σ τ κ ∅ ∧ (∀ z, e (τ z) = s (e z)) ∧ P s κ)
    (U0 : OpenSubgroup (Ω ≃ₐ[L] Ω)) {R : ℤ_[p]ˣ → MulAut Q → Prop}
    (hR : ∀ s ∈ U0, ∀ κ, P s κ → R (cyclotomicCharacter Ω p s.toRingEquiv) κ) : T.SmallAutomorphismsLiftToTowers p T K R := by
  classical
  intro B B'
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  obtain ⟨c, h⟩ := smallLift_key hl hc hb U0 (B ∪ B')
  refine ⟨c, fun σ hσ => ?_⟩
  obtain ⟨s, hs, h0, τ, κ, ⟨h1, h2, h4⟩, h5⟩ := h σ hσ
  refine ⟨τ, τ, κ, ⟨h1, h2, fun z hz => h4 z (Finset.mem_union_left _ hz)⟩,
    ⟨h1, h2, fun z hz => h4 z (Finset.mem_union_right _ hz)⟩, ?_⟩
  rw [← CurvesBelowTowersStatements.chi_eq p (algebraMap (algebraicClosure K Ω) Ω) σ.toRingEquiv s.toRingEquiv fun x => (h0 x).symm]
  exact hR s hs κ h5
end

theorem localSurfaceQuotientCriterion_of_curveDescent (F : InF) (Z : PadicConstantsStatements) (H : ConstantDescentStatements) (b0 : SurfaceQuotientIsProfinite) (b1 : SurfaceQuotientTowerComparison) (b3 : SurfaceQuotientCurveDescent) (hl : RestrictionToConstantsOpenSurjective) : LocalSurfaceQuotientCriterion := by
  classical
  intro p _ K Ω Q _ _ _ _ _ L C _ _ _ _ g a b h hp hc hf hq ι hι
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨i1, i2, hs⟩ := b0 p K Ω Q L C g a b h hp hc hf hq
  obtain ⟨⟨T, e, hr⟩, -, hb⟩ := b1 p K Ω Q L C g a b h hp hc hf hq
  have hb := hb T e hr
  rw [b3 p K Ω Q L C g a b h hp hc hf hq ⟨ι⟩ T e hr]
  obtain ⟨U, J, hE⟩ := F.bcx _ (Qb p) Q ι T
  constructor
  · rintro ⟨K1, h1⟩ U0
    obtain ⟨B, hB⟩ := (Z.auxiliary_statement_holds₄ p Q _ _ hs U _ (F.up _ _ Q ι T U J g K1 hE h1)).2
    obtain ⟨B0, c1, hg⟩ := exists_small_lift_constantExtension (F.gluing₂ _ (Qb p) Q) hE B
    obtain ⟨c2, h2⟩ := smallLift_key hl hc hb U0 B0
    have := hι
    unfold Lc at this
    obtain ⟨c3, h3⟩ := exists_finset_fixes_imp_fixes_intermediateField (adjoin ℚ_[p] (Set.range fun c : K => ι (algebraMap K _ c)))
    obtain ⟨σ, hσ, hx, hne⟩ := (Z.ine p).2 (c1 ∪ (c2.image ι ∪ c3))
    rw [Finset.forall_mem_union, Finset.forall_mem_union] at hx
    obtain ⟨σ0, h0⟩ := exists_algEquiv_restrict_algebraicClosure (K := K) ι σ.toRingEquiv fun x => h3 σ hx.2.2 _ (subset_adjoin _ _ ⟨x, rfl⟩)
    obtain ⟨s, hsU, h4, τ, κ, ho, h5⟩ := h2 σ0 fun x hx' =>
      ι.injective ((h0 x).trans (hx.2.1 _ (Finset.mem_image_of_mem _ hx')))
    obtain ⟨τ', h6⟩ := hg σ0.toRingEquiv σ.toRingEquiv τ κ ho h0 hx.1
    refine ⟨s, hsU, fun h7 => hne (Units.ext (CharacterOnH2FromWeights.SecondHomologyWeight.wt_by_uniq p hs.2.2 (hB σ τ' κ h6).2 ((h5 1).1 h7))),
      σ, ((Z.ine p).1 σ).1 hσ, fun x y hy => ?_⟩
    obtain rfl : y = σ0 x := Subtype.ext (hy.trans (h4 x))
    exact h0 x
  · intro hv
    have hm : T.Mvd p (tp a) (tp b) ι := fun B => by
      obtain ⟨U0, h0⟩ := small_lift_of_small_galois_element hc hb B
      obtain ⟨s, hsU, h1, σ, h2, h3⟩ := hv U0
      obtain ⟨σ0, τ, κ, ho, h4, h5⟩ := h0 s hsU
      exact ⟨σ, σ0, τ, κ, ((Z.ine p).1 σ).2 h2, fun x => h3 x _ (h4 x).symm, ho, fun h6 => h1 ((h5 1).2 h6)⟩
    obtain ⟨g1, g2⟩ := H.bst p _ Q _ _ K hs ι T T U U J J (Tr p) hι hE hE
    obtain ⟨K1, h1⟩ := Z.loc p Q _ _ hs U (g1 (tower_stable_of_cyclotomicCharacter_relation p hl hc hb ⊤ fun _ _ _ _ => trivial)) (g2 hm)
    exact F.dn _ (Qb p) Q ι T U J g hE ⟨K1, h1, fun K3 h3 => Z.unq p (Qb p) Q _ _ hs ⟨RingHom.id _⟩ U K3 K1 h3 h1⟩
end ProPGrothendieck
