import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CocyclePaths.Steps.Directions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CocyclePaths.ComponentPath.Construction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.DeckGroupFaithful

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule Filter
theorem g7_C {p : ℕ} [Fact p.Prime] {U O : Type} [Group U] [Group O] [TopologicalSpace U] [TopologicalSpace O] [IsTopologicalGroup U] {j : O →* U} (bf : BoundedFunctionRingProperties) (f1 : HasFreeFiniteRankHomology p U) (cj : Continuous j)
    (hζ : ∀ ζ : Pt p U, ζ.comp j = 1 → ζ ∈ FiniteOrderCharacters₂ p U ∧ ζ ^ p ^ 1 = 1) {M : Set (U → U)} {N : Set (O → O)} (hM : consistsOfCharacterFixingHoms p M) (hN : consistsOfCharacterFixingHoms p N) {n : ℕ} {x : Fin n → O} {v : Fin n → Pt p U → U → ℂ_[p]} {σ : Fin n → Fin n → Pt p (U × U) → O → ℂ_[p]}
    {t : Fin n → Pt p (U × U) → End ℂ_[p] (O → ℂ_[p])} (e : ∀ i, (∀ a y, (σ i a · y) ∈ BoundedCharacterFunctions p _) ∧ ∀ Ψ c, t i Ψ c = ∑ a, c (x a) • σ i a Ψ) (th : HoldsOffThinSet fun Ψ : Pt p (U × U) => ∀ ψ χ, ψ = Ψ.comp (.inl _ _) → χ = (Ψ.comp (.inr _ _)).comp j →
      (∀ i, v i ψ ∈ ContinuousTwistedCocycles ψ ∧ t i Ψ ∈ DirectionSteps N (ψ.comp j) χ (v i ψ ∘ j)) ∧ ∀ w ∈ ContinuousTwistedCocycles ψ, DirectionSteps N (ψ.comp j) χ (w ∘ j) ⊆ ↑((ContinuousTwistedCocycles χ).compatibleMaps ⊥ ⊔ span ℂ_[p] (Set.range (t · Ψ))))
    {P : Pt p U → Prop} {P' : Pt p U → Pt p U → Prop} (H₃ : holdsOffThinPairs fun ψ χ => P' ψ χ ∧ P ψ)
    (H₄ : HoldsAtGeneralFiniteOrderPoints fun χ : Pt p U => ∀ W, TwistedCoboundaries (χ.comp j) ≤ W → W ≤ ContinuousTwistedCocycles (χ.comp j) → (∀ ζ : Pt p U, ζ.comp j = 1 → ∀ a ∈ GenericPathSpace N j χ (χ * ζ), ∀ c ∈ W, a c ∈ W) → W = TwistedCoboundaries (χ.comp j) ∨ W = ContinuousTwistedCocycles (χ.comp j))
    {h : ℕ} (gt : ∀ R : Pt p (Fin h → U) → Prop, HoldsAtGeneralFiniteOrderPoints R → ∀ᶠ n in atTop, ∃ Ψ ∈ FiniteOrderCharacters₂ p _, R Ψ ∧ Ψ ^ p ^ n = 1 ∧ ∀ ζ ∈ FiniteOrderCharacters₂ p U, ζ ^ p ^ n = 1 → ζ ∈ Submonoid.closure (Set.range fun i => Ψ.comp (MonoidHom.mulSingle (fun _ => U) i)))
    (pr : ∀ ψ ω : Pt p O, Continuous ψ → Continuous ω → ∀ y, ψ y * ω y ≠ 1 → ∀ v ∈ ContinuousTwistedCocycles ψ, ∀ c ∈ ContinuousTwistedCocycles ω, ∃ s, IsCupProductPrimitive₂ ψ ω v c s) {y : O} {ψ₀ : Pt p U} (c₀ : Continuous ψ₀) (n₀ : ψ₀ (j y) ≠ 1) {h' : ℕ} (h2 : 2 ≤ h')
    (kz : ∀ Ψ : ContinuousCharacterPoint p U, (∀ s ∈ CocycleSectionsAlongFamily ((uc p U).comp j), vl Ψ ∘ s ∈ ContinuousTwistedCocycles (Ψ.1.comp j)) ∧ (Ψ.1.comp j ≠ 1 → ContinuousTwistedCocycles (Ψ.1.comp j) = span _ ((vl Ψ ∘ ·) '' (CocycleSectionsAlongFamily ((uc p U).comp j) : Set (O → Br p U))) ∧ finrank ℂ_[p] (ContinuousTwistedCocycles (Ψ.1.comp j)) = 2 * h' - 1)) :
    ∃ n ≠ 0, ∃ (T : Finset (Pt p U)) (v : Pt p U → U → ℂ_[p]) (A : Fa p U), (∀ ψ ∈ T, ψ ∈ FiniteOrderCharacters₂ p U ∧ ψ ^ p ^ n = 1 ∧ IsLeast {W | IsStableCocycleSubmodule M ψ W ∧ v ψ ∈ W} (A ψ) ∧ P ψ ∧ (∀ ψ' ∈ T, ψ' ≠ ψ → P' ψ ψ') ∧
      ∀ ζ : Pt p U, ζ.comp j = 1 → HoldsOffThinSet fun χ => P' χ (χ * ψ * ζ)) ∧ HoldsOffThinSet fun χ : Pt p U => ∀ L : Fa p O, (∀ ζ ∈ FiniteOrderCharacters₂ p U, ζ ^ p ^ n = 1 → IsStableCocycleSubmodule N ((χ * ζ).comp j) (L ((χ * ζ).comp j)) ∧ ∀ ψ ∈ T, HasInvariantPrimitives N (ψ.comp j) ((χ * ζ).comp j)
        ((A ψ).map (LinearMap.funLeft _ _ j)) (TwistedCoboundaries ((χ * ζ).comp j)) (L ((χ * ζ).comp j)) (L ((ψ * (χ * ζ)).comp j))) →
        (∀ ζ ∈ FiniteOrderCharacters₂ p U, ζ ^ p ^ n = 1 → L ((χ * ζ).comp j) = TwistedCoboundaries ((χ * ζ).comp j)) ∨ ∀ ζ ∈ FiniteOrderCharacters₂ p U, ζ ^ p ^ n = 1 → L ((χ * ζ).comp j) = ContinuousTwistedCocycles ((χ * ζ).comp j) := by
  have := f1.1
  have f2 := (hasFreeFiniteRankHomology_prod_and_pi f1 f1).1
  have := isDomain_boundedFunctionRing f2
  have ne : HoldsOffThinSet fun χ : Pt p U => χ.comp j ≠ 1 := ⟨_, sub_mem (character_apply_mem_boundedFunctions (j y)) (character_apply_mem_boundedFunctions 1), ⟨ψ₀, trivial, c₀, by simpa [sub_eq_zero] using n₀⟩, fun ψ _ _ o q => o (by simp [show ψ (j y) = 1 from DFunLike.congr_fun q y])⟩
  have R : holdsOffThinPairs fun δ π : Pt p U => isCocyclePreservingStep j (fun i δ π => t i (δ.coprod π)) δ π ∧ (∀ i, v i δ ∈ ContinuousTwistedCocycles δ ∧ t i (δ.coprod π) ∈ DirectionSteps N (δ.comp j) (π.comp j) (v i δ ∘ j)) ∧
      ∀ w ∈ ContinuousTwistedCocycles δ, DirectionSteps N (δ.comp j) (π.comp j) (w ∘ j) ⊆ ↑((ContinuousTwistedCocycles (π.comp j)).compatibleMaps ⊥ ⊔ span ℂ_[p] (Set.range fun i => t i (δ.coprod π))) := by
    refine holdsOffThinSubset_mono (Th_and_of_isDomain th (Th_and_of_isDomain (holdsOffThinSet_comp_of_surjective₂ f2 isAffineDiscMap_comp_inr (fun ψ c => ⟨ψ.coprod ψ, c.fst'.mul c.snd', by simp⟩) ne) (holdsOffThinSet_comp_of_surjective₂ f2 (isAffineDiscMap_comp_inl.ml isAffineDiscMap_comp_inr) (fun ψ c => ⟨ψ.coprod 1, c.fst'.mul continuous_const, by simp⟩) ne))) fun Ψ _ c ⟨q, n1, n2⟩ => ?_
    obtain ⟨q1, q2⟩ := q _ _ rfl rfl
    simp only [isCocyclePreservingStep, MonoidHom.coprod_unique]
    refine ⟨⟨n1, fun i => ?_⟩, q1, q2⟩
    have c1 := (isAffineDiscMap_comp_inl.ct c).comp cj
    have c2 := (isAffineDiscMap_comp_inr.ct c).comp cj
    have s : v i (Ψ.comp (.inl _ _)) ∘ j ∈ ContinuousTwistedCocycles ((Ψ.comp (.inl _ _)).comp j) := mem_continuousTwistedCocycles_iff₂.2 ⟨(mem_continuousTwistedCocycles_iff₂.1 (q1 i).1).1.comp cj, fun a b => by simp [(mem_continuousTwistedCocycles_iff₂.1 (q1 i).1).2]⟩
    obtain ⟨w1, w2, -⟩ := directionStep_properties hN c1 c2 s (q1 i).2
    exact ⟨fun c m => w1 c m ((DFunLike.ne_iff.1 n2).elim fun y o => pr _ _ c1 c2 y o _ s c m), fun c m => (w2 c m).symm ▸ zero_mem _⟩
  choose φ p1 p2 using fun (s : CocycleSectionsAlongFamily ((uc p U).comp j)) y => exists_boundedFunction_eq_value (s.1 y)
  have s2 : ∀ χ : Pt p U, Continuous χ → (∀ i, (φ i · χ) ∈ ContinuousTwistedCocycles (χ.comp j)) ∧ TwistedCoboundaries (χ.comp j) ≤ ContinuousTwistedCocycles (χ.comp j) ∧ (χ.comp j ≠ 1 →
      ContinuousTwistedCocycles (χ.comp j) ≤ span ℂ_[p] (Set.range fun i y => φ i y χ) ∧ finrank ℂ_[p] (ContinuousTwistedCocycles (χ.comp j)) = 2 * h' - 4 + 3) := fun χ c => by
    obtain ⟨k1, k2⟩ := kz ⟨χ, c⟩
    simp only [show ∀ i y, φ i y χ = _ from fun i y => p2 i y ⟨χ, c⟩]
    exact ⟨fun i => k1 _ i.2, coboundaries_le_cocycles₄ (c.comp cj), fun o => ⟨(k2 o).1.le.trans (span_mono (by rintro _ ⟨s, m, rfl⟩; exact ⟨⟨s, m⟩, rfl⟩)), (k2 o).2.trans (by omega)⟩⟩
  have ho : ∀ (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V] (α β : Pt p V → Pt p U), HasFreeFiniteRankHomology p V → isAffineDiscMap α → isAffineDiscMap β → ∀ i, preservesBoundedSections fun Ψ => t i ((α Ψ).coprod (β Ψ)) := fun V _ _ _ α β f s s' i c m y => by
    simp only [(e i).2, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact sum_fun_mem_subring (S := boundedFunctionSubring p V) (f := fun a Ψ => c Ψ (x a) * σ i a ((α Ψ).coprod (β Ψ)) y) fun a => mul_mem_boundedFunctions (m (x a)) ((s.pr s').bf f ((e i).1 a y))
  obtain ⟨χ, c, n1, ir⟩ := isIrreducibleBetween_characterLoop_stepOperatorProduct bf f1 hζ (t := fun i δ π => t i (δ.coprod π)) (holdsOffThinSubset_mono R fun _ _ _ o => ⟨o.1, o.2.2⟩) H₄
  obtain ⟨i₀, a1⟩ := exists_step_not_mem_coboundaries f1 (fun i χ y => φ i y χ) p1 s2 ho c n1 ir
  obtain ⟨J, S, _, c', k', ι, D, d0, d1, d2, d3⟩ := g7_A2 f1 hζ (fun i χ y => φ i y χ) p1 s2 ho c n1 ir
  exact eq_coboundaries_or_eq_cocycles_on_torsion_translates bf f1 cj hζ hM hN v (holdsOffThinSubset_mono R fun _ _ _ o => ⟨o.1, o.2.1⟩) H₃ ne gt a1 d0 d1 d2 d3
theorem cocyclePathSteps_of_torsionBases (bf : BoundedFunctionRingProperties) (gt : TorsionBasesOffWalls) (dd : NoCommonConstituentGeneralPairs) (cy : BoundedStepsSpanAndReadSplittings) (tb : LoopsPreserveNoProperSubspace) : G7 := by
  intro p hp Q _ _ _ _ _ _ g a b G₀ p2 hQ h3 h4 h5 E _ _ _ _ κ h6 h7 U h8 h9 O le hO a2 ph si O₀ d₀ cr₀
  obtain ⟨O₁, d₁, cr₁, H₁⟩ := cy p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U h8 h9 O le hO a2
  obtain ⟨O₃, d₃, cr₃, H₃⟩ := dd p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U h8 h9 O le hO a2
  obtain ⟨O₄, d₄, cr₄, H₄⟩ := tb p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U h8 h9 O le hO a2
  obtain ⟨_, gt⟩ := gt p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U h8 h9 U le_rfl h9.1
  obtain ⟨h, x', χ', u'⟩ := universalStatement_holds p Q g a b G₀ p2 hQ h3 h4 h5 U h9.1
  obtain ⟨f1, f2, f3⟩ := kf_holds p Q g a b G₀ p2 hQ h3 h4 h5 U U h9.1 h9.1
  have := f1.1
  have oO : IsOpen (O : Set Q) := by
    obtain ⟨V, o, ph⟩ := exists_isOpen_frattini u'.2.1
    refine Subgroup.isOpen_mono (H₁ := V.map U.subtype) ?_ (h9.1.isOpenMap_subtype_val _ o)
    rintro _ ⟨y, m, rfl⟩
    exact (hO _).2 ⟨y.2, fun f k => ph (.mk' (fun y => .ofAdd (f y)) fun u v => congrArg Multiplicative.ofAdd (k.2.2 _ u.2 _ v.2)) (continuous_ofAdd.comp (k.1.comp continuous_subtype_val)) m⟩
  obtain ⟨O₂, l, cr₂⟩ := exists_characteristic_le_of_isProPSurfaceGroup hQ h3 O oO
  obtain ⟨O', cr', l0, l1, l2, l3, l4⟩ : ∃ O', MarkedSurfaceGroups.IsOpenCharacteristicSubgroup O' ∧ O' ≤ O₀ ∧ O' ≤ O₁ ∧ O' ≤ O₂ ∧ O' ≤ O₃ ∧ O' ≤ O₄ := ⟨_, cr_inf₂ cr₀ (cr_inf₂ cr₁ (cr_inf₂ cr₂ (cr_inf₂ cr₃ cr₄))), by simp only [← le_inf_iff, le_refl]⟩
  obtain ⟨d, e0, e1, e3, e4⟩ : ∃ d, d₀ ≤ d ∧ d₁ ≤ d ∧ d₃ ≤ d ∧ d₄ ≤ d := ⟨d₀ + d₁ + d₃ + d₄, by omega⟩
  obtain ⟨n, x, v, σ, t, e, th⟩ := H₁ O' l1 d e1 cr'
  replace H₃ := H₃ O' l3 d e3 cr'
  replace H₄ := H₄ O' l4 d e4 cr' ph si
  have hN : ∀ W ≤ U, IsOpen (W : Set Q) → O' ≤ W → consistsOfCharacterFixingHoms p (rs (dr (HomologyTrivialStabilizer p κ.range O') d) W) := fun W w o w' k m => by
    obtain ⟨k1, -, k2⟩ := (deepGroupProperties_holds p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U h8 h9 W w o).2 O' w' cr'
    obtain ⟨r, er, hr⟩ := k2 _ ((dr_le_self d).trans k1)
    obtain ⟨k, rfl⟩ := er.le m
    exact ⟨(hr k).1, map_mul (r k), (hr k).2.2⟩
  have hM := hN U le_rfl h9.1 (l2.trans (l.trans le))
  replace hN := hN O le oO (l2.trans l)
  have hζ : ∀ ζ : Pt p U, ζ.comp (Subgroup.inclusion le) = 1 → ζ ∈ FiniteOrderCharacters₂ p U ∧ ζ ^ p ^ 1 = 1 := fun ζ o => by
    have q : O.subgroupOf U ≤ ζ.ker := fun y m => MonoidHom.mem_ker.2 (DFunLike.congr_fun o ⟨y, m⟩)
    refine ⟨mem_finiteOrderCharacters_of_isOpen_le_ker (oO.preimage continuous_subtype_val) q, MonoidHom.ext fun y => ?_⟩
    rw [pow_one, MonoidHom.pow_apply, ← map_pow]
    refine q ((hO _).2 ⟨(y ^ p).2, fun f k => ?_⟩)
    simpa using congrArg Multiplicative.toAdd (map_pow (MonoidHom.mk' (fun y : U => Multiplicative.ofAdd (f y)) fun u v => congrArg Multiplicative.ofAdd (k.2.2 _ u.2 _ v.2)) y p)
  obtain ⟨h', z, θ, u⟩ := universalStatement_holds p Q g a b G₀ p2 hQ h3 h4 h5 O oO
  have ub := ub_of_uv hQ u
  have cj : Continuous (Subgroup.inclusion le) := continuous_subtype_val.subtype_mk _
  obtain ⟨J, -, k⟩ := primitivesFromValuesAndPairing_holds p Q g a b G₀ p2 hQ h3 h4 h5 O _ z θ (O × O) u (kf_holds p Q g a b G₀ p2 hQ h3 h4 h5 O O oO oO).2.1 ((uc p _).comp (.inl _ _)) ((uc p _).comp (.inr _ _))
    ⟨(·, 1), 1, by fun_prop, .const 1, fun _ _ => (mul_one _).symm⟩ ⟨(1, ·), 1, by fun_prop, .const 1, fun _ _ => (mul_one _).symm⟩
  have pr : ∀ ψ ω : Pt p O, Continuous ψ → Continuous ω → ∀ y, ψ y * ω y ≠ 1 → ∀ v ∈ ContinuousTwistedCocycles ψ, ∀ c ∈ ContinuousTwistedCocycles ω, ∃ s, IsCupProductPrimitive₂ ψ ω v c s := fun ψ ω cψ cω y n v s c t => by
    replace k := (k ⟨ψ.coprod ω, cψ.fst'.mul cω.snd'⟩ ψ ω (ψ.coprod_comp_inl ω).symm (ψ.coprod_comp_inr ω).symm).1 v s c t
    obtain ⟨i, hi⟩ : ∃ i, ψ (z i) * ω (z i) - 1 ≠ 0 := not_forall.1 fun q => n (mem_closed_subgroup_of_generators_mem₄ ub (ψ * ω).ker (isClosed_eq (cψ.mul cω) continuous_const) (fun i => sub_eq_zero.1 (q i)) y)
    obtain ⟨β, k⟩ : ∃ β, ∀ w, (∃ b, IsCupProductPrimitive₂ ψ ω v c b ∧ b ∘ z = w) ↔ SurfaceGroupOuterActions.mu ((ψ * ω) ∘ z - 1) w = β := ⟨_, k⟩
    obtain i | i := i
    · exact ((k (Pi.single (.inr i) (β / (ψ (z (.inl i)) * ω (z (.inl i)) - 1)))).2 (by simp [SurfaceGroupOuterActions.mu, Pi.single_apply, mul_div_cancel₀ _ hi])).imp fun _ => And.left
    · exact ((k (Pi.single (.inl i) (-(β / (ψ (z (.inr i)) * ω (z (.inr i)) - 1))))).2 (by simp [SurfaceGroupOuterActions.mu, Pi.single_apply, mul_div_cancel₀ _ hi])).imp fun _ => And.left
  obtain ⟨y, ψ₀, c₀, n₀⟩ : ∃ (y : O) (ψ : Pt p U), Continuous ψ ∧ ψ (Subgroup.inclusion le y) ≠ 1 := by
    obtain ⟨l, c, w, -⟩ := FinitelyGeneratedFields.et_ex u'.2.1 1 0
    have := O.quotient_finite_of_isOpen oO
    let i : Fin h := ⟨0, by have := u'.2.1.1; omega⟩
    obtain ⟨m, m0, -, q⟩ := O.exists_pow_mem_of_index_ne_zero O.index_ne_zero_of_finite (x' (.inl i))
    obtain ⟨ψ, s, n⟩ := exists_finiteOrderCharacter_satisfying (p := p) (R := fun ψ => ψ (x' (.inl i) ^ m) ≠ 1) ⟨{x' (.inl i) ^ m}, fun y s n => m0.ne' (by
      simpa [Finset.mem_singleton.1 s, show (l (x' (.inl i))).toAdd = 1 from w i] using congrArg Multiplicative.toAdd (n l c)), fun ψ _ _ n => n _ (Finset.mem_singleton_self _)⟩
    exact ⟨⟨_, q⟩, ψ, IsLocallyConstant.continuous s, n⟩
  have kz := (sectionsFoxVectorsFibres_holds p Q g a b G₀ p2 hQ h3 h4 h5 O _ z θ U u f1 ((uc p U).comp (Subgroup.inclusion le)) ⟨_, 1, cj, .const 1, fun _ _ => (mul_one _).symm⟩).2.2
  obtain ⟨n, n0, T, w, A, b1, b2⟩ := g7_C bf f1 cj hζ hM hN (fun i => (e i).2) (holdsOffThinSubset_mono th fun _ _ _ o ψ χ a b => ⟨(o ψ χ a b).1, (o ψ χ a b).2.1⟩) (P' := OnlyTrivialCommonConstituent (rs (dr (HomologyTrivialStabilizer p κ.range O') d) U)) (P := fun ψ => ∀ S' S, IsSimpleStep₃ (rs (dr (HomologyTrivialStabilizer p κ.range O') d) U) ψ S' S → ¬ yk (rs (dr (HomologyTrivialStabilizer p κ.range O') d) U) ψ S ≤ S') (holdsOffThinSubset_mono H₃ fun _ _ _ o => o _ _ rfl rfl) H₄ gt pr c₀ n₀ u.2.1.1
    fun Ψ => ⟨(kz Ψ _ rfl).1, (kz Ψ _ rfl).2.1⟩
  exact ⟨O', l0, d, e0, n, n0, cr', T, w, A, (·.comp (Subgroup.inclusion le)), fun _ => rfl, b1, b2⟩
theorem g7_of (h : BoundedFunctionRingProperties ∧ SpansStabiliseUniformly ∧ CommonConstituentsAreRare ∧ RisingFamiliesPersist ∧ SplittingSymmetries ∧ YK' ∧ StableFamilyInclusion) : TorsionBasesOffWalls → NoCommonConstituentGeneralPairs → BoundedStepsSpanAndReadSplittings → LoopsPreserveNoProperSubspace → G7 := cocyclePathSteps_of_torsionBases h.1
end ProPGrothendieck.VirtuallySolubleAction
