import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.ClassRanks.ClassesOffThinSet
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.ClassRanks.OneGroupStatement

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Function MatrixRepresentation MonoidAlgebra Module Submodule MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped MvPowerSeries.WithPiTopology Classical
theorem characterTypeDim_sum {Γ C ι : Type} [Monoid Γ] [Field C] [CharZero C] {T : ι → Γ → C} (h : ∀ i, isSumOfIrreducibleCharacters (T i)) (s : Finset ι) : isSumOfIrreducibleCharacters (∑ i ∈ s, T i) ∧ ∀ F, characterTypeDim F (∑ i ∈ s, T i) = ∑ i ∈ s, characterTypeDim F (T i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨⟨Empty, inferInstance, Empty.elim, by simp, by simp⟩, fun F => (t0_v (ρ := (Empty.elim : _ → MatrixRepresentation Γ C)) (by simp) (by simp) _).trans (by simp [dimOfCharacterType])⟩
  | insert i s n k => simp only [Finset.sum_insert n, characterTypeDim_add (h i) k.1, k.2, implies_true, and_self]
variable {p : ℕ} [Fact p.Prime] {Γ Λ : Type} [Group Γ] [Fintype Λ] {Q : Type} [Group Q] [TopologicalSpace Q] {O U W : Subgroup Q} {h h' : ℕ} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h} {x' : Fin h' ⊕ Fin h' → U} {χ' : U →* SurfacePowerSeriesRing p h'}
  {r : Γ →* MulAut O} {r' : Γ →* MulAut U}
theorem isOpenAbelianQuotient_self (o : IsOpen (U : Set Q)) : IsOpenAbelianQuotient U U := ⟨o, le_rfl, Subgroup.commutator_le.2 fun _ a _ b => mul_mem (mul_mem (mul_mem a b) (inv_mem a)) (inv_mem b)⟩
variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (p2 : p ≠ 2) (hQ : ProP p Q) (u : IsUniversalSurfaceCharacter x χ) (u' : IsUniversalSurfaceCharacter x' χ') (hr : isPointPreservingMonoid p (Set.range (t0n r))) (hr' : isPointPreservingMonoid p (Set.range (t0n r')))
  (a : IsOpenAbelianQuotient O U) {ω : Pt p U} (g : IsGenericPointOf Set.univ ω) (w : U ≤ W) {l : Λ → Q → ℤ_[p]} (hl : isDirectionBasis W l)
include p2 hQ u u' hr hr' g w hl
theorem t0_m1 (cm : ∀ k y, r' k (Subgroup.inclusion a.2.1 y) = Subgroup.inclusion a.2.1 (r k y)) : O.relIndex U * classRank r' ω W ≤ classRank r (ω.comp (Subgroup.inclusion a.2.1)) W := by
  obtain ⟨T, hT⟩ := t0_tt p2 hQ u hr
  obtain ⟨T', hT'⟩ := t0_tt p2 hQ u' hr'
  obtain ⟨-, -, -, -, -, -, φ, -, -, -, cφ, hφ, -⟩ := t0_geo hQ u u' a.2.1
  obtain ⟨Ω, _, _, _, _, _, _⟩ := exists_algClosed_algebraic_charZero (SurfacePowerSeriesRing p h')
  obtain ⟨D, E, hD, hE⟩ := exists_differentiatesAlong_extension (Ω := Ω) hQ u' fun b => ⟨W, w, (hl.1 b).1⟩
  obtain ⟨ι, _, ρ, I, e⟩ := exists_irreducible_sum_character_eq (Ω := Ω) p2 hQ u u' hr hT cφ a hφ g
  have a' := isOpenAbelianQuotient_self u'.1
  obtain ⟨ι', _, ρ', I', e'⟩ := exists_irreducible_sum_character_eq (Ω := Ω) p2 hQ u' u' hr' hT' continuous_id a' (φ := .id _) (fun _ => rfl) g
  have := finite_characters_trivial_on_subgroup (p := p) a
  have := Fintype.ofFinite (charactersTrivialOnSubgroup p a.2.1)
  have fd := fun ψ => ((h3_fd (fv_holds₂ (ub_of_uv hQ u))).choose_spec ψ).1
  have fd' := fun ψ => ((h3_fd (fv_holds₂ (ub_of_uv hQ u'))).choose_spec ψ).1
  have gz : ∀ ζ : charactersTrivialOnSubgroup p a.2.1, IsGenericPointOf Set.univ (ω * ζ.1) := fun ζ => ⟨trivial, g.2.1.mul (trivialOn_mem_finiteOrderCharacters a ζ).continuous, fun R t => g.2.2 _ (h3_tr (fv_holds₂ (ub_of_uv hQ u')) (O := O.subgroupOf U) (a.1.preimage continuous_subtype_val) t) ζ.1 fun y m => trivialCharacter_apply_eq_one_of_mem a ζ m⟩
  have n1 := g.2.2 _ (t0_n1 hQ u' a)
  have b := isStableSubmodule_coboundaries_cocycles (ψ := ω.comp (Subgroup.inclusion a.2.1)) hr (g.2.1.comp (continuous_inclusion a.2.1))
  have bz := fun ζ => isStableSubmodule_coboundaries_cocycles hr' (gz ζ).2.1
  have sh := fun s ζ z v => t0_sh hQ a g.2.1 n1 s (ζ := ζ) z (v := v)
  have zk := fun ζ : charactersTrivialOnSubgroup p a.2.1 => show (ContinuousTwistedCocycles (ω * ζ.1)).map (LinearMap.funLeft ℂ_[p] ℂ_[p] (Subgroup.inclusion a.2.1)) ≤ ContinuousTwistedCocycles (ω.comp (Subgroup.inclusion a.2.1)) by
    rintro _ ⟨c, m, rfl⟩; exact mul_trivialOn_comp_inclusion a ω ζ ▸ comp_mem_cocycles_comp₂ m (continuous_inclusion a.2.1)
  have re := mul_trivialOn_comp_inclusion a ω
  generalize ω.comp (Subgroup.inclusion a.2.1) = ψ at *
  let S (s : Finset (charactersTrivialOnSubgroup p a.2.1)) := TwistedCoboundaries ψ ⊔ ⨆ η ∈ s, (ContinuousTwistedCocycles (ω * η.1)).map (LinearMap.funLeft ℂ_[p] ℂ_[p] (Subgroup.inclusion a.2.1))
  have le : ∀ s, S s ≤ ContinuousTwistedCocycles ψ := fun s => sup_le b.2.2 (iSup₂_le fun ζ _ => zk ζ)
  have k : ∀ s, isStableSubmodule₂ (precompRepresentation p r) (S s) ∧ t0t (precompRepresentation p r) (S s) - t0t (precompRepresentation p r) (TwistedCoboundaries ψ) = ∑ ζ ∈ s, cohomologyCharacter r' (ω * ζ.1) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa [S] using b.1
    | insert ζ s n i =>
      have := finiteDimensional_of_le (le s)
      obtain ⟨k, k'⟩ := t0_q2 (bz ζ).1 (bz ζ).2.1 (bz ζ).2.2 i.1 (LinearMap.funLeft ℂ_[p] ℂ_[p] (Subgroup.inclusion a.2.1)) (fun k c => funext fun y => congrArg c (cm k⁻¹ y)) (sh s ζ n)
      rw [show S (insert ζ s) = S s ⊔ (ContinuousTwistedCocycles (ω * ζ.1)).map (LinearMap.funLeft ℂ_[p] ℂ_[p] (Subgroup.inclusion a.2.1)) by simp only [S]; rw [Finset.iSup_insert, sup_comm (Submodule.map _ _), ← sup_assoc], Finset.sum_insert n, ← i.2, cohomologyCharacter, ← k']
      exact ⟨k, (sub_add_sub_cancel ..).symm⟩
  have y := t0_y (k .univ).1 b.2.1 (le _)
  have yz : ∀ ζ : charactersTrivialOnSubgroup p a.2.1, isSumOfIrreducibleCharacters (cohomologyCharacter r' (ω * ζ.1)) := fun ζ => t0_y (bz ζ).1 (bz ζ).2.1 (bz ζ).2.2
  have H : cohomologyCharacter r ψ = ∑ ζ : charactersTrivialOnSubgroup p a.2.1, cohomologyCharacter r' (ω * ζ.1) + (t0t (precompRepresentation p r) (ContinuousTwistedCocycles ψ) - t0t (precompRepresentation p r) (S .univ)) := by rw [← (k _).2, sub_add_sub_cancel']; rfl
  rw [show classRank r ψ W = _ from congrArg (characterTypeDim _) H, (characterTypeDim_add (characterTypeDim_sum yz _).1 y).2, (characterTypeDim_sum yz _).2, ← (card_characters_eq_relIndex_and_separate (p := p) a).1, Nat.card_eq_fintype_card, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine le_add_right (Finset.sum_le_sum fun ζ _ => ?_)
  obtain ⟨ε, q⟩ := exists_evaluation_universalCharacter (ub_of_uv hQ u')
  obtain ⟨c, q⟩ := q _ (gz ζ).2.1
  obtain ⟨j, z⟩ := exists_ringHom_extension_of_isAlgClosed (Ω := Ω) (injective_eval_of_general_point (ub_of_uv hQ u') (gz ζ) c q)
  obtain ⟨k1, k2, -⟩ := stepClass_of_step_character_eq p2 hQ u u' hr hT cφ a hφ (gz ζ) hl hD hE I e c q z (re ζ).symm
  obtain ⟨k3, -⟩ := stepClass_of_step_character_eq p2 hQ u' u' hr' hT' continuous_id a' (φ := .id _) (fun _ => rfl) (gz ζ) hl hD hE I' e' c q z (ψ := ω * ζ.1) rfl
  obtain ⟨κ, _, τ, J, f⟩ := (characterTypeDim_add (characterTypeDim_sum yz (Finset.univ.erase ζ)).1 y).1
  refine ((classRank_eq_dimOfCharacterType p2 hQ u' u' hr' hT' continuous_id a' (φ := .id _) (fun _ => rfl) g hl hD hE I' e').le.trans (dimOfCharacterType_le_and_eq_case (ρ := ρ') (σ := fun i => (ρ' i).mp j) (fun _ => rfl) fun i o => ?_).1).trans (t0_v (fun i => (I' i).mp j) k3 _).ge
  obtain ⟨i', m⟩ := t0_mem (ρ := Sum.elim (fun i => (ρ' i).mp j) τ) (Sum.rec (fun i => (I' i).mp j) J) (fun i => (I i).mp j) (by
    rw [← k1, H, ← Finset.add_sum_erase _ _ (Finset.mem_univ ζ), add_assoc, k3]; simp [← f]) (.inl i)
  exact m ▸ (k2 i').2 (t0_ci j.injective m ▸ o)
section
variable {ε : Pt p O → SurfacePowerSeriesRing p h →+* ℂ_[p]} (q : ∀ ψ : Pt p O, Continuous ψ → Continuous (ε ψ) ∧ ∀ y, ε ψ (χ y) = ψ y)
omit p2 u' hr hr' g w hl [T2Space Q] in
include q in
theorem coeff_bounded_and_support_finite (β : (SurfacePowerSeriesRing p h)[Γ]) : (∀ k, (fun ψ => c0M (t0n r) (mapRingHom Γ (ε ψ) β) k) ∈ BoundedCharacterFunctions p O) ∧ (⋃ ψ, ((c0M (t0n r) (mapRingHom Γ (ε ψ) β)).support : Set (O → O))).Finite := by
  have ex : ∀ ψ, c0M (t0n r) (mapRingHom Γ (ε ψ) β) = ∑ k ∈ β.coeff.support, .single (t0n r k) (ε ψ (β.coeff k)) := fun ψ => by
    conv_lhs => rw [← sum_coeff_single β]
    simp [Finsupp.sum, c0M]
  refine ⟨fun k => ?_, (β.coeff.support.image (t0n r)).finite_toSet.subset (Set.iUnion_subset fun ψ => ?_)⟩
  · simp only [ex, Finsupp.finsetSum_apply, ← Finset.sum_fn]
    refine sum_mem fun y _ => ?_
    by_cases o : t0n r y = k
    · simpa [o] using eval_series_mem_boundedFunctions (ub_of_uv hQ u) q _
    · simp only [Finsupp.single_eq_of_ne' o]; exact zero_mem _
  · rw [ex]
    exact Finset.coe_subset.2 (Finsupp.support_finsetSum.trans (Finset.biUnion_subset.2 fun k m => Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ m))))
variable {ι Ω : Type} [Fintype ι] [Field Ω] [CharZero Ω] {T : Γ → SurfacePowerSeriesRing p h} (hT : t0T χ r T) {ρ : ι → MatrixRepresentation Γ Ω}
include hT
omit u' hr' g w in
theorem t0_m3 [Algebra (SurfacePowerSeriesRing p h) Ω] [FaithfulSMul (SurfacePowerSeriesRing p h) Ω] [Algebra.IsAlgebraic (SurfacePowerSeriesRing p h) Ω] {D : Λ → SurfacePowerSeriesRing p h →+ SurfacePowerSeriesRing p h} (hD : ∀ a, differentiatesAlong χ (l a ∘ (↑)) (D a)) {E : Λ → Ω →+ Ω} (hE : ∀ a, isDerivationAlong₃ (.id _) (E a) ∧ ∀ r, E a (algebraMap _ Ω r) = algebraMap _ Ω (D a r))
    (I : ∀ j, (ρ j).IsAbsolutelyIrreducible₂) (e : algebraMap _ Ω ∘ RingHom.id _ ∘ T = ∑ j, (ρ j).ch) (q : ∀ ψ : Pt p O, Continuous ψ → Continuous (ε ψ) ∧ ∀ y, ε ψ (χ y) = ψ y) {n} (fd : ∀ ψ : Pt p O, finrank ℂ_[p] (ContinuousTwistedCocycles ψ) ≤ n) {t β}
    (b1 : ∀ a, (derivedCharacterRelation E (ρ a).ch ↔ t) → (ρ a).ev (algebraMap _ _) β = 0) {M' M : Fa p O} (st : ∀ ψ : Pt p O, Continuous ψ → IsStableCocycleSubmodule (Set.range (t0n r)) ψ (M' ψ) ∧ IsStableCocycleSubmodule (Set.range (t0n r)) ψ (M ψ)) (le : M' ≤ M)
    (th : HoldsOffThinSet fun ψ => ∀ S', ∀ S ≤ M ψ, M' ψ ≤ S' → IsSimpleStep₃ (Set.range (t0n r)) ψ S' S → (R2' W (Set.range (t0n r)) ψ S' S ↔ t)) : HoldsOffThinSet fun ψ => c0M (t0n r) (mapRingHom Γ (ε ψ) (β ^ n)) ∈ an (Set.range (t0n r)) (M' ψ) (M ψ) := by
  have := h3_dom (fv_holds₂ (ub_of_uv hQ u))
  refine holdsOffThinSubset_mono (Th_and_of_isDomain th (step_classes_off_thin_set p2 hQ u u hr hT continuous_id (isOpenAbelianQuotient_self u.1) (φ := .id _) (fun _ => rfl) hE I e (.id _) β)) fun ψ _ c ⟨k1, k2⟩ => c0_mp.1 ((mem_compatibleAlgebraSubmodule_iff_actsInto r).2 ?_)
  have := ((h3_fd (fv_holds₂ (ub_of_uv hQ u))).choose_spec ψ).1
  have := finiteDimensional_of_le (st ψ c).2.2.1
  obtain ⟨κ, _, σ, k3, -, k4⟩ := t0_p2 (t0_S.1 (st ψ c).1).2.2 (t0_S.1 (st ψ c).2).2.2 (le ψ)
  rw [map_pow]
  refine k4 _ (fun j => ?_) n ((finrank_mono (st ψ c).2.2.1).trans (fd ψ))
  obtain ⟨i, S', S, v1, v2, v3, v4⟩ := k3 j
  have v := t0_C.2 ⟨(st ψ c).1.1.trans v1, v2.trans (st ψ c).2.2.1, v3⟩
  obtain ⟨j', w1, w2, -⟩ := k2 ψ rfl _ (q ψ c).1 (q ψ c).2 S' S v
  have := finiteDimensional_of_le v2
  simp only [RingHom.comp_id] at w2
  exact (ev_eq_zero_iff_actsIntoSubmodule i v3 v4 _).2 (w2 β (b1 j' ((w1 Λ id W l hl hD).symm.trans (k1 S' S v2 v1 v))))
omit hr' g w in
theorem pow_notMem_annihilator_of_class [Algebra (SurfacePowerSeriesRing p h') Ω] [FaithfulSMul (SurfacePowerSeriesRing p h') Ω] [Algebra.IsAlgebraic (SurfacePowerSeriesRing p h') Ω] {φ : SurfacePowerSeriesRing p h →+* SurfacePowerSeriesRing p h'} (cφ : Continuous φ) (hφ : ∀ y, φ (χ y) = χ' (Subgroup.inclusion a.2.1 y)) {D : Λ → SurfacePowerSeriesRing p h' →+ SurfacePowerSeriesRing p h'}
    (hD : ∀ a, differentiatesAlong χ' (l a ∘ (↑)) (D a)) {E : Λ → Ω →+ Ω} (hE : ∀ a, isDerivationAlong₃ (.id _) (E a) ∧ ∀ r, E a (algebraMap _ Ω r) = algebraMap _ Ω (D a r))
    (I : ∀ j, (ρ j).IsAbsolutelyIrreducible₂) (e : algebraMap _ Ω ∘ φ ∘ T = ∑ j, (ρ j).ch) (q : ∀ ψ : Pt p O, Continuous ψ → Continuous (ε ψ) ∧ ∀ y, ε ψ (χ y) = ψ y) (n) {t β} (b2 : ∀ a, ¬ (derivedCharacterRelation E (ρ a).ch ↔ t) → ((ρ a).ev ((algebraMap _ _).comp φ) β).det ≠ 0) :
    HoldsOffThinSet fun ω : Pt p U => ∀ ψ, ψ = ω.comp (Subgroup.inclusion a.2.1) → ∀ S' S, IsSimpleStep₃ (Set.range (t0n r)) ψ S' S → (R2' W (Set.range (t0n r)) ψ S' S ↔ ¬ t) → c0M (t0n r) (mapRingHom Γ (ε ψ) (β ^ n)) ∉ an (Set.range (t0n r)) S' S := by
  obtain ⟨ε', q'⟩ := exists_evaluation_universalCharacter (ub_of_uv hQ u')
  refine holdsOffThinSubset_mono (step_classes_off_thin_set p2 hQ u u' hr hT cφ a hφ hE I e φ β) fun ω _ c k ψ s S' S v o m => ?_
  obtain ⟨j, w1, -, w2⟩ := k ψ s _ (q' ω c).1 (q' ω c).2 S' S v
  have cψ : Continuous ψ := s ▸ c.comp (continuous_inclusion a.2.1)
  rw [map_pow, ringHom_ext_of_character (ub_of_uv hQ u) (q ψ cψ).1 (e' := (ε' ω).comp φ) ((q' ω c).1.comp cφ) fun y => by rw [(q ψ cψ).2, RingHom.comp_apply, hφ, (q' ω c).2, s]; rfl] at m
  exact w2 (b2 j fun z => iff_not_self (z.symm.trans ((w1 Λ id W l hl hD).symm.trans o))) n ((mem_compatibleAlgebraSubmodule_iff_actsInto r).1 (c0_mp.2 m))
end
omit hr' in
theorem t0_m2 {ω' : Pt p O} (g' : IsGenericPointOf Set.univ ω') {N} (hN : N = Set.range (t0n r)) : classRank r (ω.comp (Subgroup.inclusion a.2.1)) W ≤ classRank r ω' W ∧ (classRank r ω' W ≤ classRank r (ω.comp (Subgroup.inclusion a.2.1)) W →
    ∀ (M' M : Fa p O) (t : Prop), (∀ ψ : Pt p O, Continuous ψ → IsStableCocycleSubmodule N ψ (M' ψ) ∧ IsStableCocycleSubmodule N ψ (M ψ)) → M' ≤ M → (HoldsOffThinSet fun ψ => ∀ S', ∀ S ≤ M ψ, M' ψ ≤ S' → IsSimpleStep₃ N ψ S' S → (R2' W N ψ S' S ↔ t)) →
    ∃ b : Pt p O → (O → O) →₀ ℂ_[p], (∀ k, (b · k) ∈ BoundedCharacterFunctions p O) ∧ (⋃ ψ, ((b ψ).support : Set (O → O))).Finite ∧ HoldsOffThinSet (fun ψ => b ψ ∈ an N (M' ψ) (M ψ)) ∧
      HoldsOffThinSet fun χ : Pt p U => ∀ ψ, ψ = χ.comp (Subgroup.inclusion a.2.1) → ∀ S' S, IsSimpleStep₃ N ψ S' S → (R2' W N ψ S' S ↔ ¬ t) → b ψ ∉ an N S' S) := by
  subst hN
  obtain ⟨T, hT⟩ := t0_tt p2 hQ u hr
  obtain ⟨R, _, _, _, τ, φ₁, φ, s, c0, c1, cφ, hφ, c2, c3, c4⟩ := t0_geo hQ u u' a.2.1
  obtain ⟨Ω, _, _, _, _, _, _⟩ := exists_algClosed_algebraic_charZero (SurfacePowerSeriesRing p h')
  obtain ⟨Ω₁, _, _, _, _, _, _⟩ := exists_algClosed_algebraic_charZero (SurfacePowerSeriesRing p h)
  obtain ⟨D, E, hD, hE⟩ := exists_differentiatesAlong_extension (Ω := Ω) hQ u' fun b => ⟨W, w, (hl.1 b).1⟩
  obtain ⟨D₁, E₁, hD₁, hE₁⟩ := exists_differentiatesAlong_extension (Ω := Ω₁) hQ u fun b => ⟨W, a.2.1.trans w, (hl.1 b).1⟩
  have a' := isOpenAbelianQuotient_self u.1
  obtain ⟨ι, _, ρ, I, e⟩ := exists_irreducible_sum_character_eq (Ω := Ω) p2 hQ u u' hr hT cφ a hφ g
  obtain ⟨ι₁, _, ρ₁, I₁, e₁⟩ := exists_irreducible_sum_character_eq (Ω := Ω₁) p2 hQ u u hr hT continuous_id a' (φ := .id _) (fun _ => rfl) g'
  have := completeDVRSeries_holds ℤ_[p] (Fin h ⊕ Fin h)
  rw [classRank_eq_dimOfCharacterType p2 hQ u u' hr hT cφ a hφ g hl hD hE I e, show classRank r ω' W = _ from classRank_eq_dimOfCharacterType p2 hQ u u hr hT continuous_id a' (φ := .id _) (fun _ => rfl) g' hl hD₁ hE₁ I₁ e₁]
  refine (t0_sc c0 c1 c2 c3 (D₁ := fun b => D₁ b) (D₀ := fun b => D b) (fun b => c4 (l b ∘ (↑)) _ _ (hD₁ b) (hD b)) hE₁ hE (T := T) I₁ I e₁ e).imp_right fun k o M' M t st le th => ?_
  obtain ⟨β, b1, b2⟩ := k o t
  obtain ⟨ε, q⟩ := exists_evaluation_universalCharacter (ub_of_uv hQ u)
  obtain ⟨n, fd⟩ := h3_fd (fv_holds₂ (ub_of_uv hQ u))
  exact ⟨fun ψ => c0M (t0n r) (mapRingHom Γ (ε ψ) (β ^ n)), (coeff_bounded_and_support_finite hQ u q _).1, (coeff_bounded_and_support_finite hQ u q _).2, t0_m3 p2 hQ u hr hl hT hD₁ hE₁ I₁ e₁ q (fun ψ => (fd ψ).2) b1 st le th, pow_notMem_annihilator_of_class p2 hQ u u' hr a hl hT cφ hφ hD hE I e q n b2⟩
omit u hr in
theorem stepClass_imp_stepClass_offThinSet {Λ' : Type} [Fintype Λ'] {l' : Λ' → Q → ℤ_[p]} (hl' : isDirectionBasis U l') (o : classRank r' ω U ≤ classRank r' ω W) :
    HoldsOffThinSet fun ψ : Pt p U => ∀ S' S, IsSimpleStep₃ (Set.range (t0n r')) ψ S' S → R2' U (Set.range (t0n r')) ψ S' S → R2' W (Set.range (t0n r')) ψ S' S := by
  obtain ⟨T, hT⟩ := t0_tt p2 hQ u' hr'
  obtain ⟨Ω, _, _, _, _, _, _⟩ := exists_algClosed_algebraic_charZero (SurfacePowerSeriesRing p h')
  obtain ⟨D, E, hD, hE⟩ := exists_differentiatesAlong_extension (Ω := Ω) (l := Sum.elim l l') hQ u' (Sum.rec (fun b => ⟨W, w, (hl.1 b).1⟩) fun b => ⟨U, le_rfl, (hl'.1 b).1⟩)
  have a := isOpenAbelianQuotient_self u'.1
  obtain ⟨ι, _, ρ, I, e⟩ := exists_irreducible_sum_character_eq (Ω := Ω) p2 hQ u' u' hr' hT continuous_id a (φ := .id _) (fun _ => rfl) g
  obtain ⟨ε, q⟩ := exists_evaluation_universalCharacter (ub_of_uv hQ u')
  obtain ⟨j, z⟩ := exists_ringHom_extension_of_isAlgClosed (Ω := Ω) (injective_eval_of_general_point (ub_of_uv hQ u') g (q ω g.2.1).1 (q ω g.2.1).2)
  obtain ⟨-, k1, k2, -⟩ := stepClass_of_step_character_eq p2 hQ u' u' hr' hT continuous_id a (φ := .id _) (fun _ => rfl) g hl (D := D ∘ .inl) (fun b => hD (.inl b)) (E := E ∘ .inl) (fun b => hE _) I e (q ω g.2.1).1 (q ω g.2.1).2 z (ψ := ω) rfl
  obtain ⟨-, k3, k4, -⟩ := stepClass_of_step_character_eq p2 hQ u' u' hr' hT continuous_id a (φ := .id _) (fun _ => rfl) g hl' (D := D ∘ .inr) (fun b => hD (.inr b)) (E := E ∘ .inr) (fun b => hE _) I e (q ω g.2.1).1 (q ω g.2.1).2 z (ψ := ω) rfl
  have k := (dimOfCharacterType_le_and_eq_case (ρ := ρ) (σ := ρ) (fun _ => rfl) fun i m => (k3 i).1 (((k1 i).2 m).imp fun _ => .imp fun _ s => ⟨s.1, h3_r2 le_rfl w u'.1 s.2.1, s.2.2⟩)).2 (k4.ge.trans (o.trans k2.le))
  refine holdsOffThinSubset_mono (step_classes_off_thin_set p2 hQ u' u' hr' hT continuous_id a (φ := .id _) (fun _ => rfl) hE I e (.id _) 0) fun ψ _ c m S' S v s => ?_
  obtain ⟨i, m, -⟩ := m ψ rfl _ (q ψ c).1 (q ψ c).2 S' S v
  exact (m _ .inl W l hl fun b => hD (.inl b)).2 (k i (I i).1 ((m _ .inr U l' hl' fun b => hD (.inr b)).1 s))
omit u hr w in
theorem t0_mc (w : W = U) {n m} (o : HoldsOffThinSet fun ψ : Pt p U => hasPureChain (Set.range (t0n r')) ψ (R2' U (Set.range (t0n r')) ψ) n (ContinuousTwistedCocycles ψ) m) : classRank r' ω U = m := by
  subst w
  obtain ⟨T, hT⟩ := t0_tt p2 hQ u' hr'
  obtain ⟨Ω, _, _, _, _, _, _⟩ := exists_algClosed_algebraic_charZero (SurfacePowerSeriesRing p h')
  obtain ⟨D, E, hD, hE⟩ := exists_differentiatesAlong_extension (Ω := Ω) hQ u' fun b => ⟨W, le_rfl, (hl.1 b).1⟩
  have a := isOpenAbelianQuotient_self u'.1
  obtain ⟨ι, _, ρ, I, e⟩ := exists_irreducible_sum_character_eq (Ω := Ω) p2 hQ u' u' hr' hT continuous_id a (φ := .id _) (fun _ => rfl) g
  obtain ⟨ε, q⟩ := exists_evaluation_universalCharacter (ub_of_uv hQ u')
  obtain ⟨j, z⟩ := exists_ringHom_extension_of_isAlgClosed (Ω := Ω) (injective_eval_of_general_point (ub_of_uv hQ u') g (q ω g.2.1).1 (q ω g.2.1).2)
  have := ((h3_fd (fv_holds₂ (ub_of_uv hQ u'))).choose_spec ω).1
  exact characterTypeDim_isStepCharacter_eq hr' g.2.1 (stepClass_of_step_character_eq p2 hQ u' u' hr' hT continuous_id a (φ := .id _) (fun _ => rfl) g hl hD hE I e (q ω g.2.1).1 (q ω g.2.1).2 z (ψ := ω) rfl).2.2.2 (stable_coboundaries_and_cocycles hr' g.2.1).2 (g.2.2 _ o)
end ProPGrothendieck.VirtuallySolubleAction
