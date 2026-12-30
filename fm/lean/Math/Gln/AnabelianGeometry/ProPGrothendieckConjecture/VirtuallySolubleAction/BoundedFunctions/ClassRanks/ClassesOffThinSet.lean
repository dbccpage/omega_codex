import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.ClassRanks.ClassOfStep
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.ClassRanks.Specialization
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.ClassRanks.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Pairs.InverseCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.PowerSeriesRing

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Function MatrixRepresentation MonoidAlgebra Module Submodule MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped MvPowerSeries.WithPiTopology Classical
theorem exists_algClosed_algebraic_charZero (R : Type) [CommRing R] [IsDomain R] [CharZero R] : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra R Ω), FaithfulSMul R Ω ∧ Algebra.IsAlgebraic R Ω ∧ IsAlgClosed Ω ∧ CharZero Ω :=
  ⟨AlgebraicClosure (FractionRing R), _, _, (faithfulSMul_iff_algebraMap_injective ..).2 ((algebraMap (FractionRing R) _).injective.comp (IsFractionRing.injective R _)), (IsFractionRing.comap_isAlgebraic_iff (K := FractionRing R)).2 inferInstance, inferInstance, inferInstance⟩
variable {p : ℕ} [Fact p.Prime] {Γ Λ ι : Type} [Group Γ] [Fintype Λ] [Fintype ι]
instance t0_id {h} : IsDomain (SurfacePowerSeriesRing p h) := NoZeroDivisors.to_isDomain _
instance charZero_coefficientRing {h} : CharZero (SurfacePowerSeriesRing p h) := (constantCoeff (σ := _) (R := ℤ_[p])).charZero
section
variable {V I : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [Fintype I] {x : I → V} {χ : V →* MvPowerSeries I ℤ_[p]} (u : IsUniversalCharacterBasis x χ)
include u
theorem eval_series_mem_boundedFunctions {E : Pt p V → MvPowerSeries I ℤ_[p] →+* ℂ_[p]} (h : ∀ ψ : Pt p V, Continuous ψ → Continuous (E ψ) ∧ ∀ y, E ψ (χ y) = ψ y) (d) : (E · d) ∈ BoundedCharacterFunctions p V := (mem_bf_iff_exists_finsupp u _).2 ⟨.single d 1, fun e c => by
  have := h (e.toMonoidHom.comp χ) (c.comp u.2.2.2.1)
  rw [ringHom_ext_of_character u this.1 c this.2]; simp⟩
theorem t0_th {d} (n : d ≠ 0) : HoldsOffThinSet fun ψ : Pt p V => ∀ e : MvPowerSeries I ℤ_[p] →+* ℂ_[p], Continuous e → (∀ y, e (χ y) = ψ y) → e d ≠ 0 := by
  obtain ⟨E, h⟩ := exists_evaluation_universalCharacter u
  refine ⟨_, eval_series_mem_boundedFunctions u h d, by_contra fun o => n (MvPowerSeries.ext fun m => ?_), fun ψ _ c o e a b => ringHom_ext_of_character u (h ψ c).1 a (fun y => ((h ψ c).2 y).trans (b y).symm) ▸ o⟩
  simpa [← norm_eq_zero (a := zC p _), SenTheoryCharts.norm_zC₂] using seriesVanishingAtTorsionPoints_holds p I Unit (fun _ => d) (fun _ => 1) (fun e c _ => by
    have := h (e.toMonoidHom.comp χ) (c.comp u.2.2.2.1)
    have q := not_not.1 fun q => o ⟨e.toMonoidHom.comp χ, trivial, c.comp u.2.2.2.1, q⟩
    rw [ringHom_ext_of_character u this.1 c this.2] at q
    simpa using q) m
theorem injective_eval_of_general_point {ψ : Pt p V} (g : IsGenericPointOf Set.univ ψ) {e : MvPowerSeries I ℤ_[p] →+* ℂ_[p]} (c : Continuous e) (h : ∀ y, e (χ y) = ψ y) : Injective e :=
  (injective_iff_map_eq_zero _).2 fun _ o => by_contra fun n => g.2.2 _ (t0_th u n) e c h o
end
variable {Q : Type} [Group Q] [TopologicalSpace Q] {O U W : Subgroup Q} {h h' : ℕ} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h} {x' : Fin h' ⊕ Fin h' → U} {χ' : U →* SurfacePowerSeriesRing p h'} {r : Γ →* MulAut O}
variable (r) in
def classRank (ψ : Pt p O) (W : Subgroup Q) : ℕ := characterTypeDim (isStepCharacter r ψ (R2' W (Set.range (t0n r)) ψ)) (cohomologyCharacter r ψ)
variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (p2 : p ≠ 2) (hQ : ProP p Q) (u : IsUniversalSurfaceCharacter x χ) (u' : IsUniversalSurfaceCharacter x' χ') (hr : isPointPreservingMonoid p (Set.range (t0n r)))
include hQ u'
omit [T2Space Q] in
theorem t0_n1 (a : IsOpenAbelianQuotient O U) : HoldsOffThinSet fun ω : Pt p U => ω.comp (Subgroup.inclusion a.2.1) ≠ 1 := by
  have := Subgroup.Normal.of_commutator_le _ (commutator_le_of_isOpenAbelianQuotient a)
  let i : Fin h' ⊕ Fin h' := .inl ⟨0, zero_lt_two.trans_le u'.2.1.1⟩
  obtain ⟨E, k⟩ := exists_evaluation_universalCharacter (ub_of_uv hQ u')
  refine holdsOffThinSubset_mono (t0_th (ub_of_uv hQ u') (d := (1 + X i) ^ O.relIndex U - 1) fun o => relIndex_ne_zero_of_isOpen₃ (U := U) a.1 ?_) fun ω _ c n o => n _ (k ω c).1 (k ω c).2 ?_
  · simpa [Derivation.leibniz_pow, pderiv_X] using congrArg (fun f => constantCoeff (pderiv (R := ℤ_[p]) i f)) o
  · rw [← u'.2.2.2, ← map_pow, map_sub, (k ω c).2, map_one, sub_eq_zero]
    exact DFunLike.congr_fun o ⟨_, (O.subgroupOf U).pow_index_mem (x' i)⟩
variable {Ω : Type} [Field Ω] [Algebra (SurfacePowerSeriesRing p h') Ω] [FaithfulSMul (SurfacePowerSeriesRing p h') Ω] [Algebra.IsAlgebraic (SurfacePowerSeriesRing p h') Ω] [IsAlgClosed Ω] [CharZero Ω]
omit [Algebra.IsAlgebraic (SurfacePowerSeriesRing p h') Ω] [IsAlgClosed Ω] [Fintype Λ] in
theorem exists_differentiatesAlong_extension {l : Λ → Q → ℤ_[p]} (hl : ∀ a, ∃ W, U ≤ W ∧ IsZeroExtendedHom W (l a)) : ∃ (D : Λ → SurfacePowerSeriesRing p h' →+ SurfacePowerSeriesRing p h') (E : Λ → Ω →+ Ω), (∀ a, differentiatesAlong χ' (l a ∘ (↑)) (D a)) ∧ ∀ a, isDerivationAlong₃ (.id _) (E a) ∧ ∀ r, E a (algebraMap _ Ω r) = algebraMap _ Ω (D a r) := by
  choose W m k using hl
  choose D d using fun a => exists_differentiatesAlong hQ u' (l a ∘ (↑)) ((k a).1.comp continuous_subtype_val) fun y z => (k a).2.2 _ (m a y.2) _ (m a z.2)
  choose E e using fun a => exists_derivation_extension_of_injective (FaithfulSMul.algebraMap_injective _ Ω) (D := D a) (d a).2.1
  exact ⟨D, E, d, e⟩
omit u'
include p2 u hr
theorem t0_tt : ∃ T, t0T χ r T := by
  obtain ⟨ω, g⟩ := exists_general_point_univ (fv_holds₂ (ub_of_uv hQ u))
  obtain ⟨E, k⟩ := exists_evaluation_universalCharacter (ub_of_uv hQ u)
  have := fun a => (hr.2.2 _ ⟨a, rfl⟩).elim fun σ s => exists_series_eq_trace_on_cohomology p2 hQ u (r a⁻¹) (s.2.1.congr (congrFun s.1)) fun y => injective_eval_of_general_point (ub_of_uv hQ u) g (k ω g.2.1).1 (k ω g.2.1).2 (by
    rw [(k ω g.2.1).2, (k ω g.2.1).2, ← s.2.2 ω g.2.1 y, s.1]; rfl)
  exact ⟨_, fun a => (this a).choose_spec⟩
variable {T : Γ → SurfacePowerSeriesRing p h} (hT : t0T χ r T) {φ : SurfacePowerSeriesRing p h →+* SurfacePowerSeriesRing p h'} (cφ : Continuous φ) (a : IsOpenAbelianQuotient O U) (hφ : ∀ y, φ (χ y) = χ' (Subgroup.inclusion a.2.1 y)) {ω : Pt p U} (g : IsGenericPointOf Set.univ ω)
include u' hT cφ hφ g
theorem exists_irreducible_sum_character_eq : ∃ (ι : Type) (_ : Fintype ι) (ρ : ι → MatrixRepresentation Γ Ω), (∀ j, (ρ j).IsAbsolutelyIrreducible₂) ∧ algebraMap _ Ω ∘ φ ∘ T = ∑ j, (ρ j).ch := by
  obtain ⟨E, k⟩ := exists_evaluation_universalCharacter (ub_of_uv hQ u')
  obtain ⟨c, k⟩ := k ω g.2.1
  obtain ⟨j, q⟩ := exists_ringHom_extension_of_isAlgClosed (Ω := Ω) (injective_eval_of_general_point (ub_of_uv hQ u') g c k)
  have := ((h3_fd (fv_holds₂ (ub_of_uv hQ u))).choose_spec (ω.comp (Subgroup.inclusion a.2.1))).1
  have b := isStableSubmodule_coboundaries_cocycles (ψ := ω.comp (Subgroup.inclusion a.2.1)) hr (g.2.1.comp (continuous_inclusion a.2.1))
  obtain ⟨ι, _, ρ, I, e⟩ := t0_y b.1 b.2.1 b.2.2
  exact ⟨ι, _, t0_dn I j _ ((funext fun g => q _).trans ((t0_H p2 hQ u hr hT cφ c (fun y => by rw [hφ, k]; rfl) (g.2.2 _ (t0_n1 hQ u' a))).symm.trans e))⟩
variable {l : Λ → Q → ℤ_[p]} (hl : isDirectionBasis W l) {D : Λ → SurfacePowerSeriesRing p h' →+ SurfacePowerSeriesRing p h'} (hD : ∀ a, differentiatesAlong χ' (l a ∘ (↑)) (D a)) {E : Λ → Ω →+ Ω} (hE : ∀ a, isDerivationAlong₃ (.id _) (E a) ∧ ∀ r, E a (algebraMap _ Ω r) = algebraMap _ Ω (D a r))
  {ρ : ι → MatrixRepresentation Γ Ω} (I : ∀ j, (ρ j).IsAbsolutelyIrreducible₂) (e : algebraMap _ Ω ∘ φ ∘ T = ∑ j, (ρ j).ch)
include hl hD hE I e
omit [IsAlgClosed Ω] [CharZero Ω] [FaithfulSMul (SurfacePowerSeriesRing p h') Ω] [Algebra.IsAlgebraic (SurfacePowerSeriesRing p h') Ω] in
theorem stepClass_of_step_character_eq {ε : SurfacePowerSeriesRing p h' →+* ℂ_[p]} (c : Continuous ε) (k : ∀ y, ε (χ' y) = ω y) {j : Ω →+* ℂ_[p]} (q : ∀ r, j (algebraMap _ _ r) = ε r) {ψ} (s : ψ = ω.comp (Subgroup.inclusion a.2.1)) :
    cohomologyCharacter r ψ = ∑ i, ((ρ i).mp j).ch ∧ (∀ i, isStepCharacter r ψ (R2' W (Set.range (t0n r)) ψ) ((ρ i).mp j).ch ↔ derivedCharacterRelation E (ρ i).ch) ∧ classRank r ψ W = dimOfCharacterType (derivedCharacterRelation E) ρ ∧
    ∀ S' S T' T, IsSimpleStep₃ (Set.range (t0n r)) ψ S' S → IsSimpleStep₃ (Set.range (t0n r)) ψ T' T → t0t (precompRepresentation p r) S - t0t (precompRepresentation p r) S' = t0t (precompRepresentation p r) T - t0t (precompRepresentation p r) T' → R2' W (Set.range (t0n r)) ψ S' S → R2' W (Set.range (t0n r)) ψ T' T := by
  have := ((h3_fd (fv_holds₂ (ub_of_uv hQ u))).choose_spec ψ).1
  have he : ∀ y, ε (φ (χ y)) = ψ y := fun y => by rw [hφ, k, s]; rfl
  have n1 : ψ ≠ 1 := s ▸ g.2.2 _ (t0_n1 hQ u' a)
  have G : isCharacterSumWithDerivatives (ε ∘ φ ∘ T) (fun a g => ε (D a (φ (T g)))) (fun i => (ρ i).mp j) fun i a g => j (E a ((ρ i).ch g)) := by
    convert t0_g0 (fun a => (hE a).1.cp j (.id Ω)) (fun i => (I i).mp j) (fun _ _ => t0_ci j.injective) e using 1
    · exact funext fun g => (q _).symm
    · exact funext₂ fun a g => (q _).symm.trans (congrArg j ((hE a).2 _).symm)
    all_goals rfl
  have d : ∀ b, Continuous (D b) ∧ isDerivationAlong₃ (.id _) (D b) ∧ ∀ y : O, D b (φ (χ y)) = C (l b y) * φ (χ y) := fun b => ⟨(hD b).1, (hD b).2.1, fun y => by rw [hφ, (hD b).2.2]; rfl⟩
  have H := (t0_H p2 hQ u hr hT cφ c he n1).trans G.2.1
  have f := fun i => (step_class_iff p2 hQ u hr hT cφ c he n1 hl d G i).trans (relation_map_iff_of_injective j.injective)
  have b := isStableSubmodule_coboundaries_cocycles (ψ := ψ) hr (((c.comp cφ).comp u.2.2.1).congr he)
  refine ⟨H, f, (t0_v G.1 H _).trans (Finset.sum_congr rfl fun i _ => if_congr (f i) rfl rfl), fun S' S T' T v w z => ?_⟩
  obtain ⟨i, o⟩ := t0_st b.1 b.2.1 G.1 H (t0_C.1 v).2.2 (t0_C.1 v).1 (t0_C.1 v).2.1
  rw [t0_pt p2 hQ u hr hT cφ c he n1 hl d G v o, t0_pt p2 hQ u hr hT cφ c he n1 hl d G w (o.trans z)]
  exact id
omit [IsAlgClosed Ω] [CharZero Ω] in
theorem classRank_eq_dimOfCharacterType : classRank r (ω.comp (Subgroup.inclusion a.2.1)) W = dimOfCharacterType (derivedCharacterRelation E) ρ := by
  obtain ⟨E, k⟩ := exists_evaluation_universalCharacter (ub_of_uv hQ u')
  obtain ⟨c, k⟩ := k ω g.2.1
  obtain ⟨j, q⟩ := exists_ringHom_extension_of_isAlgClosed (Ω := Ω) (injective_eval_of_general_point (ub_of_uv hQ u') g c k)
  exact (stepClass_of_step_character_eq p2 hQ u u' hr hT cφ a hφ g hl hD hE I e c k q rfl).2.2.1
omit g hl hD [IsAlgClosed Ω] in
theorem step_classes_off_thin_set {R : Type} [CommRing R] (f : R →+* SurfacePowerSeriesRing p h') (b₀ : R[Γ]) : HoldsOffThinSet fun ω : Pt p U => ∀ ψ, ψ = ω.comp (Subgroup.inclusion a.2.1) → ∀ ε : SurfacePowerSeriesRing p h' →+* ℂ_[p], Continuous ε → (∀ y, ε (χ' y) = ω y) → ∀ S' S, IsSimpleStep₃ (Set.range (t0n r)) ψ S' S → ∃ j,
    (∀ (Λ' : Type) [Fintype Λ'] (s : Λ' → Λ) (W : Subgroup Q) (l : Λ' → Q → ℤ_[p]), isDirectionBasis W l → (∀ a, differentiatesAlong χ' (l a ∘ (↑)) (D (s a))) → (R2' W (Set.range (t0n r)) ψ S' S ↔ derivedCharacterRelation (E ∘ s) (ρ j).ch)) ∧
    (∀ b, (ρ j).ev ((algebraMap _ Ω).comp f) b = 0 → actsIntoSubmodule (precompRepresentation p r) S' S (mapRingHom Γ (ε.comp f) b)) ∧ (((ρ j).ev ((algebraMap _ Ω).comp f) b₀).det ≠ 0 → ∀ n, ¬ actsIntoSubmodule (precompRepresentation p r) S' S (mapRingHom Γ (ε.comp f) b₀ ^ n)) := by
  obtain ⟨d, d0, k⟩ := exists_constituents_off_hypersurface (C := ℂ_[p]) (D := fun a => D a) hE I (T := φ ∘ T) e f b₀
  have := h3_dom (fv_holds₂ (ub_of_uv hQ u'))
  refine holdsOffThinSubset_mono (Th_and_of_isDomain (t0_th (ub_of_uv hQ u') d0) (t0_n1 hQ u' a)) fun ω _ _ ⟨o, n1⟩ ψ s ε c q S' S v => ?_
  obtain ⟨σ, δ, k, k'⟩ := k ε (o ε c q)
  have := ((h3_fd (fv_holds₂ (ub_of_uv hQ u))).choose_spec ψ).1
  have he : ∀ y, ε (φ (χ y)) = ψ y := fun y => by rw [hφ, q, s]; rfl
  rw [← s] at n1
  have G := (k Λ id).1
  have H := (t0_H p2 hQ u hr hT cφ c he n1).trans G.2.1
  have b := isStableSubmodule_coboundaries_cocycles (ψ := ψ) hr (((c.comp cφ).comp u.2.2.1).congr he)
  obtain ⟨j, o⟩ := t0_st b.1 b.2.1 G.1 H (t0_C.1 v).2.2 (t0_C.1 v).1 (t0_C.1 v).2.1
  have := finiteDimensional_of_le v.2.1.2.1
  have kk := ev_eq_zero_iff_actsIntoSubmodule (G.1 j) (t0_C.1 v).2.2 o
  refine ⟨j, fun Λ' _ s W l hl hD => (t0_pt p2 hQ u hr hT cφ c he n1 hl (D := D ∘ s) (fun b => ⟨(hD b).1, (hD b).2.1, fun y => by rw [hφ]; exact (hD b).2.2 _⟩) (k Λ' s).1 v o).trans ((k Λ' s).2 j),
    fun b z => (kk _).1 ((ev_map ..).trans ((k' j).1 b z)), fun z n w => pow_ne_zero n ((k' j).2 z) ?_⟩
  have := NeZero.mk (G.1 j).1
  have := congrArg Matrix.det ((kk _).2 w)
  rwa [map_pow, Matrix.det_pow, Matrix.det_zero, ev_map] at this
end ProPGrothendieck.VirtuallySolubleAction
