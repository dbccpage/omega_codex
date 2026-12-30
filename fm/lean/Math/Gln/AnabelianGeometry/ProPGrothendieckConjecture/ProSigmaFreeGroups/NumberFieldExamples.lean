import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.SurfaceGroupPresentation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.GenusTwoExample
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.CharacterTrivialOnInertia

noncomputable section
namespace ProPGrothendieck.ProSigmaFreeGroups
open AbsoluteGrothendieck IntermediateField CurvesBelowTowersStatements ProPGrothendieck.ProSigmaSurfaceGroups
open AbsoluteGrothendieck.L0 (Qb)

def curveGroupExtension (P : Set ℕ) (K Ω Q : Type) [Field K] [Field Ω] [Algebra K Ω] [Group Q] [TopologicalSpace Q] : Prop :=
  (∀ (U : OpenNormalSubgroup Q) q, q.Prime → q ∣ U.toSubgroup.index → q ∈ P) ∧
  ∃ (M : IntermediateField K Ω) (D : Set (ValuationSubring M)) (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E)
    (_ : T2Space E) (j : Q →* E) (i : (Ω ≃ₐ[M] Ω) →* E) (π : E →* (algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω)),
    Cv M D ∧ (Continuous j ∧ Function.Injective j ∧ ∀ y, π y = 1 ↔ ∃ q, j q = y) ∧ (Continuous i ∧ Function.Surjective i) ∧
      (∀ s c, (π (i s) c : Ω) = s c) ∧ ∀ s, i s = 1 ↔ ∃ t ∈ NuS M D P, t.1 = s

theorem curveGroupExtensionExampleExists_iff (S : ∀ (_ : Set ℕ) (Q : Type) [Group Q] [TopologicalSpace Q], Prop) :
    (∀ P : Set ℕ, ∃ (K Ω Q : Type) (_ : Field K) (_ : NumberField K) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω) (_ : Group Q)
      (_ : TopologicalSpace Q) (_ : IsTopologicalGroup Q) (_ : CompactSpace Q) (_ : TotallyDisconnectedSpace Q),
      S P Q ∧ curveGroupExtension P K Ω Q) ↔ CurveGroupExtensionExampleExists S := by
  refine forall_congr' fun P => ⟨?_, ?_⟩
  · rintro ⟨K, Ω, Q, _, _, _, _, _, _, _, _, _, _, a, b, M, D, E, _, _, _, _, j, i, π, c, ⟨j1, j2, j3⟩, ⟨i1, i2⟩, i3, i4⟩
    exact ⟨K, Ω, Q, E, _, ‹_›, _, _, ‹_›, _, _, ‹_›, ‹_›, ‹_›, _, _, ‹_›, ‹_›, j, π, a, b, j1, j2, Subgroup.ext j3, M, D, i, c, i1, i2, i3,
      Subgroup.ext i4⟩
  · rintro ⟨K, Ω, Q, E, _, _, _, _, _, _, _, _, _, _, _, _, _, _, j, π, a, b, j1, j2, j3, M, D, i, c, i1, i2, i3, i4⟩
    exact ⟨K, Ω, Q, _, ‹_›, _, _, ‹_›, _, _, ‹_›, ‹_›, ‹_›, a, b, M, D, E, _, _, ‹_›, ‹_›, j, i, π, c,
      ⟨j1, j2, SetLike.ext_iff.1 j3⟩, ⟨i1, i2⟩, i3, SetLike.ext_iff.1 i4⟩

example : (∀ g : ℕ, 2 ≤ g → ∀ P : Set ℕ, ∃ (K Ω Q : Type) (_ : Field K) (_ : NumberField K) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω)
    (_ : Group Q) (_ : TopologicalSpace Q) (_ : IsTopologicalGroup Q) (_ : CompactSpace Q) (_ : TotallyDisconnectedSpace Q),
    (∃ a b : Fin g → Q, SfS P a b) ∧ curveGroupExtension P K Ω Q) ↔ SurfaceGroupExtensionExamples :=
  forall₂_congr fun g _ => curveGroupExtensionExampleExists_iff fun P Q _ _ => ∃ a b : Fin g → Q, SfS P a b
example : (∀ r : ℕ, 2 ≤ r → ∀ P : Set ℕ, ∃ (K Ω Q : Type) (_ : Field K) (_ : NumberField K) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω)
    (_ : Group Q) (_ : TopologicalSpace Q) (_ : IsTopologicalGroup Q) (_ : CompactSpace Q) (_ : TotallyDisconnectedSpace Q),
    (∃ a : Fin r → Q, FeS P a) ∧ curveGroupExtension P K Ω Q) ↔ FreeGroupExtensionExamples :=
  forall₂_congr fun r _ => curveGroupExtensionExampleExists_iff fun P Q _ _ => ∃ a : Fin r → Q, FeS P a
example : (∀ g : ℕ, ∃ (K Ω : Type) (_ : Field K) (_ : NumberField K) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω)
    (_ : CharZero (algebraicClosure K Ω)) (_ : IsAlgClosed (algebraicClosure K Ω)) (L : IntermediateField K Ω) (V : ValuationSubring Ω),
    Cv L ∅ ∧ IsFunctionFieldOfGenus (algebraicClosure K Ω) (GeometricFunctionField L) g ∧ IsPlaceTrivialOnConstants K V) ↔ MarkedCurvesOverNumberFieldsExist := by
  refine forall_congr' fun g => ⟨?_, ?_⟩
  · rintro ⟨K, Ω, _, _, _, _, _, _, _, L, V, ⟨a, b, c, d, -⟩, e, f⟩
    exact ⟨K, Ω, _, ‹_›, _, _, ‹_›, ‹_›, ‹_›, L, {V.comap (algebraMap L Ω)}, ⟨a, b, c, d, Set.finite_singleton _⟩, e, V, f, rfl⟩
  · rintro ⟨K, Ω, _, _, _, _, _, _, _, L, C, ⟨a, b, c, d, -⟩, e, V, f, -⟩
    exact ⟨K, Ω, _, ‹_›, _, _, ‹_›, ‹_›, ‹_›, L, V, ⟨a, b, c, d, Set.finite_empty⟩, e, f⟩

theorem curveGroupExtension_of_ker_eq {K Ω Q : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Group Q] [TopologicalSpace Q]
    [IsTopologicalGroup Q] [T2Space Q] {M : IntermediateField K Ω} {D : Set (ValuationSubring M)} (hC : Cv M D) {P : Set ℕ}
    (h : Ge M →* Q) (h1 : Continuous h) (h2 : Function.Surjective h) (hk : h.ker = NuS M D P) :
    CompactSpace Q ∧ TotallyDisconnectedSpace Q ∧ curveGroupExtension P K Ω Q := by
  have := hC.2.2.2.1
  have := isGalois_of_isAlgClosed_of_charZero M
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  obtain ⟨⟨c1, c2, c3⟩, -⟩ := res_main K Ω M D hC P Q h h1 h2 hk.ge
  have hN : (h.ker.map (Ge M).subtype).Normal :=
    hk ▸ (kl_main 2 P K Ω M M le_rfl D _ hC.1 hC.1 hC.2.1 hC.2.2.2.2 rfl).2.1
  obtain ⟨E, _, _, _, _, j, i, j1, j2, i1, i2, i3, i4⟩ := FreeGroupTowers.exists_quotient_by_ker_map_subtype (Ge M) (isClosed_Ge M) h h1 h2 hN
  let A := algebraicClosure K Ω
  have : IsGalois K A := inferInstance
  let r := restrictRestrictAlgEquivMapHom K A M Ω
  have ra : ∀ s (x : A), (r s x : Ω) = s x := restrictRestrictAlgEquivMapHom_apply A M
  have rk : ∀ s, r s = 1 ↔ s ∈ Ge M := fun s => by
    rw [mem_Ge_iff_fixes_algebraic]
    refine ⟨fun hs x hx => ?_, fun hs => AlgEquiv.ext fun x => Subtype.ext ?_⟩
    · have := ra s ⟨x, mem_algebraicClosure_iff.2 hx⟩
      rw [hs] at this
      exact this.symm
    · exact (ra s x).trans (hs _ (mem_algebraicClosure_iff.1 x.2))
  have le : i.ker ≤ r.ker := fun s hs => (rk s).2 (Subgroup.map_subtype_le _ (i3.le hs))
  let π : E →* (A ≃ₐ[K] A) := i.liftOfRightInverse _ (Function.rightInverse_surjInv i2) ⟨r, le⟩
  have e : ∀ s, π (i s) = r s := fun x => i.liftOfRightInverse_comp_apply _ _ _ x
  refine ⟨c1, c2, c3, M, D, E, _, _, ‹_›, ‹_›, j, i, π, hC, ⟨j1, j2, fun y => ⟨fun hy => ?_, ?_⟩⟩, ⟨i1, i2⟩,
    fun s c => by rw [e, ra], SetLike.ext_iff.1 (hk ▸ i3)⟩
  · obtain ⟨s, rfl⟩ := i2 y
    exact ⟨_, i4 ⟨s, (rk s).1 ((e s).symm.trans hy)⟩⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨x, rfl⟩ := h2 q
    rw [i4, e]
    exact (rk _).2 x.2

theorem exists_complete_curve_genus_numberField (g : ℕ) : ∃ (K Ω : Type) (_ : Field K) (_ : NumberField K) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω)
    (_ : CharZero (algebraicClosure K Ω)) (_ : IsAlgClosed (algebraicClosure K Ω)) (M : IntermediateField K Ω),
    Cv M ∅ ∧ IsFunctionFieldOfGenus (algebraicClosure K Ω) (GeometricFunctionField M) g := by
  obtain ⟨K, Ω, _, iK, hK, _, _, _, _, _, M, -, -, hM, -, hG, -⟩ := curveWithDoubleCoverExists_holds ℚ g
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  obtain rfl : iK = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  exact ⟨K, Ω, _, ⟨⟩, _, _, ‹_›, ‹_›, ‹_›, M, hM, hG⟩

theorem memC_holds₂ : SurfaceGroupExtensionExamples := fun g hg => (curveGroupExtensionExampleExists_iff _).1 fun P => by
  obtain ⟨K, Ω, _, _, _, _, _, _, _, M, hM, hG⟩ := exists_complete_curve_genus_numberField g
  have : Algebra.IsAlgebraic ℚ (algebraicClosure K Ω) := Algebra.IsAlgebraic.trans ℚ K _
  obtain ⟨Q, _, _, _, _, a, b, h, hS, h1, h2, hk⟩ := completeCurveProPGroup_holds K Ω M ∅ hM 2 P g
    ⟨(IsAlgClosed.lift : algebraicClosure K Ω →ₐ[ℚ] Qb 2).toRingHom⟩ hG hg
  obtain ⟨c1, c2, c3⟩ := curveGroupExtension_of_ker_eq hM h h1 h2 hk
  exact ⟨K, Ω, Q, _, ‹_›, _, _, ‹_›, _, _, ‹_›, c1, c2, ⟨a, b, hS⟩, c3⟩

theorem memF_of_memR (h : FreeQuotientExamplesNumberField) : FreeGroupExtensionExamples := fun r hr => (curveGroupExtensionExampleExists_iff _).1 fun P => by
  obtain ⟨K, Ω, Q, _, _, _, _, _, L, M, C, D, _, _, _, _, a, h, i, -, hL, hS, h1, h2, -, -, lt, hM, hk, hi⟩ := h P r hr
  have := hL.2.2.2.1
  have := hM.2.2.2.1
  obtain ⟨c1, c2, c3⟩ := curveGroupExtension_of_ker_eq hM i (continuous_geometricGroup_hom_of_compatible hL.1 h i h1 hi) (fun q => by
    obtain ⟨s, rfl⟩ := h2 q
    obtain ⟨t, ht⟩ := exists_geometricGroup_eq_of_le lt.le s
    exact ⟨t, hi s t ht⟩) hk
  exact ⟨K, Ω, Q, _, ‹_›, _, _, ‹_›, _, _, ‹_›, c1, c2, ⟨a, hS⟩, c3⟩

theorem memB_holds : MarkedCurvesOverNumberFieldsExist := fun g => by
  obtain ⟨K, Ω, _, _, _, _, _, _, _, M, ⟨a, b, c, d, -⟩, hG⟩ := exists_complete_curve_genus_numberField g
  obtain ⟨W, -⟩ := exists_place_order_function hG
  obtain ⟨V, hV, -⟩ := rep_up (GeometricFunctionField M).val W
  exact ⟨K, Ω, _, ‹_›, _, _, ‹_›, ‹_›, ‹_›, M, {V.comap (algebraMap M Ω)}, ⟨a, b, c, d, Set.finite_singleton _⟩, hG, V, hV, rfl⟩
end ProPGrothendieck.ProSigmaFreeGroups
