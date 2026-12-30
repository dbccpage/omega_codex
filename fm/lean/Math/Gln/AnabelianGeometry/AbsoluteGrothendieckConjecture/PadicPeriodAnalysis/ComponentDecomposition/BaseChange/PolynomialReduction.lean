import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.BaseChange.FromApproximations

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def lieCoordPolySubring (S : W4Base p Cp G) (C1 : Subfield Cp) : Subring S.PS :=
  Subring.closure ({f | ∃ c ∈ C1, f = C c} ∪ {X 0} ∪
    Set.range (fun j : Fin S.d => C (S.ta j.succ) * X (0 : Fin S.g)) ∪
    Set.range (fun l : Fin S.e => (X l.succ : S.PS)))

theorem mem_OP_top (S : W4Base p Cp G) {f : S.PS} (h : IsRestricted S.rad f) :
    f ∈ S.PolydiscTateAlgebra ⊤ :=
  ⟨h, fun _ => Subfield.mem_top _⟩

theorem X_mem_OP_top (S : W4Base p Cp G) (i : Fin S.g) : (X i : S.PS) ∈ S.PolydiscTateAlgebra ⊤ :=
  mem_OP_top S (isRestricted_monomial S.rad _ _)

theorem fieldLift_C_mem_OP_top (S : W4Base p Cp G) (c : Cp) : (C c : S.PS) ∈ S.PolydiscTateAlgebra ⊤ :=
  mem_OP_top S (isRestricted_C S.rad c)

theorem lieCoordPolySubring_le (S : W4Base p Cp G) (C1 : Subfield Cp) : lieCoordPolySubring S C1 ≤ S.PolydiscTateAlgebra ⊤ := by
  refine Subring.closure_le.2 ?_
  rintro f (((⟨c, -, rfl⟩ | hf) | ⟨j, rfl⟩) | ⟨l, rfl⟩)
  · exact fieldLift_C_mem_OP_top S c
  · rw [Set.mem_singleton_iff.1 hf]; exact X_mem_OP_top S 0
  · exact mul_mem (fieldLift_C_mem_OP_top S _) (X_mem_OP_top S 0)
  · exact X_mem_OP_top S _

def approxByLieCoordPoly (S : W4Base p Cp G) (E C1 : Subfield Cp) : Prop :=
  ∀ (s : Finset (padicRationalSpace p S.h)) (f : padicRationalSpace p S.h → S.PS), (∀ a ∈ s, f a ∈ S.PolydiscTateAlgebra E) →
    ∀ ε : ℝ, 0 < ε → ∃ q ∈ S.PolydiscTateAlgebra S.F', 0 < S.gauss q ∧ ∃ g : padicRationalSpace p S.h → S.PS,
      ∀ a ∈ s, g a ∈ lieCoordPolySubring S C1 ∧ S.gauss (q * f a - g a) ≤ ε * S.gauss q

def componentBoundLiePoly (S : W4Base p Cp G) (C1 : Subfield Cp) (K : ℝ) : Prop :=
  ∀ n : ℕ, S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) →
    ∀ (s : Finset (padicRationalSpace p S.h)) (g : padicRationalSpace p S.h → S.PS),
      (∀ a ∈ s, a ∈ S.lat n ∧ g a ∈ lieCoordPolySubring S C1) →
      (∀ a ∈ s, ∀ b ∈ s, a - b ∈ AddSubgroup.closure S.T → a = b) →
      ∀ a ∈ s, S.gauss (g a) ≤ K * S.snorm (∑ b ∈ s, S.mono b (g b))

theorem approxByBoundedComponents_of (S : W4Base p Cp G) {E C1 : Subfield Cp} {K : ℝ}
    (hA : approxByLieCoordPoly S E C1) (hD : componentBoundLiePoly S C1 K) : approxByBoundedComponents S E K := by
  intro n hT s f hf hdist ε hε
  obtain ⟨q, hq, hq0, g, hg⟩ := hA s f (fun a ha => (hf a ha).2) ε hε
  refine ⟨q, hq, hq0, g, fun a ha => ⟨lieCoordPolySubring_le S C1 (hg a ha).1, (hg a ha).2⟩, ?_⟩
  exact hD n hT s g (fun a ha => ⟨(hf a ha).1, (hg a ha).1⟩) hdist

def componentBoundBaseFieldLiePoly (S : W4Base p Cp G) : Prop :=
  W4Norm S → S.taAreMonomialVariables → KummerSupNormMultiplicative S → SubfieldGroupRingComponentBound S →
    ∃ E C1 : Subfield Cp, IsClosed (E : Set Cp) ∧ S.C ≤ E ∧ (∀ j, S.ta j ∈ E) ∧ E ≤ S.F' ∧
      isFinitelySpannedOver E S.F' ∧ approxByLieCoordPoly S E C1 ∧ ∃ K : ℝ, 0 ≤ K ∧ componentBoundLiePoly S C1 K

theorem componentBoundBaseField'_of (S : W4Base p Cp G) (h : componentBoundBaseFieldLiePoly S) : componentBoundBaseFieldApprox S := by
  intro hW hmono apply_eq_root_pow_mul hDC
  obtain ⟨E, C1, hEc, hCE, htaE, hEF', hfin, hA, K, hK0, hD⟩ := h hW hmono apply_eq_root_pow_mul hDC
  exact ⟨E, hEc, hCE, htaE, hEF', hfin, K, hK0, approxByBoundedComponents_of S hA hD⟩

theorem Lift_of'' (S : W4Base p Cp G) (hfin : componentBoundFiniteExtension S)
    (hbase : componentBoundBaseFieldLiePoly S) : componentBoundLiftToTate S :=
  componentBoundLiftToTate_of_baseFieldApprox S hfin (componentBoundBaseField'_of S hbase)

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift
