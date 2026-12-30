import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.GroupRingStatements

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def isFinitelySpannedOver (F0 F : Subfield Cp) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (e : ι → Cp), ∀ x ∈ F, ∃ a : ι → Cp, (∀ i, a i ∈ F0) ∧
    x = ∑ i, a i * e i

def componentBoundOver (S : W4Base p Cp G) (F : Subfield Cp) (K : ℝ) : Prop :=
  ∀ n : ℕ, S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) →
    ∀ (s : Finset (padicRationalSpace p S.h)) (f : padicRationalSpace p S.h → S.PS),
      (∀ a ∈ s, a ∈ S.lat n ∧ f a ∈ S.PolydiscTateAlgebra F) →
      (∀ a ∈ s, ∀ b ∈ s, a - b ∈ AddSubgroup.closure S.T → a = b) →
      ∀ a ∈ s, S.gauss (f a) ≤ K * S.snorm (∑ b ∈ s, S.mono b (f b))

def componentBoundFiniteExtension (S : W4Base p Cp G) : Prop :=
  W4Norm S → S.taAreMonomialVariables → KummerSupNormMultiplicative S → ∀ F0 F : Subfield Cp, IsClosed (F0 : Set Cp) →
    S.C ≤ F0 → (∀ j, S.ta j ∈ F0) →
    IsClosed (F : Set Cp) → S.F' ≤ F → F0 ≤ F → isFinitelySpannedOver F0 F → ∀ K : ℝ,
    componentBoundOver S F0 K → ∃ K' : ℝ, componentBoundOver S F K'

def componentBoundBaseField (S : W4Base p Cp G) : Prop :=
  W4Norm S → S.taAreMonomialVariables → KummerSupNormMultiplicative S → SubfieldGroupRingComponentBound S →
    ∃ F0 : Subfield Cp, IsClosed (F0 : Set Cp) ∧ S.C ≤ F0 ∧ (∀ j, S.ta j ∈ F0) ∧ F0 ≤ S.F' ∧
      isFinitelySpannedOver F0 S.F' ∧ ∃ K : ℝ, componentBoundOver S F0 K

theorem isFinitelySpannedOver_of_finOverF' (S : W4Base p Cp G) {F : Subfield Cp} (h : S.finOverF' F) :
    isFinitelySpannedOver S.F' F := by
  obtain ⟨bs, hbs⟩ := h
  refine ⟨bs, inferInstance, fun b => (b : Cp), fun x hx => ?_⟩
  obtain ⟨a, ha, rfl⟩ := hbs x hx
  refine ⟨fun b => a b, fun b => ha b, ?_⟩
  exact (Finset.sum_coe_sort bs (fun b => a b * b)).symm

theorem isFinitelySpannedOver_trans {F0 F1 F2 : Subfield Cp} (h01 : isFinitelySpannedOver F0 F1)
    (h12 : isFinitelySpannedOver F1 F2) : isFinitelySpannedOver F0 F2 := by
  obtain ⟨ι, hι, e, he⟩ := h01
  obtain ⟨κ, hκ, e', he'⟩ := h12
  refine ⟨κ × ι, inferInstance, fun q => e' q.1 * e q.2, fun x hx => ?_⟩
  obtain ⟨a, ha, rfl⟩ := he' x hx
  choose b hb hbe using fun j => he (a j) (ha j)
  refine ⟨fun q => b q.1 q.2, fun q => hb q.1 q.2, ?_⟩
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [hbe j]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem componentBound_iff_forall_componentBoundOver (S : W4Base p Cp G) :
    gaussFieldComponentBound S ↔ (W4Norm S → S.taAreMonomialVariables → ∀ F : Subfield Cp, IsClosed (F : Set Cp) → S.F' ≤ F →
      S.finOverF' F → ∃ CF : ℝ, componentBoundOver S F CF) := Iff.rfl

theorem componentBoundLiftToTate_of_baseField (S : W4Base p Cp G) (hfin : componentBoundFiniteExtension S) (hbase : componentBoundBaseField S) :
    componentBoundLiftToTate S := by
  intro apply_eq_root_pow_mul hDC hW hmono F hFc hF'F hF
  obtain ⟨F0, hF0c, hCF0, htaF0, hF0F', hspan, K, hK⟩ := hbase hW hmono apply_eq_root_pow_mul hDC
  exact hfin hW hmono apply_eq_root_pow_mul F0 F hF0c hCF0 htaF0 hFc hF'F (le_trans hF0F' hF'F)
    (isFinitelySpannedOver_trans hspan (isFinitelySpannedOver_of_finOverF' S hF)) K hK

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift
