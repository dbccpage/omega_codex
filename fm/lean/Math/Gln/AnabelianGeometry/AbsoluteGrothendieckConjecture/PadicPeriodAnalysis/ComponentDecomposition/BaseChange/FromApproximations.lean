import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.BaseChange.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.BaseChange.ApproximateQuotients

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def approxByBoundedComponents (S : W4Base p Cp G) (E : Subfield Cp) (K : ℝ) : Prop :=
  ∀ n : ℕ, S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) →
    ∀ (s : Finset (padicRationalSpace p S.h)) (f : padicRationalSpace p S.h → S.PS),
      (∀ a ∈ s, a ∈ S.lat n ∧ f a ∈ S.PolydiscTateAlgebra E) →
      (∀ a ∈ s, ∀ b ∈ s, a - b ∈ AddSubgroup.closure S.T → a = b) →
      ∀ ε : ℝ, 0 < ε → ∃ q ∈ S.PolydiscTateAlgebra S.F', 0 < S.gauss q ∧ ∃ g : padicRationalSpace p S.h → S.PS,
        (∀ a ∈ s, g a ∈ S.PolydiscTateAlgebra ⊤ ∧ S.gauss (q * f a - g a) ≤ ε * S.gauss q) ∧
        ∀ a ∈ s, S.gauss (g a) ≤ K * S.snorm (∑ b ∈ s, S.mono b (g b))

theorem OP_mono (S : W4Base p Cp G) {E F : Subfield Cp} (h : E ≤ F) : S.PolydiscTateAlgebra E ≤ S.PolydiscTateAlgebra F :=
  fun _ hf => ⟨(Subring.mem_inf.1 hf).1, fun I => h ((Subring.mem_inf.1 hf).2 I)⟩

theorem componentBoundOver_mono (S : W4Base p Cp G) {E F : Subfield Cp} (h : E ≤ F) {K : ℝ}
    (hK : componentBoundOver S F K) : componentBoundOver S E K :=
  fun n hT s f hf hdist => hK n hT s f (fun a ha => ⟨(hf a ha).1, OP_mono S h (hf a ha).2⟩)
    hdist

theorem componentBoundOver_of_goodApprox (S : W4Base p Cp G) (hW : W4Norm S)
    (apply_eq_root_pow_mul : KummerSupNormMultiplicative S) {E : Subfield Cp} (hE : E ≤ S.F') {K : ℝ} (hK0 : 0 ≤ K)
    (hA : approxByBoundedComponents S E K) : componentBoundOver S E K := by
  intro n hT s f hf hdist
  exact gauss_le_mul_snorm_of_approx_mul S hW apply_eq_root_pow_mul S.F' S.F'_closed le_rfl n hT s f
    (fun a ha => ⟨(hf a ha).1, OP_mono S hE (hf a ha).2⟩) K hK0
    (hA n hT s f hf hdist)

def componentBoundBaseFieldApprox (S : W4Base p Cp G) : Prop :=
  W4Norm S → S.taAreMonomialVariables → KummerSupNormMultiplicative S → SubfieldGroupRingComponentBound S →
    ∃ E : Subfield Cp, IsClosed (E : Set Cp) ∧ S.C ≤ E ∧ (∀ j, S.ta j ∈ E) ∧ E ≤ S.F' ∧
      isFinitelySpannedOver E S.F' ∧ ∃ K : ℝ, 0 ≤ K ∧ approxByBoundedComponents S E K

theorem componentBoundBaseField_of (S : W4Base p Cp G) (h : componentBoundBaseFieldApprox S) : componentBoundBaseField S := by
  intro hW hmono apply_eq_root_pow_mul hDC
  obtain ⟨E, hEc, hCE, htaE, hEF', hfin, K, hK0, hA⟩ := h hW hmono apply_eq_root_pow_mul hDC
  exact ⟨E, hEc, hCE, htaE, hEF', hfin, K, componentBoundOver_of_goodApprox S hW apply_eq_root_pow_mul hEF' hK0 hA⟩

theorem componentBoundLiftToTate_of_baseFieldApprox (S : W4Base p Cp G) (hfin : componentBoundFiniteExtension S)
    (hbase : componentBoundBaseFieldApprox S) : componentBoundLiftToTate S :=
  componentBoundLiftToTate_of_baseField S hfin (componentBoundBaseField_of S hbase)

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift
