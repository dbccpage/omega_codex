import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.HorizontalGeneration.TaylorFromUnits

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def nakayamaWithoutNorm (S : W4Base p Cp G) (L : LeafData S) : Prop :=
  ∀ n, L.n0 ≤ n → ∀ JA : Set S.Ainf, JA ⊆ S.A n ⊤ →
    (∀ a ∈ JA, ∀ b ∈ JA, a + b ∈ JA) → (∀ x ∈ S.A n ⊤, ∀ b ∈ JA, x * b ∈ JA) →
    (∃ g ∈ S.A n ⊤, 1 + S.mono 0 (MvPowerSeries.X 0) * g ∈ JA) →
    ∃ h ∈ S.PolydiscTateAlgebra ⊤, S.mono 0 (1 + MvPowerSeries.X 0 * h) ∈ JA

variable {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem stableLevelIdealEqTop_of0 (h3 : nakayamaWithoutNorm S L) (h4 : taylorDerivStableIdealContainsOne S) :
    stableLevelIdealEqTop Y := by
  intro n hn JA hJA hadd hmul hdA hg
  obtain ⟨h, hh, hmono⟩ := h3 n hn JA hJA hadd hmul hg
  have hp0 : ((p : Cp) ^ n) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  let J0 : Set S.PS := {f | f ∈ S.PolydiscTateAlgebra ⊤ ∧ S.mono 0 f ∈ JA}
  have h1 := h4 J0 (fun f hf => hf.1)
    (fun a ha b hb => ⟨(S.PolydiscTateAlgebra ⊤).add_mem ha.1 hb.1, by
      rw [mono_add₂]; exact hadd _ ha.2 _ hb.2⟩)
    (fun f hf b hb => ⟨(S.PolydiscTateAlgebra ⊤).mul_mem hf hb.1, by
      rw [mono_zero_mul]; exact hmul _ (mono_zero_mem_A n hf) _ hb.2⟩)
    (fun b hb => ⟨pderiv_OP hb.1, by
      have e1 : S.mono 0 (MvPowerSeries.C ((p : Cp) ^ n)⁻¹) * Y.dA n (S.mono 0 b) =
          S.mono 0 (MvPowerSeries.pderiv (R := Cp) 0 b) := by
        rw [Y.levelDeriv_monomial, ← mono_zero_mul, be_zero_eq_zero, map_zero, zero_mul, zero_add,
          ← mul_assoc, ← map_mul, inv_mul_cancel₀ hp0, map_one, one_mul]
      rw [← e1]
      exact hmul _ (mono_zero_mem_A n (C_mem_OP_top₂ _)) _ (hdA _ hb.2)⟩)
    ⟨h, hh, (S.PolydiscTateAlgebra ⊤).add_mem (S.PolydiscTateAlgebra ⊤).one_mem ((S.PolydiscTateAlgebra ⊤).mul_mem X_OP hh), hmono⟩
  have h2 := h1.2
  rw [mono_zero_one_eq_one] at h2
  exact h2

theorem horizontalGeneration_of_nakayama_of_unitOfSmallWeights (N : leafBundle S L Y) (h3 : nakayamaWithoutNorm S L)
    (hU : unitOfSmallWeights S) : horizontalGeneration N :=
  horizontalGeneration_of_stableIdealExtendsToUnit N (stableIdealExtendsToUnit_of_stableLevelIdealEqTop (stableLevelIdealEqTop_of0 h3 (taylorDerivStableIdealContainsOne_of_unit S hU)))

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
