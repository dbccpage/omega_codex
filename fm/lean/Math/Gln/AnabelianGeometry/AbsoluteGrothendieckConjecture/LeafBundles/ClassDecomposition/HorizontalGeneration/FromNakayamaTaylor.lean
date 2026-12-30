import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.HorizontalGeneration.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.Connection

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem C_mem_OP_top₂ (c : Cp) : (MvPowerSeries.C c : S.PS) ∈ S.PolydiscTateAlgebra ⊤ :=
  Subring.mem_inf.2 ⟨MvPowerSeries.isRestricted_C _ _, fun _ => Subfield.mem_top _⟩

theorem X_OP : (MvPowerSeries.X 0 : S.PS) ∈ S.PolydiscTateAlgebra ⊤ := by
  refine Subring.mem_inf.2 ⟨?_, fun _ => Subfield.mem_top _⟩
  rw [MvPowerSeries.X_def]
  exact MvPowerSeries.isRestricted_monomial _ _ _

theorem mono_zero_mem_A (n : ℕ) {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra ⊤) : S.mono 0 f ∈ S.A n ⊤ :=
  mono_mem_A_of_mem_lat_of_mem_OP (S.lat n).zero_mem hf

theorem mono_zero_mul (f g : S.PS) : S.mono 0 (f * g) = S.mono 0 f * S.mono 0 g := by
  rw [mono_mul_mono_eq_mono_add_mul, add_zero]

theorem be_zero_eq_zero : S.be 0 = 0 := by
  have h := be_map_add (S := S) 0 0
  rw [add_zero] at h
  linear_combination -h

theorem jt_one₂ (n : ℕ) (hn : L.n0 ≤ n) : Y.jt n 1 = 1 := by
  have h := Y.jt_C n hn 1
  rw [map_one, mono_zero_one_eq_one] at h
  exact h

theorem stableLevelIdealEqTop_of (hW : W4Norm S) (h3 : nakayamaWithNorm S L) (h4 : taylorDerivStableIdealContainsOne S) :
    stableLevelIdealEqTop Y := by
  intro n hn JA hJA hadd hmul hdA hg
  obtain ⟨h, hh, hmono⟩ := h3 hW n hn JA hJA hadd hmul hg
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

theorem stableIdealExtendsToUnit_of_stableLevelIdealEqTop (hU : stableLevelIdealEqTop Y) : stableIdealExtendsToUnit Y := by
  classical
  intro n hn J hJR hadd hmul hds hg
  obtain ⟨g, hg, hgJ⟩ := hg
  let JA : Set S.Ainf := {z | ∃ (K : ℕ) (c : Fin K → S.PS) (x : Fin K → S.Ainf),
    (∀ l, c l ∈ J) ∧ (∀ l, x l ∈ S.A n ⊤) ∧ z = ∑ l, x l * Y.jt n (c l)}
  have hsub : JA ⊆ S.A n ⊤ := by
    rintro z ⟨K, c, x, hc, hx, rfl⟩
    exact Subring.sum_mem _ fun l _ => Subring.mul_mem _ (hx l) (Y.levelRestriction_mem₂ n hn _ (hJR (hc l)))
  have hJAadd : ∀ a ∈ JA, ∀ b ∈ JA, a + b ∈ JA := by
    rintro a ⟨K1, c1, x1, hc1, hx1, rfl⟩ b ⟨K2, c2, x2, hc2, hx2, rfl⟩
    refine ⟨K1 + K2, Fin.append c1 c2, Fin.append x1 x2, fun l => ?_, fun l => ?_, ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) l
      · rw [Fin.append_left]; exact hc1 i
      · rw [Fin.append_right]; exact hc2 i
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) l
      · rw [Fin.append_left]; exact hx1 i
      · rw [Fin.append_right]; exact hx2 i
    · rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
  have hJAmul : ∀ y ∈ S.A n ⊤, ∀ b ∈ JA, y * b ∈ JA := by
    rintro y hy b ⟨K, c, x, hc, hx, rfl⟩
    refine ⟨K, c, fun l => y * x l, hc, fun l => Subring.mul_mem _ hy (hx l), ?_⟩
    rw [Finset.mul_sum]
    simp_rw [mul_assoc]
  have hJAdA : ∀ b ∈ JA, Y.dA n b ∈ JA := by
    rintro b ⟨K, c, x, hc, hx, rfl⟩
    refine ⟨K + K, Fin.append c (fun l => Y.ds (c l)), Fin.append (fun l => Y.dA n (x l)) x,
      fun l => ?_, fun l => ?_, ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) l
      · rw [Fin.append_left]; exact hc i
      · rw [Fin.append_right]; exact hds _ (hc i)
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) l
      · rw [Fin.append_left]; exact dA_mem_A n n (hx i)
      · rw [Fin.append_right]; exact hx i
    · rw [map_sum, Fin.sum_univ_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Fin.append_left, Fin.append_right]
      rw [dA_mul_leibniz, Y.levelRestriction_leafDeriv n hn _ (hJR (hc l))]
  have hsF := Y.leafCoord_mem (Y.rho n) (Y.rho_mem n)
  have hT1 : (1 : S.PS) ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) := (tateAlgebraEqualRadius Cp S.g (Y.rho n)).one_mem
  have hel : ∃ g' ∈ S.A n ⊤, 1 + S.mono 0 (MvPowerSeries.X 0) * g' ∈ JA := by
    refine ⟨S.mono 0 (MvPowerSeries.C ((p : Cp) ^ n)⁻¹) * Y.jt n g,
      Subring.mul_mem _ (mono_zero_mem_A n (C_mem_OP_top₂ _)) (Y.levelRestriction_mem₂ n hn _ hg),
      1, fun _ => 1 + Y.sF * g, fun _ => 1, fun _ => hgJ, fun _ => (S.A n ⊤).one_mem, ?_⟩
    rw [Fin.sum_univ_one, one_mul,
      Y.jt_add n hn _ hT1 _ ((tateAlgebraEqualRadius Cp S.g (Y.rho n)).mul_mem hsF hg),
      jt_one₂ n hn, Y.jt_mul n hn _ hsF _ hg, Y.levelRestriction_leafCoord n hn, mono_zero_mul]
    ring
  obtain ⟨K, c, x, hc, hx, h1⟩ := hU n hn JA hsub hJAadd hJAmul hJAdA hel
  exact ⟨K, c, x, hc, hx, h1.symm⟩

theorem horizontalGeneration_of_nakayama_of_derivStableIdeal (N : leafBundle S L Y) (hW : W4Norm S) (h3 : nakayamaWithNorm S L)
    (h4 : taylorDerivStableIdealContainsOne S) : horizontalGeneration N :=
  horizontalGeneration_of_stableIdealExtendsToUnit N (stableIdealExtendsToUnit_of_stableLevelIdealEqTop (stableLevelIdealEqTop_of hW h3 h4))

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
