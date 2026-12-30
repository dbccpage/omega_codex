import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.Filtration.CoordinateMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.Lattice.OmegaPowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.PowerSeriesDivision.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.BinomialSeries.Main

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightLinearAlgebra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup MvPowerSeries Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem pC_single_eq_zero_of_eq_zero {h R m : ℕ} (π : padicIntMvPowerSeries p h →ₗ[ℤ_[p]] (Fin m → ℤ_[p])) (r : Fin R)
    {f : padicIntMvPowerSeries p h} (hf : π f = 0) : complexPadicCoordinates p π (Pi.single r f) = 0 := by
  funext q
  simp only [complexPadicCoordinates, pc, Pi.single_apply, Pi.zero_apply]
  split_ifs
  · simp [hf]
  · simp

theorem magnusImagesSpan_holds : SpanningStatement p := by
  classical
  intro H0 F _ _ ρ V W R m b q hB h act ab hP D U hF n j m' π hπ
  obtain ⟨hVW, -, hq, -⟩ := hB
  obtain ⟨-, -, -, hab, -⟩ := hP
  obtain ⟨hDm, hDb, hDq, -, -⟩ := hF
  have hT := BinomialCharacter.binomialCharacterProperties_holds p h
  set S := Submodule.span ℂ_[p] (Set.range fun y : W => complexPadicCoordinates p π (D (y : F))) with hS
  let A : Submodule ℤ_[p] (padicIntMvPowerSeries p h) :=
    Submodule.span ℤ_[p] (Set.range fun a : Fin h → ℤ_[p] => th p a)
  have hmul : ∀ f ∈ A, ∀ f' ∈ A, f * f' ∈ A := by
    intro f hf f' hf'
    have h1 : A * A ≤ A := by
      rw [Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨a', rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨a + a', hT.1 a a'⟩
    exact h1 (Submodule.mul_mem_mul hf hf')
  have h1A : (1 : padicIntMvPowerSeries p h) ∈ A := Submodule.subset_span ⟨0, hT.2.1⟩
  have hX : ∀ i, (X i : padicIntMvPowerSeries p h) ∈ A := fun i => by
    have h2 : (1 + X i : padicIntMvPowerSeries p h) ∈ A := Submodule.subset_span ⟨Pi.single i 1, hT.2.2.1 i⟩
    simpa using A.sub_mem h2 h1A
  have hXp : ∀ i k, (X i : padicIntMvPowerSeries p h) ^ k ∈ A := fun i k => by
    induction k with
    | zero => simpa using h1A
    | succ k ih => rw [pow_succ]; exact hmul _ ih _ (hX i)
  have hy : ∀ r : Fin (R + m), ∃ y ∈ W, D y = Pi.single r 1 := by
    intro r
    induction r using Fin.addCases with
    | left r => exact ⟨b r, hVW (b r).2, hDb r⟩
    | right k => exact ⟨q k, (hq k).1, hDq k⟩
  have hA : ∀ r, ∀ f ∈ A, complexPadicCoordinates p π (Pi.single r f) ∈ S := by
    intro r f hf
    obtain ⟨y, hyW, hDy⟩ := hy r
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨a, rfl⟩ := hf
      obtain ⟨v, hv, hav⟩ := hab a
      have e : (Pi.single r (th p a) : Fin (R + m) → padicIntMvPowerSeries p h) = D (v * y) - D v := by
        rw [hDm v hv y hyW, hDy, add_sub_cancel_left, hav]
        funext i
        rw [Pi.smul_apply, Pi.single_apply, Pi.single_apply]
        split_ifs <;> simp
      rw [e, FIL.padicComplexCoordinates_sub]
      exact S.sub_mem (Submodule.subset_span ⟨⟨v * y, W.mul_mem (hVW hv) hyW⟩, rfl⟩)
        (Submodule.subset_span ⟨⟨v, hVW hv⟩, rfl⟩)
    | zero => rw [Pi.single_zero, FIL.padicComplexCoordinates_zero]; exact S.zero_mem
    | add f g _ _ hf hg => rw [Pi.single_add, FIL.padicComplexCoordinates_add]; exact S.add_mem hf hg
    | smul c f _ hf => rw [Pi.single_smul, FIL.padicComplexCoordinates_smul]; exact S.smul_mem _ hf
  rw [eq_top_iff, ← FIL.fil_top p π hπ.1 n, GG, Submodule.span_le]
  rintro _ ⟨x, -, rfl⟩
  rw [← Finset.univ_sum_single x, FIL.padicComplexCoordinates_sum]
  refine Submodule.sum_mem _ fun r _ => ?_
  obtain ⟨c, hc⟩ := PowerSeriesDivision₂.div_main p h (p ^ n * j) (fun i => om p h n i ^ j)
    (fun i => JetLattice₂.omega_pow_eq_X_pow_add_p_mul p h n j i) (x r)
  set y := ∑ M, c M • ∏ i, (X i : padicIntMvPowerSeries p h) ^ (M i : ℕ) with hy'
  have hyA : y ∈ A := A.sum_mem fun M _ => A.smul_mem _
    (Finset.prod_induction _ (· ∈ A) (fun a b ha hb => hmul a ha b hb) h1A fun i _ => hXp i _)
  have hsp : Ideal.span (Set.range fun i => om p h n i ^ j) ≤ OmegaIdeal p h n ^ j := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact Ideal.pow_mem_pow (show om p h n i ∈ OmegaIdeal p h n from Ideal.subset_span ⟨i, rfl⟩) j
  have e : x r = y + (x r - y) := by abel
  rw [e, Pi.single_add, FIL.padicComplexCoordinates_add, pC_single_eq_zero_of_eq_zero p π r (FIL.fil_zero p π hπ (hsp hc)), add_zero]
  exact hA r y hyA

end
end AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightLinearAlgebra
