import Gln.ArtinConjecture.GaloisFields.TraceFormula.TrivialSlices.LocalConstancy
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix Topology IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TrivialSliceTruncatedMeasures
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8

section Rs
variable {k : Fld} [NumberField k] [IsCMField k]

theorem norm_nat_le (w : RamanujanSelberg.Pl k) (m : ℕ) : ‖(m : w.adicCompletion k)‖ ≤ 1 := by
  have := FinitePlace.norm_le_one (K := k) w (m : 𝓞 k)
  simpa [map_natCast] using this

theorem norm_absNorm_lt (w : RamanujanSelberg.Pl k) : ‖((Ideal.absNorm w.asIdeal : ℕ) : w.adicCompletion k)‖ < 1 := by
  have := (FinitePlace.norm_lt_one_iff_mem (K := k) w ((Ideal.absNorm w.asIdeal : ℕ) : 𝓞 k)).2 (Ideal.absNorm_mem _)
  simpa [map_natCast] using this

theorem absNorm_pos (w : RamanujanSelberg.Pl k) : 0 < Ideal.absNorm w.asIdeal :=
  Nat.pos_of_ne_zero fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)

theorem norm_prod_nat_lt {ι : Type} (F : Finset ι) (f : ι → ℕ) (i : ι) (hi : i ∈ F) (w : RamanujanSelberg.Pl k)
    (h : ‖(f i : w.adicCompletion k)‖ < 1) : ‖((∏ j ∈ F, f j : ℕ) : w.adicCompletion k)‖ < 1 := by
  rw [Nat.cast_prod, norm_prod, ← Finset.mul_prod_erase _ _ hi]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => norm_nat_le _ _)

theorem exists_L2 {ι : Type} (F : Finset ι) (p₁ p₂ : ι → RamanujanSelberg.Pl k) (ε : ι → ℝ) (hε : ∀ i, 0 < ε i) :
    ∃ L : ℕ, 0 < L ∧ ∀ i ∈ F, ‖(L : (p₁ i).adicCompletion k)‖ < ε i ∧ ‖(L : (p₂ i).adicCompletion k)‖ < ε i := by
  set m : ℕ := ∏ i ∈ F, (Ideal.absNorm (p₁ i).asIdeal * Ideal.absNorm (p₂ i).asIdeal) with hm
  have hm0 : 0 < m := Finset.prod_pos fun i _ => Nat.mul_pos (absNorm_pos _) (absNorm_pos _)
  have hlt : ∀ i ∈ F, ‖(m : (p₁ i).adicCompletion k)‖ < 1 ∧ ‖(m : (p₂ i).adicCompletion k)‖ < 1 := by
    intro i hi
    refine ⟨norm_prod_nat_lt F _ i hi _ ?_, norm_prod_nat_lt F _ i hi _ ?_⟩
    · rw [Nat.cast_mul, norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (norm_absNorm_lt _) (norm_nat_le _ _)
    · rw [Nat.cast_mul, norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right (norm_nat_le _ _) (norm_nonneg _) (norm_absNorm_lt _)
  have hex : ∀ i, ∃ e : ℕ, i ∈ F → ‖(m : (p₁ i).adicCompletion k)‖ ^ e < ε i ∧ ‖(m : (p₂ i).adicCompletion k)‖ ^ e < ε i := by
    intro i
    by_cases hi : i ∈ F
    · obtain ⟨e₁, h₁⟩ := exists_pow_lt_of_lt_one (hε i) (hlt i hi).1
      obtain ⟨e₂, h₂⟩ := exists_pow_lt_of_lt_one (hε i) (hlt i hi).2
      refine ⟨max e₁ e₂, fun _ => ⟨?_, ?_⟩⟩
      · exact lt_of_le_of_lt (pow_le_pow_of_le_one (norm_nonneg _) (hlt i hi).1.le (le_max_left _ _)) h₁
      · exact lt_of_le_of_lt (pow_le_pow_of_le_one (norm_nonneg _) (hlt i hi).2.le (le_max_right _ _)) h₂
    · exact ⟨0, fun h => absurd h hi⟩
  choose e he using hex
  refine ⟨m ^ (F.sup e), pow_pos hm0 _, fun i hi => ⟨?_, ?_⟩⟩
  · rw [Nat.cast_pow, norm_pow]
    exact lt_of_le_of_lt (pow_le_pow_of_le_one (norm_nonneg _) (hlt i hi).1.le (Finset.le_sup hi)) (he i hi).1
  · rw [Nat.cast_pow, norm_pow]
    exact lt_of_le_of_lt (pow_le_pow_of_le_one (norm_nonneg _) (hlt i hi).2.le (Finset.le_sup hi)) (he i hi).2

end Rs
end ArtinGaloisProofs.TrivialSliceTruncatedMeasures
