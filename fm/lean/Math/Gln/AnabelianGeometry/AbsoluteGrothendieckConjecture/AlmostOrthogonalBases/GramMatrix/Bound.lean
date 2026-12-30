import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.GramMatrix.Units
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SupNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.NormLemmas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.Evaluation

namespace AbsoluteGrothendieck.UniformSenBounds.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base MvPowerSeries Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

theorem snorm_apply_le_vectorSpectralNorm {k : ℕ} (v : Fin k → S.Ainf) (i : Fin k) :
    S.snorm (v i) ≤ vectorSpectralNorm S v := by
  show S.snorm (v i) ≤ ⨆ j, S.snorm (v j)
  exact le_ciSup (Set.finite_range fun j => S.snorm (v j)).bddAbove i

theorem zero_le_vectorSpectralNorm {k : ℕ} (v : Fin k → S.Ainf) : 0 ≤ vectorSpectralNorm S v :=
  Real.iSup_nonneg fun i => AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.snorm_nonneg₂ S (v i)

theorem snorm_mul_le_of_mem_level {n : ℕ} {x y : S.Ainf} (hx : x ∈ S.A n ⊤) (hy : y ∈ S.A n ⊤) :
    S.snorm (x * y) ≤ S.snorm x * S.snorm y :=
  AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_mul_le S (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.A_le_R0 S n hx)
    (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.A_le_R0 S n hy)

theorem snorm_finset_sum_le_of_mem_level {n : ℕ} {ι : Type*} (s : Finset ι) (x : ι → S.Ainf)
    (hx : ∀ i ∈ s, x i ∈ S.A n ⊤) {B : ℝ} (hB : 0 ≤ B) (h : ∀ i ∈ s, S.snorm (x i) ≤ B) :
    S.snorm (∑ i ∈ s, x i) ≤ B :=
  (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.hasRestrictedRepresentative_sum_and_snorm_le S s x
    (fun i hi => AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.hasRep_of_mem S (hx i hi)) hB h).2

theorem mem_A_top_of_mem_A (n : ℕ) {x : S.Ainf} (hx : x ∈ S.A n S.F') : x ∈ S.A n ⊤ :=
  S.levelAlgebra_mono_subfield n le_top hx

theorem mono_zero_mem_level_of_mem (n : ℕ) {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra S.F') : S.mono 0 f ∈ S.A n S.F' :=
  Subring.subset_closure ⟨0, zero_mem _, f, hf, rfl⟩

theorem snorm_one_le_one : S.snorm 1 ≤ 1 :=
  (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.tate_snorm_le_qnorm S 1).trans (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.qnorm_one_le S)

theorem bilinear_expansion_eq_sum_gram {m Q Q' : ℕ} (w : Fin m → Fin Q → S.Ainf) (w' : Fin m → Fin Q' → S.Ainf)
    (Bn : Matrix (Fin Q) (Fin Q') S.Ainf) (Gr : Matrix (Fin m) (Fin m) S.PS)
    (hGrw : ∀ i k, S.mono 0 (Gr i k) = ∑ j, ∑ l, w i j * Bn j l * w' k l)
    (lam : Fin m → S.PS) (mu : Fin m → S.Ainf) :
    ∑ j, ∑ l, (∑ i, S.mono 0 (lam i) • w i) j * Bn j l * (∑ k, mu k • w' k) l =
      ∑ k, mu k * S.mono 0 (∑ i, lam i * Gr i k) := by
  have key : ∀ T : Fin Q → Fin Q' → Fin m → Fin m → S.Ainf,
      ∑ a, ∑ b, ∑ c, ∑ d, T a b c d = ∑ c, ∑ d, ∑ a, ∑ b, T a b c d := by
    intro T
    calc ∑ a, ∑ b, ∑ c, ∑ d, T a b c d = ∑ a, ∑ c, ∑ b, ∑ d, T a b c d :=
          sum_congr rfl fun a _ => sum_comm
      _ = ∑ c, ∑ a, ∑ b, ∑ d, T a b c d := sum_comm
      _ = ∑ c, ∑ a, ∑ d, ∑ b, T a b c d :=
          sum_congr rfl fun c _ => sum_congr rfl fun a _ => sum_comm
      _ = ∑ c, ∑ d, ∑ a, ∑ b, T a b c d := sum_congr rfl fun c _ => sum_comm
  have hR : ∑ k, mu k * S.mono 0 (∑ i, lam i * Gr i k) =
      ∑ i, ∑ k, ∑ j, ∑ l, S.mono 0 (lam i) * w i j * Bn j l * (mu k * w' k l) := by
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← monoZeroHom_apply, map_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_mul, monoZeroHom_apply, monoZeroHom_apply, hGrw]
    simp only [mul_sum]
    exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring
  have hL : ∑ j, ∑ l, (∑ i, S.mono 0 (lam i) • w i) j * Bn j l * (∑ k, mu k • w' k) l =
      ∑ j, ∑ l, ∑ i, ∑ k, S.mono 0 (lam i) * w i j * Bn j l * (mu k * w' k l) := by
    refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
  exact (hL.trans (key _)).trans hR.symm

end

end AbsoluteGrothendieck.UniformSenBounds.Core
