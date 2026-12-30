import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.RankInduction
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.WhittakerSums.SumFormula

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.InvariantSumMap
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.Proofs₂.PoincareSumExpansion

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

def cg (hw : CongruenceSubgroupWeakApproximation) (T : Finset (Pl k)) (M : (Ad k)ˣ) (g : G k n) : GL (Fin n) k := ((hw k n T M).2.2 g).1.choose

theorem cg_spec (hw : CongruenceSubgroupWeakApproximation) (T : Finset (Pl k)) (M : (Ad k)ˣ) (g : G k n) : Cong T M (rat (cg hw T M g) * g) :=
  ((hw k n T M).2.2 g).1.choose_spec

def InvariantExtendedSum (hw : CongruenceSubgroupWeakApproximation) (T : Finset (Pl k)) (M : (Ad k)ˣ) (a : G k m → ℂ) (W : G k (m + 1) → ℂ) (g : G k (m + 1)) : ℂ :=
  uw a W (rat (cg hw T M g) * g)

theorem th_eq (hw : CongruenceSubgroupWeakApproximation) (T : Finset (Pl k)) (M : (Ad k)ˣ) (u : G k n → ℂ)
    (hK : ∀ δ, Cong T M (rat δ : G k n) → ∀ x, u (rat δ * x) = u x) (g : G k n) (δ : GL (Fin n) k)
    (hδ : Cong T M (rat δ * g)) : u (rat (cg hw T M g) * g) = u (rat δ * g) := by
  obtain ⟨-, -, h⟩ := hw k n T M
  have h0 := cg_spec hw T M g
  set γ0 := cg hw T M g
  have e : (rat (γ0 * δ⁻¹) : G k n) = (rat γ0 * g) * (rat δ * g)⁻¹ := by
    rw [map_mul, map_inv]; group
  have hP : Cong T M (rat (γ0 * δ⁻¹) : G k n) := by
    rw [e]; exact ((h _).2 h0).2 _ ((h _).2 hδ).1
  have := hK _ hP (rat δ * g)
  rw [e, inv_mul_cancel_right] at this
  exact this

theorem uw_right_translate (a : G k m → ℂ) (W : G k (m + 1) → ℂ) (x y : G k (m + 1)) :
    uw a (fun g => W (g * y)) x = uw a W (x * y) := by
  simp only [uw_eq_tsum₂, mul_assoc]

theorem uw_mul_eq_of_lev_of_near {a : G k m → ℂ} {W : G k (m + 1) → ℂ} {M : (Ad k)ˣ} (hL : Lev Set.univ M W) (x y : G k (m + 1))
    (hy : Near Set.univ 0 M y) : uw a W (x * y) = uw a W x := by
  simp only [uw_eq_tsum₂]
  congr 1; funext γ
  rw [← mul_assoc, hL y _ hy]

theorem continuous_uw [AdeleTopologyProperties k] {a : G k m → ℂ} {W : G k (m + 1) → ℂ} (hW : Continuous W)
    (hb : ∀ C : Set (G k (m + 1)), IsCompact C → ∃ b : RationalUnipotentCosets k m → ℝ, Summable b ∧ ∀ g ∈ C, ∀ γ,
      ‖W (up m.le_succ (rat γ.out) * g) * a (rat γ.out)‖ ≤ b γ) : Continuous (uw a W) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨C, hCc, hC⟩ := exists_compact_mem_nhds x
  obtain ⟨b, hbs, hbb⟩ := hb C hCc
  have hc : ContinuousOn (fun g => ∑' γ : RationalUnipotentCosets k m, W (up m.le_succ (rat γ.out) * g) * a (rat γ.out)) C :=
    continuousOn_tsum (fun γ => ((hW.comp (continuous_const.mul continuous_id)).mul continuous_const).continuousOn)
      hbs (fun γ g hg => hbb g hg γ)
  have e : uw a W = fun g => ∑' γ : RationalUnipotentCosets k m, W (up m.le_succ (rat γ.out) * g) * a (rat γ.out) := by
    funext g; exact uw_eq_tsum₂ a W g
  rw [e]; exact hc.continuousAt hC

theorem summable_uw_term {a : G k m → ℂ} {W : G k (m + 1) → ℂ}
    (hb : ∀ C : Set (G k (m + 1)), IsCompact C → ∃ b : RationalUnipotentCosets k m → ℝ, Summable b ∧ ∀ g ∈ C, ∀ γ,
      ‖W (up m.le_succ (rat γ.out) * g) * a (rat γ.out)‖ ≤ b γ) (x : G k (m + 1)) :
    Summable fun γ : RationalUnipotentCosets k m => W (up m.le_succ (rat γ.out) * x) * a (rat γ.out) := by
  obtain ⟨b, hbs, hbb⟩ := hb {x} isCompact_singleton
  exact Summable.of_norm_bounded hbs fun γ => hbb x rfl γ

theorem uw_sum_smul {ι : Type} (s : Finset ι) (c : ι → ℂ) (a : G k m → ℂ) (W : ι → G k (m + 1) → ℂ) (x : G k (m + 1))
    (hs : ∀ r ∈ s, Summable fun γ : RationalUnipotentCosets k m => W r (up m.le_succ (rat γ.out) * x) * a (rat γ.out)) :
    uw a (∑ r ∈ s, c r • W r) x = ∑ r ∈ s, c r * uw a (W r) x := by
  simp only [uw_eq_tsum₂, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Summable.tsum_finsetSum (fun r hr => ((hs r hr).mul_left (c r)).congr fun γ => by ring)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← tsum_mul_left]
  congr 1; funext γ; ring

end GeneralLinearForms.Proofs₂.InvariantSumMap
