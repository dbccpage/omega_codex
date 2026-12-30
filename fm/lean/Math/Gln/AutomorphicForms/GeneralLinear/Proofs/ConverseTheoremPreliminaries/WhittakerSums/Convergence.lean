import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.WhittakerSums.Reindexing

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentCosetSumReindexing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem invariant_rat_unipotent_of_equivariant (hb : St_base) (c : k) (A : G k m → ℂ) (hA : IsUnipotentEquivariant₃ c A) (y : GL (Fin m) k) (hy : Uni y) (g : G k m) :
    A (rat y * g) = A g := by
  have hq : IsUnipotentFromRow 0 (rat y : G k m) := ((hb.mat k m).map (Ad k) (algebraMap k (Ad k))).2.2.2 y |>.2.2.1 0 (((hb.mat k m).z0 y).1.1 hy)
  have hu : Uni (rat y : G k m) := ((hb.mat (Ad k) m).z0 _).1.2 hq
  have hs : sup 0 (rat y : G k m) = algebraMap k (Ad k) (sup 0 y) :=
    (((hb.mat k m).map (Ad k) (algebraMap k (Ad k))).2.2.2 y).2.1 0
  rw [hA _ _ hu, hs, ← map_mul, (hb.psi k).2.2.2.1, one_mul]

def fs (A : G k m → ℂ) (σ : ℝ) (h : G k m) : ℝ≥0∞ :=
  (⨆ o ∈ (BoundedEntriesSet₂ 2 : Set (G k m)), ‖A (h * o)‖ₑ) * ENNReal.ofReal (Real.exp (σ * lnd h))

theorem fs_meas (hb : St_base) (A : G k m → ℂ) (hc : Continuous A) (σ : ℝ) : Measurable (fs A σ) := by
  have h1 : LowerSemicontinuous fun h : G k m => ⨆ o ∈ (BoundedEntriesSet₂ 2 : Set (G k m)), ‖A (h * o)‖ₑ :=
    lowerSemicontinuous_biSup fun o _ => ((hc.comp (continuous_mul_const o)).enorm).lowerSemicontinuous
  have h2 : Continuous (lnd : G k m → ℝ) := (hb.om k m).lnd.1
  exact h1.measurable.mul
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul h2)).measurable)

theorem fs_rat (hb : St_base) (A : G k m → ℂ) (σ : ℝ) (γ : GL (Fin m) k) (g : G k m) :
    fs A σ (rat γ * g) = (⨆ o ∈ (BoundedEntriesSet₂ 2 : Set (G k m)), ‖A (rat γ * (g * o))‖ₑ) * ENNReal.ofReal (Real.exp (σ * lnd g)) := by
  unfold fs
  rw [(hb.om k m).lnd.2.1, (hb.om k m).lnd.2.2, zero_add]
  simp only [mul_assoc]

theorem fs_inv (hb : St_base) (c : k) (A : G k m → ℂ) (hA : IsUnipotentEquivariant₃ c A) (σ : ℝ) (y : GL (Fin m) k) (hy : Uni y) (g : G k m) :
    fs A σ (rat y * g) = fs A σ g := by
  rw [fs_rat hb]
  simp only [invariant_rat_unipotent_of_equivariant hb c A hA y hy]
  rfl

theorem dense [AdeleTopologyProperties k] (hb : St_base) (hL : St_L1) (hU : UnfoldingNonnegative) (c : k) (A : G k m → ℂ) (hG : IsGaugeDominated A) (hA : IsUnipotentEquivariant₃ c A) :
    ∃ σ : ℝ, Dense {g : G k m | ∑' γ : RationalUnipotentCosets k m, fs A σ (rat γ.out * g) < ⊤} := by
  obtain ⟨σ, hσ⟩ := hL k m A hG
  refine ⟨σ, ?_⟩
  have hfin := hσ σ le_rfl 2
  obtain ⟨hcnt, hunf⟩ := hU k m
  haveI := hcnt
  have hm := fs_meas hb A hG.1 σ
  have hi0 : IsInvariantRationalUnipotentFromRow 0 (fs A σ) := fun γ g hγ => fs_inv hb c A hA σ γ (((hb.mat k m).z0 γ).1.2 hγ) g
  have hN : IsRationalUnipotentInvariant (fs A σ) := rationalUnipotentInvariant_of_forall _ fun y hy g => fs_inv hb c A hA σ y hy g
  set Φ : G k m → ℝ≥0∞ := fun g => ∑' γ : RationalUnipotentCosets k m, fs A σ (rat γ.out * g) with hΦ
  have hΦm : Measurable Φ := Measurable.ennreal_tsum fun γ => hm.comp (measurable_const_mul _)
  have hint : ∫⁻ g, Φ g ∂qm k m m ≠ ⊤ := by
    rw [← hunf _ hm hi0]; exact hfin.ne
  have hae : ∀ᵐ g ∂qm k m m, Φ g < ⊤ := ae_lt_top hΦm hint
  have hinv : ∀ (δ : GL (Fin m) k) g, Φ (rat δ * g) = Φ g := fun δ g => reidx _ hN δ g
  obtain ⟨_, _, hq, _⟩ := hb.qm k m m
  have hB : MeasurableSet {g | Φ g = ⊤} := hΦm (measurableSet_singleton _)
  have hz : (Measure.haar : Measure (G k m)) {g | Φ g = ⊤} = 0 := by
    rw [← lintegral_indicator_one hB, hq _ (measurable_one.indicator hB)]
    rw [lintegral_eq_zero_iff' (by
      refine Measurable.aemeasurable ?_
      haveI := (hb.qm k m m).1
      exact Measurable.ennreal_tsum fun γ => (measurable_one.indicator hB).comp (measurable_const_mul _))]
    filter_upwards [hae] with g hg
    simp only [Pi.zero_apply, ENNReal.tsum_eq_zero]
    intro γ
    rw [Set.indicator_of_notMem]
    simp only [Set.mem_setOf_eq, hinv]
    exact hg.ne
  have : ∀ᵐ g ∂(Measure.haar : Measure (G k m)), Φ g < ⊤ := by
    rw [ae_iff]; simpa [not_lt] using hz
  exact Measure.dense_of_ae this

theorem main : St_base → St_L1 → UnfoldingNonnegative → St_sum := by
  intro hb hL hU k _ _ _ m c A hG hA
  have hN : IsRationalUnipotentInvariant A := rationalUnipotentInvariant_of_forall _ fun y hy g => invariant_rat_unipotent_of_equivariant hb c A hA y hy g
  refine ⟨?_, fun δ g _ => reidx _ hN δ g⟩
  obtain ⟨σ, hd⟩ := dense hb hL hU c A hG hA
  refine cont_of (fun (γ : RationalUnipotentCosets k m) h => A (rat γ.out * h)) (fun γ => hG.1.comp (continuous_const_mul _)) (BoundedEntriesSet₂ 2)
    (hb.om k m).nhd _ hd ?_
  intro g hg htop
  simp only [Set.mem_setOf_eq, fs_rat hb, ENNReal.tsum_mul_right] at hg
  rw [htop, ENNReal.top_mul (by simp [Real.exp_pos])] at hg
  exact lt_irrefl _ hg

end GeneralLinearForms.Proofs₂.UnipotentCosetSumReindexing
