import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.WhittakerSums.Convergence
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Gauges.IdempotentCut
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Factorization.AdelicDecomposition
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.GluingTwoPlaces.Translation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SecondSeriesSummability
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem summable_of_dense_tsum_iSup_ne_top {H ι : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (a : ι → H → ℂ)
    (Ω : Set H) (hΩ : Ω ∈ 𝓝 (1 : H)) (S : Set H) (hS : Dense S)
    (hsum : ∀ g ∈ S, ∑' i, (⨆ o ∈ Ω, ‖a i (g * o)‖ₑ) ≠ ⊤) (h : H) : Summable fun i => a i h := by
  have hV : IsOpen (interior Ω) := isOpen_interior
  have h1 : (1 : H) ∈ interior Ω := mem_interior_iff_mem_nhds.2 hΩ
  have hU : IsOpen {g : H | g⁻¹ * h ∈ interior Ω} := hV.preimage (by fun_prop)
  obtain ⟨g, hgU, hgS⟩ := hS.inter_open_nonempty _ hU ⟨h, by simpa using h1⟩
  have hs := hsum g hgS
  refine Summable.of_norm_bounded (ENNReal.summable_toReal hs) fun i => ?_
  have hle : ‖a i h‖ₑ ≤ ⨆ o ∈ Ω, ‖a i (g * o)‖ₑ := by
    refine le_trans ?_ (le_iSup₂ (f := fun o (_ : o ∈ Ω) => ‖a i (g * o)‖ₑ) (g⁻¹ * h) (interior_subset hgU))
    simp
  have := ENNReal.toReal_mono (ENNReal.ne_top_of_tsum_ne_top hs i) hle
  simpa using this

theorem sumAll [AdeleTopologyProperties k] (hb : ConverseTheoremPreliminaries.St_base) (hL : ConverseTheoremPreliminaries.St_L1) (hU : ConverseTheoremPreliminaries.UnfoldingNonnegative) (c : k) (A : G k m → ℂ) (hG : IsGaugeDominated A) (hA : IsUnipotentEquivariant₃ c A) (h : G k m) :
    Summable fun γ : RationalUnipotentCosets k m => A (rat γ.out * h) := by
  obtain ⟨σ, hd⟩ := GeneralLinearForms.Proofs₂.UnipotentCosetSumReindexing.dense hb hL hU c A hG hA
  refine summable_of_dense_tsum_iSup_ne_top (fun (γ : RationalUnipotentCosets k m) h => A (rat γ.out * h)) (BoundedEntriesSet₂ 2) (hb.om k m).nhd _ hd ?_ h
  intro g hg htop
  simp only [Set.mem_ofPred_eq, GeneralLinearForms.Proofs₂.UnipotentCosetSumReindexing.fs_rat hb, ENNReal.tsum_mul_right] at hg
  rw [htop, ENNReal.top_mul (by simp [Real.exp_pos])] at hg
  exact lt_irrefl _ hg

theorem loc' (hm : St_mat) {R : Type} [CommRing R] {x : GL (Fin (m + 1)) R} (h : HasLastRowZeroOffDiagonal x) :
    ∃ (z : Rˣ) (y : GL (Fin (m + 1)) R) (a : GL (Fin m) R), IsUnipotentTrivialColumns₂ m y ∧ x = blockScalarDiagonal (m + 1) z * (y * up m.le_succ a) := by
  set z : Rˣ := ⟨_, _, GeneralLinearForms.Proofs₂.FactorizationKernelMean.zl h, (mul_comm _ _).trans (GeneralLinearForms.Proofs₂.FactorizationKernelMean.zl h)⟩ with hz
  have hq : IsUnipotentFromRow m ((blockScalarDiagonal (m + 1) z)⁻¹ * x) := by
    intro a b ha hb
    have ea : a = Fin.last m := Fin.ext (by have := a.2; simp only [Fin.val_last]; omega)
    subst ea
    show ((diagonal fun a : Fin (m + 1) => if a.val < m + 1 then (z⁻¹ : Rˣ).val else 1) * x.val) (Fin.last m) b = _
    rw [Matrix.diagonal_mul, if_pos (by simp)]
    by_cases e : Fin.last m = b
    · rw [if_pos e, ← e]; exact (mul_comm _ _).trans (GeneralLinearForms.Proofs₂.FactorizationKernelMean.zl h)
    · rw [if_neg e, h b (Fin.val_lt_last (Ne.symm e)), mul_zero]
  obtain ⟨y, a, hy, e⟩ := ((hm R (m + 1)).qz m m.le_succ _).1 hq
  exact ⟨z, y, a, hy, by rw [← e]; group⟩

theorem dec (hm : St_mat) (hiw : ReductionTheory.St_iw) : ∃ C : ℝ, ∀ x : G k (m + 1), ∃ (z : (Ad k)ˣ) (y : G k (m + 1)) (a : G k m) (o : G k (m + 1)),
    IsUnipotentTrivialColumns₂ m y ∧ o ∈ (BoundedEntriesSet₂ C : Set (G k (m + 1))) ∧ x = blockScalarDiagonal (m + 1) z * (y * uh a) * o := by
  obtain ⟨C, hC⟩ := (hiw k (m + 1)).1
  refine ⟨C, fun x => ?_⟩
  obtain ⟨y, o, t, hy, ho, rfl⟩ := hC x
  have hz : HasLastRowZeroOffDiagonal (y * dg t) := by
    intro b hb
    show (y.val * diagonal fun i => ((t i : (Ad k)ˣ) : Ad k)) (Fin.last m) b = 0
    rw [Matrix.mul_diagonal, hy _ _ (Fin.le_last b), if_neg (fun e => by rw [← e] at hb; simp at hb), zero_mul]
  obtain ⟨z, y', a, hy', e⟩ := loc' hm hz
  exact ⟨z, y', a, o, hy', ho, by rw [e]⟩

theorem cjU (hm : St_mat) {R : Type} [CommRing R] (r : GL (Fin m) R) {y : GL (Fin (m + 1)) R} (hy : IsUnipotentTrivialColumns₂ m y) :
    Uni (up m.le_succ r * y * (up m.le_succ r)⁻¹) := by
  have M := hm R (m + 1)
  have q1 : IsUnipotentFromRow m (up m.le_succ r : GL (Fin (m + 1)) R) := ((M.up m m.le_succ r).2.1 m le_rfl).2 ((hm R m).z0 r).2.2.2.2.1
  have := (M.nor m m _ y le_rfl ((M.qs m).2.2 _ q1) hy).1
  rw [inv_inv] at this
  exact this.1

end GeneralLinearForms.Proofs₂.SecondSeriesSummability
