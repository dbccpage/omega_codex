import Gln.AutomorphicForms.GeneralLinear.Proofs.PoincareParseval.CongruenceSubgroup
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.WhittakerSums.MirabolicInvariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ParsevalPoincareSeries
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.PoincareParseval

open GeneralLinearForms.Proofs₂.PoincareParseval_cut GeneralLinearForms.Proofs₂.CentralAverage

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ}

structure IsOneTermFunction (D : G k m → ℂ) (L : ℝ) : Prop where
  cont : Continuous D
  inv : IsInvariantRationalUnipotentFromRow 0 D
  bd : ∃ C, ∀ g, ‖D g‖ ≤ C
  fin : ∃ s, qm k m 0 s < ⊤ ∧ ∀ g, D g ≠ 0 → g ∈ s
  lnd : ∀ g, D g ≠ 0 → lnd g ∈ Set.Icc (-L) L
  one : ∃ V ∈ 𝓝 (1 : G k m), ∀ h, ∃ γ : RationalUnipotentCosets k m, ∀ v ∈ V, ∀ γ' : RationalUnipotentCosets k m, γ' ≠ γ → D (rat γ'.out * (h * v)) = 0

omit [AdeleTopologyProperties k] in
theorem one_of {S V : Set (G k m)} (hS : ∀ (γ : GL (Fin m) k) h, h ∈ S → rat γ * h ∈ S → Uni γ) {D : G k m → ℂ}
    (hV : ∀ h, ∀ v ∈ V, D (h * v) ≠ 0 → h ∈ S) (h : G k m) : ∃ γ : RationalUnipotentCosets k m, ∀ v ∈ V, ∀ γ' : RationalUnipotentCosets k m, γ' ≠ γ → D (rat γ'.out * (h * v)) = 0 := by
  by_cases e : ∃ γ : RationalUnipotentCosets k m, rat γ.out * h ∈ S
  · obtain ⟨γ, hγ⟩ := e
    refine ⟨γ, fun v hv γ' hne => ?_⟩
    by_contra h0
    rw [← mul_assoc] at h0
    have := hS (γ'.out * γ.out⁻¹) _ hγ (by rw [map_mul, map_inv, mul_assoc, inv_mul_cancel_left]; exact hV _ v hv h0)
    refine hne ?_
    rw [← Quotient.out_eq γ, ← Quotient.out_eq γ']
    exact (Quotient.sound (QuotientGroup.rightRel_apply.2 (Subgroup.subset_closure this))).symm
  · refine ⟨Quotient.mk _ 1, fun v hv γ' _ => ?_⟩
    by_contra h0
    rw [← mul_assoc] at h0
    exact e ⟨γ', hV _ v hv h0⟩

variable {D : G k m → ℂ} {L : ℝ}

theorem IsOneTermFunction.pt (h : IsOneTermFunction D L) (g : G k m) : ∃ γ : RationalUnipotentCosets k m, sumOverUnipotentCosets D g = D (rat γ.out * g) ∧ ∀ γ' : RationalUnipotentCosets k m, γ' ≠ γ → D (rat γ'.out * g) = 0 := by
  obtain ⟨V, hV, h1⟩ := h.one
  obtain ⟨γ, hγ⟩ := h1 g
  have := hγ 1 (mem_of_mem_nhds hV)
  simp only [mul_one] at this
  exact ⟨γ, tsum_eq_single γ this, this⟩

theorem IsOneTermFunction.continuous_poincareSum (h : IsOneTermFunction D L) : Continuous (sumOverUnipotentCosets D) := by
  obtain ⟨V, hV, h1⟩ := h.one
  refine continuous_iff_continuousAt.2 fun g => ?_
  obtain ⟨γ, hγ⟩ := h1 g
  have c : Tendsto (fun x : G k m => g⁻¹ * x) (𝓝 g) (𝓝 1) := by
    have := (continuous_const_mul g⁻¹).tendsto g
    rwa [inv_mul_cancel] at this
  refine (h.cont.comp (continuous_const_mul (rat γ.out))).continuousAt.congr ?_
  filter_upwards [c hV] with x hx
  have := hγ _ hx
  simp only [mul_inv_cancel_left] at this
  exact (tsum_eq_single γ this).symm

theorem IsOneTermFunction.sbd (h : IsOneTermFunction D L) : ∃ C, ∀ g, ‖sumOverUnipotentCosets D g‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.bd
  refine ⟨C, fun g => ?_⟩
  obtain ⟨γ, e, -⟩ := h.pt g
  rw [e]; exact hC _

theorem IsOneTermFunction.logNormDet_mem_Icc_of_poincareSum_ne_zero (B : St_base) (h : IsOneTermFunction D L) (g : G k m) (hg : sumOverUnipotentCosets D g ≠ 0) : RankinSelbergDefinitions.lnd g ∈ Set.Icc (-L) L := by
  obtain ⟨γ, e, -⟩ := h.pt g
  rw [e] at hg
  have := h.lnd _ hg
  rwa [logNormDet_rat_mul (B.om k m)] at this

theorem IsOneTermFunction.sq (h : IsOneTermFunction D L) (g : G k m) : ∑' γ : RationalUnipotentCosets k m, ‖D (rat γ.out * g)‖ₑ ^ 2 = ‖sumOverUnipotentCosets D g‖ₑ ^ 2 := by
  obtain ⟨γ, e, h0⟩ := h.pt g
  rw [e]
  exact tsum_eq_single γ fun γ' hne => by simp [h0 γ' hne]

omit [AdeleTopologyProperties k] in
theorem unipotentSum_invariant (B : St_base) (h : IsInvariantRationalUnipotentFromRow 0 D) : IsInvariantRationalUnipotentFromRow m (sumOverUnipotentCosets D) := by
  intro γ g _
  have M := B.mat k m
  have := GeneralLinearForms.Proofs₂.MirabolicCongruenceInvariance.shift (Subgroup.closure {y : GL (Fin m) k | Uni y}) (fun δ => D (rat δ * g)) (fun y hy δ => by
    have : Uni y := by
      induction hy using Subgroup.closure_induction with
      | mem y hy => exact hy
      | one => exact uni_one
      | mul y z _ _ hy hz => exact uni_mul M hy hz
      | inv y _ hy => exact uni_inv M hy
    simp only [map_mul, mul_assoc]
    exact h _ _ ((M.z0 y).1.1 this)) γ
  simpa only [sumOverUnipotentCosets, map_mul, mul_assoc] using this

theorem IsOneTermFunction.bz (B : St_base) (hm : 0 < m) (h : IsOneTermFunction D L) (x : ℝ) : GodementJacquet.IsBoundedAutomorphicScalarFixed fun g => E m (sumOverUnipotentCosets D) g x := by
  obtain ⟨C, hC⟩ := h.sbd
  have hE := E_cont B.cont (B.mat _ m) (B.ln k) (B.om k m) h.continuous_poincareSum
  refine ⟨hE.uncurry_right x, ⟨C, fun g => hC _⟩, fun γ g hγ => ?_, fun y g => ?_⟩
  swap
  · exact apply_realScalar_mul (B.ln k) (B.om k m) hm (sumOverUnipotentCosets D) y g x
  show E m (sumOverUnipotentCosets D) (rat γ * g) x = _
  rw [E_left _ _ _ _ (logNormDet_rat_mul (B.om k m) γ g), unipotentSum_invariant B h.inv _ _ hγ]; rfl

theorem IsOneTermFunction.cu (B : St_base) (hm : 0 < m) (h : IsOneTermFunction D L) (hc : 2 ≤ m → IsCuspidalFunction₂ (sumOverUnipotentCosets D)) (x : ℝ) : IsCuspidalFunction₂ fun g => E m (sumOverUnipotentCosets D) g x := by
  refine ⟨(h.bz B hm x).2.2.1, fun i h0 h1 g => ?_⟩
  simp only [fun y => E_left (sumOverUnipotentCosets D) (uni (i := i) y) g x (GeneralLinearForms.Proofs₂.CentralAverage.logNormDet_unipotent_mul₂ (B.ln k) (B.om k m) y g)]
  exact (hc (by omega)).2 i h0 h1 _

theorem IsOneTermFunction.ez (B : St_base) (hm : 0 < m) (h : IsOneTermFunction D L) {x : ℝ} (hx : x ∉ Set.Icc (-L) L) (g : G k m) : E m (sumOverUnipotentCosets D) g x = 0 := by
  by_contra h0
  have := h.logNormDet_mem_Icc_of_poincareSum_ne_zero B _ h0
  rw [logDet_central_normalise (B.ln k) (B.om k m) hm] at this
  exact hx this

end GeneralLinearForms.Proofs₂.ParsevalPoincareSeries
