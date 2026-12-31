import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.RankInduction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.RankInduction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem ord (h A T : ℂ → ℂ) (s₀ : ℂ) (m : ℕ) (σ : ℝ) (hh : Differentiable ℂ h) (hA : Differentiable ℂ A)
    (hT : Differentiable ℂ T) (hT0 : T s₀ ≠ 0) (he : ∀ s : ℂ, σ < s.re → (s - s₀) ^ m * A s = h s * T s) :
    (m : ℕ∞) ≤ analyticOrderAt h s₀ := by
  have hl : Differentiable ℂ fun s : ℂ => (s - s₀) ^ m * A s := ((differentiable_id.sub_const s₀).pow m).mul hA
  have hr : Differentiable ℂ fun s : ℂ => h s * T s := hh.mul hT
  have hev : (fun s : ℂ => (s - s₀) ^ m * A s) =ᶠ[𝓝 ((σ + 1 : ℝ) : ℂ)] fun s => h s * T s := by
    have ho : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [ho.mem_nhds (show σ < (((σ + 1 : ℝ) : ℂ)).re by simp)] with s hs using he s hs
  have heq : (fun s : ℂ => (s - s₀) ^ m * A s) = fun s => h s * T s :=
    AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hl.analyticAt z) (fun z _ => hr.analyticAt z) hev
  have h1 : analyticOrderAt (fun s => h s * T s) s₀ = analyticOrderAt h s₀ := by
    have := analyticOrderAt_mul (hh.analyticAt s₀) (hT.analyticAt s₀)
    rw [(hT.analyticAt s₀).analyticOrderAt_eq_zero.2 hT0, add_zero] at this
    exact this
  rw [← h1, ← heq, natCast_le_analyticOrderAt (hl.analyticAt s₀)]
  exact ⟨A, hA.analyticAt s₀, Eventually.of_forall fun z => by simp⟩

section
variable {K : Type} [NormedField K] [MeasurableSpace K] (μ : Measure K) {H : Type} [Group H]

theorem zt0 (j : GL (Fin 0) K →* H) (Ψ : Mx 0 K → ℂ) (Φ : H → ℂ) (s : ℂ) (g : H) :
    LocalGodementJacquetZeta μ j Ψ Φ s g = Φ g * Ψ default := by
  have h1 : (muM μ 0 0).real Set.univ = 1 := by
    unfold muM; rw [Measure.pi_of_empty]; simp
  have hj : ∀ u : GL (Fin 0) K, j u = 1 := fun u => by rw [Subsingleton.elim u 1, map_one]
  unfold LocalGodementJacquetZeta
  rw [integral_unique, h1, dif_pos (isUnit_of_subsingleton _), hj]
  simp [det_isEmpty]
  left; congr 1; exact Subsingleton.elim _ _
end

section
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

theorem constantTerm_full_eq_self (Φ : G k n → ℂ) : ct n Φ = Φ := by
  have : IsEmpty (Blk n n) := ⟨fun p => absurd p.2.2 (not_le.2 p.1.2.isLt)⟩
  funext g
  have hu : ∀ x : Blk n n → Ad k, (uni x : G k n) = 1 := by
    intro x
    apply Units.ext
    have : blk x = 0 := by
      ext a b
      simp [blk]
    simp [uni, this]
  have h1 : (muP k (Blk n n)).real Set.univ = 1 := by
    unfold muP; rw [Measure.pi_of_empty]; simp
  have h2 : (Set.univ.pi fun _ : Blk n n => D0 k) = Set.univ := by
    ext x; simp
  unfold ct avg
  rw [h2, Measure.restrict_univ, integral_unique, h1, hu]
  simp
end

end GeneralLinearForms.GodementJacquet.RankInduction
