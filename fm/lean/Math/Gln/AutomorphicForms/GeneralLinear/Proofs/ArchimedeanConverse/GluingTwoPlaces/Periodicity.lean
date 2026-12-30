import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.GluingTwoPlaces.HeckeEigenvalues

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerSeriesGluing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem unipotent_sum_periodic [IsTotallyReal k] [AdeleTopologyProperties k] {S : Finset (Pl k)} {u u' : Pl k} {a : Sys k} {sh shT ω : G k (m + 1) → ℂ} {a₁ b₁ : G k m → ℂ} {x₀ : G k m}
    {w : (k →+* ℂ) → GL (Fin (m + 1)) ℝ → ℂ} (D : Dat S u u' a sh shT ω a₁ b₁ x₀ w) (hb : St_base) (hwl : InverseTransposeLongWeylRules) (hblk : St_blk) (hcos : SymmetricFunctions.St_cos)
    (m₀ : G k m →₀ ℂ)
    (K1 : ∀ κ g, (∀ v ∉ insert u (insert u' S), gv v κ ∈ KO v (m + 1)) → shT (g * κ) = shT g)
    (K2 : ∀ z : (Ad k)ˣ, ∃ e : ℂ, ∀ g, shT (blockScalarDiagonal (m + 1) z * g) = e * shT g)
    (hc : ∀ τ, ∀ z : ℝˣ, ∃ c : ℂ, ∀ g, w τ (blockScalarDiagonal (m + 1) z * g) = c * w τ g) {M M₁ M₂ : (Ad k)ˣ}
    (i₁ : ∀ (W : G k (m + 1) → ℂ) p, Fam S 1 W → IsUnipotentFromRow m p → Cong S M₁ (rat p) →
      sumOverUnipotentCosets (rs (fun g => W (g * rat p)) fun h => a₁ (h * x₀)) 1 = sumOverUnipotentCosets (rs W fun h => a₁ (h * x₀)) 1)
    (i₂ : ∀ (W : G k (m + 1) → ℂ) p, Fam S (-1) W → IsUnipotentFromRow m p → Cong S M₂ (rat p) →
      sumOverUnipotentCosets (rs (fun g => W (g * rat p)) fun h => b₁ (h * transposeInverse₃ x₀)) 1 = sumOverUnipotentCosets (rs W fun h => b₁ (h * transposeInverse₃ x₀)) 1)
    (hd : Deep (insert u (insert u' S)) u u' m₀ x₀ M) (l1 : ∀ v, ‖pv v M.val‖ ≤ ‖pv v M₁.val‖) (l2 : ∀ v, ‖pv v M.val‖ ≤ ‖pv v M₂.val‖)
    (hI : IsIntegralAdele₂ M.val) (cW : Continuous (ArchimedeanConverse.WhittakerProduct₂ w shT))
    (heq : ∀ (x : GL (Fin (m + 1)) (EE k)) h, uw (aT a₁ ω m₀ x₀) (ArchimedeanConverse.WhittakerProduct₂ (fun τ g => w τ (g * gr τ (jE x))) shT) (uh h) =
      ub (bT b₁ ω m₀ x₀) (ArchimedeanConverse.WhittakerProduct₂ (fun τ g => w τ (g * gr τ (jE x))) shT) (uh h)) :
    GluingInvariances (insert u (insert u' S)) M (uw (aT a₁ ω m₀ x₀) (ArchimedeanConverse.WhittakerProduct₂ w shT)) (ub (bT b₁ ω m₀ x₀) (ArchimedeanConverse.WhittakerProduct₂ w shT)) ∧
    Continuous (uw (aT a₁ ω m₀ x₀) (ArchimedeanConverse.WhittakerProduct₂ w shT)) ∧ ∀ v ∉ insert u (insert u' S), ∃ l : ℂ, ∀ ϖ, Unif v ϖ → ∀ g,
      hecke v (blockScalarDiagonal 1 ϖ) (uw (aT a₁ ω m₀ x₀) (ArchimedeanConverse.WhittakerProduct₂ w shT)) g = l * uw (aT a₁ ω m₀ x₀) (ArchimedeanConverse.WhittakerProduct₂ w shT) g := by
  have Bs := hb.bas k
  have C := hb.cmp k (m + 1)
  have O := hb.om k (m + 1)
  have hST : S ⊆ insert u (insert u' S) := fun v hv => by simp [hv]
  refine ⟨⟨fxA K1 w _, fxB K1 w _, fun z => exists_uw_scalar_mul _ z (w_cen hb hc K2 z),
    fun γ hq hc g => uw_rat_mul_invariant D O C m₀ i₁ hd hST (fun v _ => l1 v) γ hq hc g,
    fun r hr g => invariant_under_rational_row D hb hwl hblk m₀ i₂ hd hST (fun v _ => l2 v) hI r hr g, fun h x => ?_⟩,
    continuous_uw₂ D Bs O C m₀ cW, fun v hv => ?_⟩
  · have := heq x h
    simp only [uw_eq_tsum, ub_eq_tsum] at this
    simp only [uw_eq_tsum, ub_eq_tsum, ← mul_assoc, whittaker_mul_archEmbed C D.spl.hT]
    exact this
  · exact ⟨_, fun ϖ hϖ g => hkA D Bs O C m₀ (GeneralLinearForms.Proofs₂.KernelConvolutionRules.orbit_finite hcos (by omega) hϖ)
      (fun X => (D.spl.hT.sat v hv).1.2.2 ϖ hϖ 1 (by omega) X) g⟩

end GeneralLinearForms.Proofs₂.WhittakerSeriesGluing
