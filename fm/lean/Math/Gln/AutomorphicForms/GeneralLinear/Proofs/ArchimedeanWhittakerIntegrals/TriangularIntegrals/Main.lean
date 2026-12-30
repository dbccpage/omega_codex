import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.RankInduction

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.TriangularIntegralsMain
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem base (μ : Measure 𝕜) [SigmaFinite μ] (n : ℕ) (h : 0 < n) (W : GL (Fin n) 𝕜 → ℂ) : WhittakerKernelIdentityAt μ n 0 h W := by
  intro kL kR _ a g
  have e1 : (Measure.pi fun _ : Tri 0 => μ) = Measure.dirac (fun _ => 0) := by
    haveI : IsEmpty (Tri 0) := ⟨fun p => p.1.1.elim0⟩
    rw [Measure.pi_of_empty]; congr 1; exact Subsingleton.elim _ _
  have e2 : muM μ 0 (n - 0 - 1) = Measure.dirac (fun _ => 0) := by
    unfold muM; rw [Measure.pi_of_empty]; congr 1; exact Subsingleton.elim _ _
  rw [e1, e2, Measure.dirac_prod_dirac, integral_dirac, integral_dirac]
  unfold L4 R4
  have l1 : (lw (fun _ => 0 : Tri 0 → 𝕜) : GL (Fin 0) 𝕜) = 1 := Subsingleton.elim _ _
  have l2 : (hY (1 : GL (Fin 0) 𝕜) (fun _ => 0 : Fin 0 → Fin (n - 0 - 1) → 𝕜) : GL (Fin n) 𝕜) = 1 := by
    have : (fun a b : Fin n => if ha : a.val < 0 then (if hb : b.val < 0 then (1 : GL (Fin 0) 𝕜).val ⟨a, ha⟩ ⟨b, hb⟩ else if hc : 0 < b.val then
        (fun _ => 0 : Fin 0 → Fin (n - 0 - 1) → 𝕜) ⟨a, ha⟩ ⟨b.val - 0 - 1, by have := b.isLt; omega⟩ else 0) else if a = b then (1 : 𝕜) else 0) = fun a b => (1 : Matrix (Fin n) (Fin n) 𝕜) a b := by
      funext a b; simp [Matrix.one_apply]
    unfold hY gm
    rw [this, dif_pos (by exact isUnit_one)]
    apply Units.ext; rfl
  simp [l1, l2]

theorem main : St_v3 → RankInductionStep₂ → St_P4 := by
  intro hv3 hv5 𝕜 _ _ _ μ hSD n r h W kL kR hW hk a g
  have hμ := hSD.1
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have key : ∀ r (h : r < n), WhittakerKernelIdentityAt μ n r h W := by
    intro r
    induction r with
    | zero => intro h; exact base μ n h W
    | succ r ih => intro h; exact hv5 𝕜 μ hSD n r h W hW (ih (by omega))
  exact ⟨(hv3 𝕜 μ hμ n r h 1 W kL hW (fun i => (hk i).1) a g).1, (hv3 𝕜 μ hμ n r h 1 W kR hW (fun i => (hk i).2.1) a g).2, key r h kL kR hk a g⟩

end GeneralLinearForms.Proofs₂.TriangularIntegralsMain
