import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BlockPairing.CosetTerms

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.PairingHeckeTranslates
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {i l : ℕ} {w y : ℝ} {ω : (Ad k)ˣ →* ℂ} {Θ : G k (i + l) → ℂ}

theorem dn_sum {ι : Type} (H : BlockPairingIntegrability w y ω Θ) (s : Finset ι) (E : ι → G k i → ℂ) (hE : ∀ j ∈ s, Good ω (E j)) (d : G k l) :
    dn w y (fun a => ∑ j ∈ s, E j a) Θ d = ∑ j ∈ s, dn w y (E j) Θ d := by
  unfold dn
  rw [← Finset.sum_mul, ← integral_finsetSum s fun j hj => (H _ (hE j hj)).1 d]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  simp only [dnI, Finset.sum_apply, Finset.mul_sum]

theorem dn_smul (t : ℂ) (e : G k i → ℂ) (d : G k l) : dn w y (fun a => t * e a) Θ d = t * dn w y e Θ d := by
  unfold dn
  have : (fun a => dnI y (fun a => t * e a) Θ d a) = fun a => t * dnI y e Θ d a := by
    funext a; simp only [dnI]; ring
  rw [show (∫ a, dnI y (fun a => t * e a) Θ d a ∂mb k i w) = ∫ a, t * dnI y e Θ d a ∂mb k i w from by rw [this],
    integral_const_mul]
  ring

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → St_ht → St_ht2 → ConverseTheoremPreliminaries.St_sim → AllBlockMatrixIdentities → RapidDecayStability → ConstantTermPairingProperties → FirstBlockHeckeOperatorAction := by
  intro hb hwl hht hht2 hsim hbl hrd hdn k _ _ _ i l r z c w y ω Θ e S b v ϖ hC hM hP hV hv hΘ hϖ p hp d
  have H := blockPairingIntegrability_of_moderateGrowth hdn hC hM hP
  have hω : IsChar ω := hC.2.2.2.1
  have hi : 0 < i := hC.1
  have hsat : Sat v e (b v) := hV.sp.2.2 v (by simpa using hv)
  have hge : Good ω e := ⟨hV.mg.1, hV.sp.1.1, hV.rd, hV.sp.2.1⟩
  have hK := hsat.2.1
  have hfin := GeneralLinearForms.Proofs₂.KernelConvolutionRules.orbit_finite hb.cos hp hϖ
  have hq : 0 < q v := by
    obtain ⟨L, f, hLf⟩ := (hsim k).1
    rw [(hLf v).2.2.1]
    exact pow_pos (by exact_mod_cast (hLf v).1.pos) _
  set D0 := dn w y (fun a => e (a * finitePlaceEmbedding v (blockScalarDiagonal p ϖ))) Θ d with hD0
  have h1 := fun h hh => (term hb hbl hrd hω hi H hΘ hge hK hp ϖ hϖ h hh d)
  rw [finsum_mem_congr rfl fun h hh => (h1 h hh).1, finsum_mem_eq_finite_toFinset_sum _ hfin, ← Finset.mul_sum]
  have h2 : ∑ h ∈ hfin.toFinset, D0 = ∑ h ∈ hfin.toFinset, dn w y (fun a => e (a * finitePlaceEmbedding v h.out)) Θ d :=
    Finset.sum_congr rfl fun h hh => ((h1 h ((Set.Finite.mem_toFinset _).1 hh)).2).symm
  rw [h2, ← dn_sum H _ _ fun h _ => good_shift hrd hω hi hge _]
  have h3 : (fun a => ∑ h ∈ hfin.toFinset, e (a * finitePlaceEmbedding v h.out)) =
      fun a => (↑√(q v) ^ (p * (i - p)) * (b v).esymm p) * e a := by
    funext a
    rw [← hsat.2.2 ϖ hϖ p hp a]
    simp only [hecke]
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  rw [h3, dn_smul]
  have h4 : (exp ((y + l / 2) * (-(p : ℝ) * Real.log (q v))) : ℂ) = ((q v ^ (-(y + l / 2) * p) : ℝ) : ℂ) := by
    rw [Real.rpow_def_of_pos hq, Complex.ofReal_exp]
    congr 1; push_cast; ring
  rw [h4]; ring

end GeneralLinearForms.GodementJacquet.PairingHeckeTranslates
