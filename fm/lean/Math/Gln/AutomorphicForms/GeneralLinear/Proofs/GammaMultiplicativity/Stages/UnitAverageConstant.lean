import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Stages.TailVanishing
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.UnitMeans.Basic

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaVanishingCase
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.GammaInductiveStep

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}
open GeneralLinearForms.Proofs₂.L_k37

theorem uni_lo {R : Type} [CommRing R] {i l n : ℕ} (h : i + l = n) (y : GL (Fin l) R) (hy : Uni y) : Uni (lo h y) := by
  intro a b hab
  rw [lo_val]
  split_ifs with h1 h2 h2
  · subst h2; rw [hy _ _ le_rfl, if_pos rfl]
  · rw [hy _ _ (by show b.val - i ≤ a.val - i; have : b.val ≤ a.val := hab; omega), if_neg]
    intro he
    apply h2
    have := congrArg Fin.val he
    simp only at this
    exact Fin.ext (by omega)
  · rfl
  · rfl

theorem sup_lo {R : Type} [CommRing R] {i l n : ℕ} (h : i + l = n) (y : GL (Fin l) R) : sup i (lo h y) = sup 0 y := by
  subst h
  unfold sup
  rw [Fin.sum_univ_add, Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero fun b _ => if_neg (by
    have := a.isLt; simp only [Fin.val_castAdd]; omega)), zero_add]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fin.sum_univ_add, Finset.sum_eq_zero (fun b _ => if_neg (by
    have := b.isLt; simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)), zero_add]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [lo_val, dif_pos (by simp only [Fin.val_natAdd]; omega)]
  have e1 : (i ≤ (Fin.natAdd i a).val ∧ (Fin.natAdd i a).val + 1 = (Fin.natAdd i b).val) ↔ (0 ≤ a.val ∧ a.val + 1 = b.val) := by
    simp only [Fin.val_natAdd]; omega
  simp only [e1]
  have ea : (⟨(Fin.natAdd i a).val - i, by have := a.isLt; simp only [Fin.val_natAdd]; omega⟩ : Fin l) = a := Fin.ext (by simp)
  have eb : (⟨(Fin.natAdd i b).val - i, by have := b.isLt; simp only [Fin.val_natAdd]; omega⟩ : Fin l) = b := Fin.ext (by simp)
  rw [ea, eb]

theorem La_unipotent_mul_eq_psi_mul (hm : St_mat) {i l : ℕ} (h : i + l = n) {F : GL (Fin n) (v.adicCompletion k) → ℂ}
    (ty : ∀ y g, Uni y → F (y * g) = psi (ev v (sup i y)) * F g) (g : GL (Fin n) (v.adicCompletion k)) :
    ∀ y x, Uni y → NormalizedBlockRestriction v h F g (y * x) = psi (ev v (sup 0 y)) * NormalizedBlockRestriction v h F g x := by
  intro y x hy
  unfold NormalizedBlockRestriction
  rw [lo_mul, mul_assoc, ty _ _ (uni_lo h y hy), sup_lo, map_mul, ((hm _ l).z0 y).2.2.2.2.2.2 hy, one_mul]
  ring

theorem sph (hb : St_bas) (hlc : AdicCompletionProperMeasure) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] : (μ {x : v.adicCompletion k | ‖x‖ = 1}).toReal ≠ 0 := by
  have pr : ProperSpace (v.adicCompletion k) := (hlc k v).1
  have h1 : μ {x : v.adicCompletion k | ‖x‖ = 1} ≠ ⊤ := by
    have : {x : v.adicCompletion k | ‖x‖ = 1} = Metric.sphere 0 1 := by ext x; simp
    rw [this]; exact (isCompact_sphere _ _).measure_lt_top.ne
  have h2 : μ {x : v.adicCompletion k | ‖x‖ = 1} ≠ 0 := by
    refine (lt_of_lt_of_le (Metric.measure_ball_pos μ (1 : v.adicCompletion k) one_pos) (measure_mono fun x hx => ?_)).ne'
    have hx' : ‖x - 1‖ < 1 := by simpa [dist_eq_norm] using hx
    have a1 := (((hb k).nrm v (x - 1)).2.2 1).2
    have a2 := (((hb k).nrm v (1 - x)).2.2 x).2
    rw [sub_add_cancel, norm_one] at a1 a2
    rw [norm_sub_rev] at a2
    show ‖x‖ = 1
    refine le_antisymm (a1.trans (max_le hx'.le le_rfl)) ?_
    rcases le_max_iff.1 a2 with h | h
    · linarith
    · exact h
  exact ENNReal.toReal_ne_zero.2 ⟨h2, h1⟩

theorem sum_mul_unitMean_eq_const (hb : St_bas) (hlc : AdicCompletionProperMeasure) (hc : St_cmp) (hm : St_mat) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] {F : GL (Fin n) (v.adicCompletion k) → ℂ} (hF : Mid F)
    (ϖ : (v.adicCompletion k)ˣ) (i : ℕ) {ι : Type} (s : Finset ι) (c : ι → ℂ) (gs : ι → GL (Fin n) (v.adicCompletion k)) (j : ℕ) (V : ℂ)
    (h : ∀ u : (v.adicCompletion k)ˣ, ‖u.val‖ = 1 → ∑ a ∈ s, c a * F (ai n i (ϖ ^ j * u) * gs a) = V) : ∑ a ∈ s, c a * ak v μ ϖ i F (gs a) j = V := by
  unfold ak
  simp only [← mul_div_assoc, ← Finset.sum_div, ← integral_const_mul]
  rw [← integral_finsetSum _ fun a _ => (integrableOn_unitMean_integrand hlc hc hm μ hF i (ϖ ^ j) (gs a)).const_mul (c a)]
  have hms : MeasurableSet {x : v.adicCompletion k | ‖x‖ = 1} := measurableSet_eq_fun continuous_norm.measurable measurable_const
  rw [setIntegral_congr_fun (g := fun _ => V) hms fun x hx => ?_]
  · rw [setIntegral_const, Measure.real, Complex.real_smul]
    have : (((μ {x : v.adicCompletion k | ‖x‖ = 1}).toReal : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sph hb hlc μ
    rw [mul_div_assoc, mul_comm, div_mul_cancel₀ _ this]
  · have hx0 : x ≠ 0 := ne0 hx
    simp only [dif_neg hx0]
    exact h (Units.mk0 x hx0) hx

end GeneralLinearForms.Proofs₂.GammaVanishingCase
