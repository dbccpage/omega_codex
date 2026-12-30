import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AddingOnePlace
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AdelicBasics
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.CentralHeckeOperators
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.RankinSelbergHolomorphy.PowerSeries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.HolomorphicSeriesIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis
open GeneralLinearForms.IwahoriForms GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.ReductionTheory

theorem hol_congr {x : ℝ} {f g : ℂ → ℂ} (σ : ℝ) (h : ∀ s : ℂ, σ < s.re → f s = g s) (hg : Hol x g) : Hol x f := by
  obtain ⟨E, hE, σ', h'⟩ := hg
  exact ⟨E, hE, max σ σ', fun s hs => (h s (lt_of_le_of_lt (le_max_left _ _) hs)).trans (h' s (lt_of_le_of_lt (le_max_right _ _) hs))⟩

theorem hol_mul {x : ℝ} {P f : ℂ → ℂ} (hP : DifferentiableOn ℂ P {s | x < s.re}) (hf : Hol x f) : Hol x fun s => P s * f s := by
  obtain ⟨E, hE, σ, h⟩ := hf
  exact ⟨fun s => P s * E s, hP.mul hE, σ, fun s hs => by simp only [h s hs]⟩

theorem hol_add {x : ℝ} {f g : ℂ → ℂ} (hf : Hol x f) (hg : Hol x g) : Hol x fun s => f s + g s := by
  obtain ⟨E, hE, σ, h⟩ := hf
  obtain ⟨E', hE', σ', h'⟩ := hg
  exact ⟨fun s => E s + E' s, hE.add hE', max σ σ', fun s hs => by
    simp only [h s (lt_of_le_of_lt (le_max_left _ _) hs), h' s (lt_of_le_of_lt (le_max_right _ _) hs)]⟩

theorem hol_sum {x : ℝ} {ι : Type} (T : Finset ι) (f : ι → ℂ → ℂ) (h : ∀ i ∈ T, Hol x (f i)) : Hol x fun s => ∑ i ∈ T, f i s := by
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, differentiableOn_const _, 0, fun s _ => by simp⟩
  | insert i T hi ih =>
    simp only [Finset.sum_insert hi]
    exact hol_add (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable {k : Type} [Field k] [NumberField k] {J : ℕ}

theorem exists_boundedContinuous_of_cuspidal_closure (φ₀ : G k (J + 1) → ℂ) (h : IsCuspForm φ₀) (φ : G k (J + 1) → ℂ) (hφ : InCuspidalClass ⟨J + 1, J.succ_pos, φ₀, h⟩ φ) :
    ∃ φb : AdelicBoundedContinuous k (J + 1), (φb : G k (J + 1) → ℂ) = φ ∧ IsInvariantRationalUnipotentFromRow (J + 1) φb := by
  obtain ⟨hc, -⟩ := hφ
  obtain ⟨B, hB⟩ := hc.bdd
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup φ hc.cont B hB, rfl, fun γ g _ => hc.inv γ g⟩

theorem mul_localEmbed_mem_trivialOnSet_of_notMem (hc : AdelicGLComponentProperties k (J + 1 + 1)) (S : Finset (Pl k)) (u : Pl k) (hu : u ∉ S) (g : G k (J + 1 + 1)) (hg : g ∈ Y1 S) (y : GL (Fin (J + 1 + 1)) (u.adicCompletion k)) :
    g * finitePlaceEmbedding u y ∈ Y1 S := by
  obtain ⟨h1, h2⟩ := hg
  refine ⟨by rw [map_mul, (hc.jF u y).1, mul_one]; exact h1, fun w hw => ?_⟩
  rw [map_mul, h2 w hw, (hc.jF u y).2.2 w (fun e => hu (e ▸ hw)), mul_one]

theorem main : AdelicBasicFactsHold → RankinSelbergIntegralCongruenceCase → ZetaIntegralInsertPlaceReduction → ZetaIntegralInsertPlaceExpansion → ZetaIntegralInsertPlaceTempered → RankinSelbergIntegralTemperedCase := by
  intro hk hm4k hr hu hp k _ _ _ _ J c S a l F Θ aw E x φ₀ h Sg u hW hE hRb hT hx hS hu' HYP g hg φ hφ
  have hcm := hk.cmp k (J + 1 + 1)
  have huS : u ∉ S := fun e => hu' (hS e)
  obtain ⟨g', hg', x₀, φ', w, t, hgu, hφ', hZ⟩ := hr k J c S a l F Θ aw φ₀ h Sg u hW hS hu' g hg φ hφ
  have e0 : PartialRankinSelbergIntegral c (RestrictedWhittakerTranslate c F g) φ (insert u Sg) = fun s => (w * exp (s * t)) * PartialRankinSelbergIntegral c (RestrictedWhittakerTranslate c F (g' * finitePlaceEmbedding u (RankinSelbergDefinitions.col (J + 1) x₀))) φ' (insert u Sg) s := funext hZ
  rw [e0]
  refine hol_mul (by fun_prop) ?_
  obtain ⟨ϖ, hϖ⟩ := GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof.unif_exists u
  have hq : 2 ≤ q u := (hk.q1 k).1 u
  obtain ⟨ρ, h1, h2⟩ := exists_between (Real.rpow_lt_rpow_of_exponent_lt (by linarith : 1 < q u) hx)
  have hρ0 : 0 < ρ := lt_trans (Real.rpow_pos_of_pos (by linarith) _) h1
  obtain ⟨M', N, e, b, C, σ₁, hM', he, hb, hb0, hpc⟩ := hp k J c S a l F Θ aw E ρ φ₀ h Sg u ϖ hW hϖ hE hRb hT h1 hS hu' g' hg' hgu x₀ φ' hφ'
  obtain ⟨φb, hcoe, hinv⟩ := exists_boundedContinuous_of_cuspidal_closure φ₀ h φ' hφ'
  obtain ⟨σ₂, hcut⟩ := hu k J c S a l F Θ aw φb Sg u ϖ hW hϖ hinv hS hu' _ (mul_localEmbed_mem_trivialOnSet_of_notMem hcm S u huS g' hg' (RankinSelbergDefinitions.col (J + 1) x₀))
  rw [hcoe] at hcut
  have HI : ∀ r, Hol x fun s : ℂ => ∫ h in {h | (∀ w ∉ insert u Sg, NK w h) ∧ ∃ y, Uni y ∧ K1 u M' (y * gv u h)}, RestrictedWhittakerTranslate c F g' h * co (-c) 0 (e r) h * exp ((s - 1 / 2) * lnd h) ∂qm k (J + 1) 0 := by
    intro r
    obtain ⟨eb, hce, hie⟩ := exists_boundedContinuous_of_cuspidal_closure φ₀ h (e r) (he r)
    obtain ⟨Cr, X, σ, hs⟩ := hm4k k J c S a l F Θ aw eb Sg u M' hW hie hS hu' hM' g' hg' hgu
    rw [hce] at hs
    refine hol_congr σ hs (hol_mul (differentiableOn_const _) (hol_sum X _ fun y _ => hol_mul (differentiableOn_const _) ?_))
    exact HYP _ (mul_localEmbed_mem_trivialOnSet_of_notMem hcm S u huS g' hg' _) _ (he r)
  have hser := fun r => series (q u) x ρ C (by linarith) hρ0 h2 (J + 1) (fun lam => b lam r) (fun lam => hb lam r) (fun lam => hb0 lam r)
  refine hol_congr (max (max σ₁ σ₂) x) (fun s hs => ?_) (hol_sum Finset.univ _ fun r _ => hol_mul (hser r).1 (HI r))
  have s1 : σ₁ < s.re := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hs
  have s2 : σ₂ < s.re := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hs
  have s3 : x < s.re := lt_of_le_of_lt (le_max_right _ _) hs
  have H1 := hcut s s2
  simp only [hpc s s1] at H1
  have H2 := hasSum_sum (s := Finset.univ) fun r (_ : r ∈ Finset.univ) => (((hser r).2 s s3).hasSum.mul_right
    (∫ h in {h | (∀ w ∉ insert u Sg, NK w h) ∧ ∃ y, Uni y ∧ K1 u M' (y * gv u h)}, RestrictedWhittakerTranslate c F g' h * co (-c) 0 (e r) h * exp ((s - 1 / 2) * lnd h) ∂qm k (J + 1) 0))
  exact H1.unique H2

end GeneralLinearForms.Proofs₂.HolomorphicSeriesIntegral
