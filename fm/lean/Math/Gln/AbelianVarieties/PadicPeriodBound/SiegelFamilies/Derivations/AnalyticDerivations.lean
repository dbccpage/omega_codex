import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Derivations.VectorFields
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Derivations.HeatEquation
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.DifferentialClosure

open Complex Matrix Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.Q
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {S : Set (Fin n → ℂ)}

abbrev DerivationAmbientSpace (n g : ℕ) := (Fin n → ℂ) × (Fin (g + g) → ℂ)
abbrev pp (Φ : Raw K₀ n g) (S : Set (Fin n → ℂ)) : DerivationAmbientSpace n g → Prop := fun w => w.1 ∈ S ∧ ∀ i, Φ.Ψ i w.2 w.1 0 ≠ 0
theorem P_eq (τ x k) : (Φ.P τ *ᵥ x) k = 2 * Real.pi * I * (Φ.per τ *ᵥ x) (zi k) := by
  rw [Raw.per, smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ two_pi_I_ne_zero]
  exact congrArg (· ⬝ᵥ x) (Fin.addCases_left (motive := fun _ => Fin (g + g) → ℂ) (left := Φ.P τ) (right := Φ.η τ) k).symm
theorem η_eq (τ x k) : (Φ.η τ *ᵥ x) k = 2 * Real.pi * I * (Φ.per τ *ᵥ x) (wi k) := by
  rw [Raw.per, smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ two_pi_I_ne_zero]
  exact congrArg (· ⬝ᵥ x) (Fin.addCases_right (motive := fun _ => Fin (g + g) → ℂ) (left := Φ.P τ) (right := Φ.η τ) k).symm
theorem an1 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {G : (Fin n → ℂ) → F} {w : DerivationAmbientSpace n g} (a : AnalyticAt ℂ G w.1) :
    AnalyticAt ℂ (fun w : DerivationAmbientSpace n g => G w.1) w := AnalyticAt.comp (f := Prod.fst) a analyticAt_fst
theorem an2 (j) (w : DerivationAmbientSpace n g) : AnalyticAt ℂ (fun w : DerivationAmbientSpace n g => w.2 j) w := analyticAt_pi_iff.1 analyticAt_snd j
def dir (Φ : Raw K₀ n g) (τ : Fin n → ℂ) (s : Fin (g + g)) (t : ℂ) : Fin (g + g) → ℂ := (t / (2 * Real.pi * I)) • (Φ.per τ)⁻¹ *ᵥ Pi.single s 1
def vd (Φ : Raw K₀ n g) (s : Fin (g + g)) (w : DerivationAmbientSpace n g) : DerivationAmbientSpace n g := (0, dir Φ w.1 s 1)
def vD (Φ : Raw K₀ n g) (ν : Fin n) (w : DerivationAmbientSpace n g) : DerivationAmbientSpace n g := (fun j => partialDerivAt ν (fun ξ => Φ.sec w.1 ξ j) 0, 0)
theorem fd1 {G : Fn n} {w : DerivationAmbientSpace n g} (a : AnalyticAt ℂ G w.1) (B) : fderiv ℂ (fun w : DerivationAmbientSpace n g => G w.1) w B = fderiv ℂ G w.1 B.1 := by
  have e := a.differentiableAt.hasFDerivAt.comp w (f := Prod.fst) hasFDerivAt_fst
  exact congrArg (fun L => L B) e.fderiv
theorem fd2 (j) (w B : DerivationAmbientSpace n g) : fderiv ℂ (fun w : DerivationAmbientSpace n g => w.2 j) w B = B.2 j := by
  have e := (hasFDerivAt_apply (𝕜 := ℂ) j w.2).comp w (f := Prod.snd) hasFDerivAt_snd
  exact congrArg (fun L => L B) e.fderiv

variable (h : Φ.Fam l)
include h
theorem per_dir {τ} (hτ : τ ∈ Φ.T) (s t r) : 2 * Real.pi * I * (Φ.per τ *ᵥ dir Φ τ s t) r = (t • Pi.single s 1 : Fin (g + g) → ℂ) r := by
  rw [dir, mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ (per_det h hτ).isUnit, one_mulVec, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have := two_pi_I_ne_zero
  field_simp
theorem analyticAt_period_mulVec {w : DerivationAmbientSpace n g} (hw : w.1 ∈ Φ.T) (s) : AnalyticAt ℂ (fun w : DerivationAmbientSpace n g => (Φ.per w.1 *ᵥ w.2) s) w :=
  Finset.analyticAt_fun_sum Finset.univ fun j _ => (an1 (h.an.2.1 s j _ hw)).mul (an2 j w)
theorem analyticAt_psi_at_origin {w : DerivationAmbientSpace n g} (hw : w.1 ∈ Φ.T) (i) : AnalyticAt ℂ (fun w : DerivationAmbientSpace n g => Φ.Ψ i w.2 w.1 0) w := by
  have a : ∀ k, AnalyticAt ℂ (fun w : DerivationAmbientSpace n g => (Φ.P w.1 *ᵥ w.2) k) w := fun k => by
    simp only [P_eq]; exact analyticAt_const.mul (analyticAt_period_mulVec h hw _)
  have b : ∀ k, AnalyticAt ℂ (fun w : DerivationAmbientSpace n g => (Φ.η w.1 *ᵥ w.2) k) w := fun k => by
    simp only [η_eq]; exact analyticAt_const.mul (analyticAt_period_mulVec h hw _)
  simp only [Raw.Ψ, add_zero]
  refine AnalyticAt.mul (AnalyticAt.cexp' (Finset.analyticAt_fun_sum _ fun k _ => (b k).mul (analyticAt_const.mul (a k))).neg) ?_
  exact AnalyticAt.comp (f := fun w : DerivationAmbientSpace n g => (w.1, Φ.P w.1 *ᵥ w.2)) (h.an.2.2 i _ ⟨hw, trivial⟩) (analyticAt_fst.prod (analyticAt_pi_iff.2 a))
theorem analyticOnNhd_partial_section {G : Fn n} (a : AnalyticOnNhd ℂ G Φ.T) (ν) : AnalyticOnNhd ℂ (fun τ => partialDerivAt ν (fun ξ => G (Φ.sec τ ξ)) 0) Φ.T := fun τ hτ =>
  (coordDeriv_mem_analyticSubring h (Finsupp.single ν 1) (isAnalytic_restrict h a) τ hτ).congr (extendZero_eventuallyEq_of_eq h.dom.1 (coordDeriv_single_restrict h ν G) hτ)
theorem y_inj {τ} (hτ : τ ∈ Φ.T) {v} (e : ∀ μ, fderiv ℂ (fun τ => Φ.y τ μ) τ v = 0) : v = 0 := by
  have a := (h.chart.1 τ hτ).differentiableAt
  have b : fderiv ℂ Φ.y τ v = 0 := by
    rw [fderiv_pi (differentiableAt_pi.1 a)]; exact funext e
  have c : HasFDerivAt (Φ.sec τ) (fderiv ℂ (Φ.sec τ) 0) (Φ.y τ - Φ.y τ) := by
    rw [sub_self]; exact (h.chart.2 τ hτ).1.differentiableAt.hasFDerivAt
  have d := (c.comp τ (a.hasFDerivAt.sub_const (Φ.y τ))).unique ((hasFDerivAt_id τ).congr_of_eventuallyEq (eventually_section_coordinate_sub h hτ))
  simpa [b] using (congrArg (fun L => L v) d).symm

variable (hS : S ⊆ Φ.T)
include hS
theorem tot_ev {P : Type} {L : Filter P} {γ : P → DerivationAmbientSpace n g} (w : Tot Φ S) (c : Tendsto γ L (𝓝 w.1)) (m : ∀ᶠ t in L, (γ t).1 ∈ S) (G : DerivationAmbientSpace n g → ℂ) :
    (fun t => tot Φ (fun w : Tot Φ S => G w.1) (γ t)) =ᶠ[L] fun t => G (γ t) := by
  filter_upwards [m, c.eventually (eventually_all.2 fun i => (analyticAt_psi_at_origin h (hS w.2.1) i).continuousAt.eventually_ne (w.2.2 i))] with t a b
  exact Subtype.val_injective.extend_apply (fun w : Tot Φ S => G w.1) 0 ⟨γ t, a, b⟩
theorem exists_d (s) : ∃ d : Derivation ℤ (AnalyticRestrictionSubring (pp Φ S)) (AnalyticRestrictionSubring (pp Φ S)), IsDerivativeAlong d (vd Φ s) ∧
    (∀ f w, (d f).1 w = deriv (fun t : ℂ => tot Φ f.1 (w.1.1, w.1.2 + dir Φ w.1.1 s t)) 0) ∧
    ∀ f (G : DerivationAmbientSpace n g → ℂ), (∀ w, ev w f = G w.1) → ∀ w, ev w (d f) = deriv (fun t : ℂ => G (w.1.1, w.1.2 + dir Φ w.1.1 s t)) 0 := by
  have e : ∀ (w : DerivationAmbientSpace n g) t, (w.1, w.2 + dir Φ w.1 s t) = w + t • vd Φ s w := fun w t => by
    ext <;> simp [vd, dir, div_eq_mul_inv, mul_assoc]
  have k : ∀ (G : DerivationAmbientSpace n g → ℂ) (w : Tot Φ S), deriv (fun t : ℂ => tot Φ (fun w : Tot Φ S => G w.1) (w.1.1, w.1.2 + dir Φ w.1.1 s t)) 0 =
      deriv (fun t : ℂ => G (w.1.1, w.1.2 + dir Φ w.1.1 s t)) 0 := fun G w => by
    refine EventuallyEq.deriv_eq (tot_ev h hS w (γ := fun t => (w.1.1, w.1.2 + dir Φ w.1.1 s t)) ?_ (Eventually.of_forall fun _ => w.2.1) G)
    simp only [e]
    exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
  obtain ⟨d, a, b⟩ := exists_derivation_of_vectorField (p := pp Φ S) (fun f w => deriv (fun t : ℂ => tot Φ f (w.1.1, w.1.2 + dir Φ w.1.1 s t)) 0) (vd Φ s)
    (fun w hw => analyticAt_const.prod (an1 (G := fun τ => dir Φ τ s 1) (analyticAt_pi_iff.2 fun j => analyticAt_const.mul
      (Finset.analyticAt_fun_sum Finset.univ fun r _ => (analyticAt_matrix_inv_entry (fun a b => h.an.2.1 a b _ (hS hw.1)) (per_det h (hS hw.1)) j r).mul analyticAt_const))))
    fun F a w => by
      rw [k]
      simp only [e]
      exact HasDerivAt.deriv ((a _ w.2).differentiableAt.hasFDerivAt.hasLineDerivAt _)
  refine ⟨d, a, fun f w => by rw [b], fun f G c w => ?_⟩
  rw [← k, ← show f.1 = _ from funext c]
  exact congrFun (b f) w
theorem exists_D (hT : Φ.T ⊆ S) (ν) : ∃ d : Derivation ℤ (AnalyticRestrictionSubring (pp Φ S)) (AnalyticRestrictionSubring (pp Φ S)), IsDerivativeAlong d (vD Φ ν) ∧
    (∀ f w, (d f).1 w = partialDerivAt ν (fun ξ => tot Φ f.1 (Φ.sec w.1.1 ξ, w.1.2)) 0) ∧
    ∀ f (G : DerivationAmbientSpace n g → ℂ), (∀ w, ev w f = G w.1) → ∀ w, ev w (d f) = partialDerivAt ν (fun ξ => G (Φ.sec w.1.1 ξ, w.1.2)) 0 := by
  have k : ∀ (G : DerivationAmbientSpace n g → ℂ) (w : Tot Φ S), partialDerivAt ν (fun ξ => tot Φ (fun w : Tot Φ S => G w.1) (Φ.sec w.1.1 ξ, w.1.2)) 0 =
      partialDerivAt ν (fun ξ => G (Φ.sec w.1.1 ξ, w.1.2)) 0 := fun G w => by
    obtain ⟨s1, s2, -⟩ := h.chart.2 _ (hS w.2.1)
    have c := s1.continuousAt.tendsto
    rw [s2] at c
    rw [partialDerivAt, partialDerivAt, (tot_ev h hS w (c.prodMk_nhds tendsto_const_nhds) ((c.eventually (h.dom.1.mem_nhds (hS w.2.1))).mono fun _ a => hT a) G).fderiv_eq]
  obtain ⟨d, a, b⟩ := exists_derivation_of_vectorField (p := pp Φ S) (fun f w => partialDerivAt ν (fun ξ => tot Φ f (Φ.sec w.1.1 ξ, w.1.2)) 0) (vD Φ ν)
    (fun w hw => (analyticAt_pi_iff.2 fun j => an1 (analyticOnNhd_partial_section h (G := fun τ => τ j) (fun _ _ => analyticAt_pi_iff.1 analyticAt_id j) ν _ (hS hw.1))).prod analyticAt_const)
    fun F a w => by
      obtain ⟨s1, s2, -⟩ := h.chart.2 _ (hS w.2.1)
      have c : HasFDerivAt F (fderiv ℂ F w.1) (Φ.sec w.1.1 0, w.1.2) := by rw [s2]; exact (a _ w.2).differentiableAt.hasFDerivAt
      have e := (c.comp 0 (f := fun ξ => (Φ.sec w.1.1 ξ, w.1.2)) (s1.differentiableAt.hasFDerivAt.prodMk (hasFDerivAt_const w.1.2 0))).fderiv
      rw [fderiv_pi (differentiableAt_pi.1 s1.differentiableAt)] at e
      rw [k]
      exact congrArg (fun L => L (Pi.single ν 1)) e
  refine ⟨d, a, fun f w => by rw [b], fun f G c w => ?_⟩
  rw [← k, ← show f.1 = _ from funext c]
  exact congrFun (b f) w

end MumfordTateTateForms.LG.LevelRing.Q
