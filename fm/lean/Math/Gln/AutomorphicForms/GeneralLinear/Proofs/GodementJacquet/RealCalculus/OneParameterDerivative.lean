import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.SphericalSquareEstimates
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.WhittakerFunctional.BaseCaseLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.IntegrationByPartsRealGL
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.GodementJacquet.WhittakerFunctionalBaseCase (wd_left)

section
variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem wj_apply_mul_eq_wd (j : GL (Fin n) ℝ →* G k n) (w : List (Fin n × Fin n)) (F : G k n → ℂ) (g : G k n) (x : GL (Fin n) ℝ) :
    wj j w F (g * j x) = wd w (fun y => F (g * j y)) x := by
  have h := congrFun (wd_left w (fun y => F (g * j y)) x) 1
  simp only [mul_one] at h
  rw [← h]
  show wd w (fun y => F (g * j x * j y)) 1 = _
  simp only [map_mul, mul_assoc]

theorem wd_app (w w' : List (Fin n × Fin n)) (f : GL (Fin n) ℝ → ℂ) : wd w' (wd w f) = wd (w' ++ w) f := by
  simp only [wd, List.foldr_append]

theorem wj_wj_eq_append (j : GL (Fin n) ℝ →* G k n) (w w' : List (Fin n × Fin n)) (F : G k n → ℂ) :
    wj j w' (wj j w F) = wj j (w' ++ w) F := by
  funext g
  show wd w' (fun x => wj j w F (g * j x)) 1 = wd (w' ++ w) (fun x => F (g * j x)) 1
  rw [← wd_app]
  congr 1
  funext x
  exact wj_apply_mul_eq_wd j w F g x

theorem wordDerivative_nil (j : GL (Fin n) ℝ →* G k n) (F : G k n → ℂ) : wj j [] F = F := by
  funext g
  show F (g * j 1) = F g
  rw [map_one, mul_one]

theorem smo_comp_mul_of_smoothAt {j : GL (Fin n) ℝ →* G k n} {F : G k n → ℂ} (hF : SmoothAt j F) (g : G k n) :
    IsSmoothOnRealGroup (fun x => F (g * j x)) := by
  intro x
  obtain ⟨Φ, h1, h2⟩ := hF (g * j x)
  exact ⟨Φ, h1, fun h => by rw [← h2 h]; simp only [MonoidHom.id_apply, map_mul, mul_assoc]⟩

theorem part1 (h1 : ConverseTheoremPreliminaries.St_r1) {j : GL (Fin n) ℝ →* G k n} {u : G k n → ℂ} (hu : HasBoundedAutomorphicDerivatives j u) (p : Fin n × Fin n) :
    HasBoundedAutomorphicDerivatives j (wj j [p] u) ∧ ∀ q, wj j [q] (wj j [p] u) = wj j [q, p] u := by
  refine ⟨⟨fun g => ?_, fun w => ?_⟩, fun q => wj_wj_eq_append j [p] [q] u⟩
  · obtain ⟨Φ, a, b⟩ := ((h1 n _ (smo_comp_mul_of_smoothAt hu.1 g)).2.2.2.1 p).1 1
    exact ⟨Φ, a, fun h => by rw [← b h, wj_apply_mul_eq_wd]; simp only [MonoidHom.id_apply, one_mul]⟩
  · rw [wj_wj_eq_append]; exact hu.2 _
end

section
variable {n : ℕ}

def dd (a b : Fin n) : ℝ := if a = b then 1 else 0
def cc (a b : Fin n) (s : ℝ) : ℝ := (1 + s * dd a b)⁻¹

theorem single_mul_single_self (a b : Fin n) : (single a b (1 : ℝ) : Matrix (Fin n) (Fin n) ℝ) * single a b 1 = dd a b • single a b 1 := by
  unfold dd
  split_ifs with h
  · subst h; rw [single_mul_single_same, one_smul, one_mul]
  · rw [single_mul_single_of_ne (h := fun e : b = a => h e.symm), zero_smul]

theorem dd_nonneg_and_le_one (a b : Fin n) : 0 ≤ dd a b ∧ dd a b ≤ 1 := by
  unfold dd; split_ifs <;> norm_num

theorem pos_of {a b : Fin n} {s : ℝ} (hs : |s| < 1) : 0 < 1 + s * dd a b := by
  have := (abs_lt.1 hs).1
  by_cases h : a = b
  · simp only [dd, if_pos h, mul_one]; linarith
  · simp only [dd, if_neg h, mul_zero]; norm_num

theorem cc_mul {a b : Fin n} {s : ℝ} (hs : |s| < 1) : cc a b s * (1 + s * dd a b) = 1 :=
  inv_mul_cancel₀ (pos_of hs).ne'

theorem inv1 {R : Type} [Ring R] [Algebra ℝ R] (E : R) (d s c : ℝ) (hE : E * E = d • E) (hc : c * (1 + s * d) = 1) :
    (1 + s • E) * (1 - (s * c) • E) = 1 ∧ (1 - (s * c) • E) * (1 + s • E) = 1 ∧ (1 - (s * c) • E) * E = c • E := by
  have e0 : s - s * c - s * (s * c) * d = 0 := by linear_combination (-s) * hc
  have e1 : 1 - s * c * d = c := by linear_combination (-1) * hc
  refine ⟨?_, ?_, ?_⟩
  · have : (1 + s • E) * (1 - (s * c) • E) = 1 + (s - s * c - s * (s * c) * d) • E := by
      simp only [mul_sub, add_mul, one_mul, mul_one, smul_mul_smul_comm, hE]
      module
    rw [this, e0, zero_smul, add_zero]
  · have : (1 - (s * c) • E) * (1 + s • E) = 1 + (s - s * c - s * (s * c) * d) • E := by
      simp only [sub_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm, hE]
      module
    rw [this, e0, zero_smul, add_zero]
  · have : (1 - (s * c) • E) * E = (1 - s * c * d) • E := by
      simp only [sub_mul, one_mul, smul_mul_assoc, hE]
      module
    rw [this, e1]

def elementaryOneParameter (a b : Fin n) (s : ℝ) : GL (Fin n) ℝ :=
  if hs : |s| < 1 then
    ⟨1 + s • single a b 1, 1 - (s * cc a b s) • single a b 1,
      (inv1 _ _ s _ (single_mul_single_self a b) (cc_mul hs)).1, (inv1 _ _ s _ (single_mul_single_self a b) (cc_mul hs)).2.1⟩
  else 1

theorem zz_val_eq_one_add_smul_single {a b : Fin n} {s : ℝ} (hs : |s| < 1) : (elementaryOneParameter a b s).val = 1 + s • single a b 1 := by
  unfold elementaryOneParameter; rw [dif_pos hs]

theorem zz_inv_eq_one_sub_smul_single {a b : Fin n} {s : ℝ} (hs : |s| < 1) : (elementaryOneParameter a b s).inv = 1 - (s * cc a b s) • single a b 1 := by
  unfold elementaryOneParameter; rw [dif_pos hs]

theorem zz_apply_zero_eq_one (a b : Fin n) : elementaryOneParameter a b 0 = 1 := by
  apply Units.ext
  rw [zz_val_eq_one_add_smul_single (by norm_num), zero_smul, add_zero]; rfl

theorem cc_zero (a b : Fin n) : cc a b 0 = 1 := by simp [cc]

theorem cc_bd {a b : Fin n} {s : ℝ} (hs : |s| < 1 / 2) : |cc a b s| ≤ 2 := by
  obtain ⟨h0, h1⟩ := dd_nonneg_and_le_one a b
  have h2 := (abs_lt.1 hs).1
  have h3 : (1 / 2 : ℝ) ≤ 1 + s * dd a b := by nlinarith
  unfold cc
  rw [abs_inv, abs_of_pos (by linarith)]
  calc (1 + s * dd a b)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h3
    _ = 2 := by norm_num

theorem der (h1 : ConverseTheoremPreliminaries.St_r1) {f : GL (Fin n) ℝ → ℂ} (hf : IsSmoothOnRealGroup f) (a b : Fin n) {s : ℝ} (hs : |s| < 1) :
    HasDerivAt (fun t => f (elementaryOneParameter a b t)) ((cc a b s : ℂ) * wd [(a, b)] f (elementaryOneParameter a b s)) s := by
  have h := (h1 n f hf).2.2.2.2 (elementaryOneParameter a b) (single a b 1) s (by
    have : ∀ᶠ u in 𝓝 s, |u| < 1 := (isOpen_lt continuous_abs continuous_const).mem_nhds hs
    filter_upwards [this] with u hu
    rw [zz_val_eq_one_add_smul_single hu, zz_val_eq_one_add_smul_single hs]; module)
  convert h using 1
  rw [zz_inv_eq_one_sub_smul_single hs, (inv1 _ _ s _ (single_mul_single_self a b) (cc_mul hs)).2.2]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp [Matrix.smul_apply, single_apply]
  · intro d _ hd; simp [Matrix.smul_apply, single_apply, hd.symm]
  · simp
  · intro c _ hc; simp [Matrix.smul_apply, single_apply, hc.symm]
  · simp
end

end GeneralLinearForms.GodementJacquet.IntegrationByPartsRealGL
