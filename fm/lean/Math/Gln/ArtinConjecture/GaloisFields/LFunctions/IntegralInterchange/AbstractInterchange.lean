import Gln.ArtinConjecture.GaloisFields.LFunctions.ConfigurationMeasure.BoxDensity
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Swap
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGaloisProofs.ConfigMeasureFubini

variable {B : Base} {c : Consts} {W : TowerWithFamilies B}

theorem nu_congr2 (ax : W.Ax c) (i : W.Fam) (σ : ℝ) (Φ Ψ : List (Ptc B) → ℂ)
    (h : ∀ (k : ℕ) (π : Fin k → B.Form), (∀ a, W.Pool c i (π a)) → ∑ a, B.rank (π a) ≤ c.R →
      ∀ t : Fin k → ℝ, t ∈ box W c i k →
        Φ (List.ofFn fun a => (π a, (σ : ℂ) + t a * I)) = Ψ (List.ofFn fun a => (π a, (σ : ℂ) + t a * I))) :
    W.nu c i σ Φ = W.nu c i σ Ψ := by
  simp only [nu_eq ax]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun π hπ => ?_
  rw [Set.Finite.mem_toFinset] at hπ
  refine setIntegral_congr_fun (box_compact (W := W) (c := c) i k).measurableSet fun t ht => ?_
  simp only [h k π hπ.1 hπ.2 t ht]

theorem nu_mul_sum (ax : W.Ax c) (i : W.Fam) (σ : ℝ) {J : Type} (S : Finset J) (a : ℂ) (g : J → ℂ)
    (Φ : J → List (Ptc B) → ℂ)
    (h : ∀ j ∈ S, ∀ (k : ℕ) (π : Fin k → B.Form), (∀ a, W.Pool c i (π a)) → ∑ a, B.rank (π a) ≤ c.R →
      IntegrableOn (fun t => dens W c i σ π t * Φ j (List.ofFn fun b => (π b, (σ : ℂ) + t b * I))) (box W c i k)) :
    W.nu c i σ (fun cf => a * ∑ j ∈ S, g j * Φ j cf) = a * ∑ j ∈ S, g j * W.nu c i σ (Φ j) := by
  simp only [nu_eq ax]
  have e : ∀ k ∈ Finset.range (c.R + 1), ∀ π ∈ (finite_tup ax i k).toFinset,
      ∫ t in box W c i k, dens W c i σ π t * (a * ∑ j ∈ S, g j * Φ j (List.ofFn fun b => (π b, (σ : ℂ) + t b * I))) =
      ∑ j ∈ S, a * g j * ∫ t in box W c i k, dens W c i σ π t * Φ j (List.ofFn fun b => (π b, (σ : ℂ) + t b * I)) := by
    intro k _ π hπ
    rw [Set.Finite.mem_toFinset] at hπ
    have e1 : (fun t => dens W c i σ π t * (a * ∑ j ∈ S, g j * Φ j (List.ofFn fun b => (π b, (σ : ℂ) + t b * I)))) =
        fun t => ∑ j ∈ S, a * g j * (dens W c i σ π t * Φ j (List.ofFn fun b => (π b, (σ : ℂ) + t b * I))) := by
      funext t
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1, integral_finsetSum _ fun j hj => (h j hj k π hπ.1 hπ.2).const_mul _]
    simp only [integral_const_mul]
  rw [Finset.sum_congr rfl fun k hk => by rw [Finset.sum_congr rfl (e k hk)]]
  symm
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun j _ => by ring

def Q (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (cf : List (Ptc B)) : Prop :=
  (cf.map fun ξ => B.rank ξ.1).sum ≤ c.R ∧ ∀ ξ ∈ cf, |ξ.2.im| ≤ 3 * W.H c i

theorem Q_line (i : W.Fam) (σ : ℝ) {k : ℕ} (π : Fin k → B.Form) (t : Fin k → ℝ) :
    Q W c i (List.ofFn fun a => (π a, (σ : ℂ) + t a * I)) ↔ ∑ a, B.rank (π a) ≤ c.R ∧ t ∈ box W c i k := by
  simp only [Q, List.map_ofFn, List.sum_ofFn, Function.comp_def, List.forall_mem_ofFn_iff, box, Set.mem_pi,
    Set.mem_univ, true_implies, Set.mem_Icc, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
    zero_add, add_zero]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun a => ⟨by linarith [(abs_le.1 (h2 a)).1], (abs_le.1 (h2 a)).2⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun a => abs_le.2 ⟨by linarith [(h2 a).1], (h2 a).2⟩⟩

theorem swap_abs (ax : W.Ax c) (i : W.Fam) {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 2 * c.y)
    {J : Type} (S : Finset J) (sg : J → ℂ) (F : ℝ → ℂ) (Ps : J → ℝ → List (Ptc B) → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hF : Integrable F) (hFc : Continuous F)
    (hc : ∀ j ∈ S, ∀ (k : ℕ) (π : Fin k → B.Form), (∀ a, W.Pool c i (π a)) → ∑ a, B.rank (π a) ≤ c.R →
      ContinuousOn (fun x : ℝ × (Fin k → ℝ) => Ps j x.1 (List.ofFn fun a => (π a, (σ : ℂ) + x.2 a * I)))
        (Set.univ ×ˢ box W c i k))
    (hb : ∀ j ∈ S, ∀ (k : ℕ) (π : Fin k → B.Form), (∀ a, W.Pool c i (π a)) → ∑ a, B.rank (π a) ≤ c.R →
      ∀ t, ∀ τ ∈ box W c i k, ‖Ps j t (List.ofFn fun a => (π a, (σ : ℂ) + τ a * I))‖ ≤ C) :
    W.nu c i σ (fun cf => (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, F t * ∑ j ∈ S, sg j * Ps j t cf) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, F t * ∑ j ∈ S, sg j * W.nu c i σ (Ps j t) := by
  set Φf : ℝ → List (Ptc B) → ℂ := fun t cf =>
    if Q W c i cf then (2 * Real.pi : ℂ)⁻¹ * (F t * ∑ j ∈ S, sg j * Ps j t cf) else 0 with hΦf
  set b : ℝ → ℝ := fun t => ‖(2 * Real.pi : ℂ)⁻¹‖ * (‖F t‖ * ∑ j ∈ S, ‖sg j‖ * C) with hbdef
  have hbi : Integrable b := (hF.norm.mul_const _).const_mul _
  have hcS : ∀ (k : ℕ) (π : Fin k → B.Form), (∀ a, W.Pool c i (π a)) → ∑ a, B.rank (π a) ≤ c.R →
      ContinuousOn (fun x : ℝ × (Fin k → ℝ) => (2 * Real.pi : ℂ)⁻¹ * (F x.1 * ∑ j ∈ S, sg j *
        Ps j x.1 (List.ofFn fun a => (π a, (σ : ℂ) + x.2 a * I)))) (Set.univ ×ˢ box W c i k) := by
    intro k π hπ hr
    refine continuousOn_const.mul ((hFc.comp continuous_fst).continuousOn.mul
      (continuousOn_finsetSum _ fun j hj => continuousOn_const.mul (hc j hj k π hπ hr)))
  have hfub := nu_fubini ax i hσ hσ' volume Φf b hbi fun k π hπ => by
    refine ⟨?_, fun t τ _ hτ => ?_⟩
    · by_cases hr : ∑ a, B.rank (π a) ≤ c.R
      · have hm := (hcS k π hπ hr).measurable_piecewise (continuousOn_const (c := (0 : ℂ)))
          (MeasurableSet.univ.prod (box_compact (W := W) (c := c) i k).measurableSet)
        convert hm using 1
        funext x
        simp only [hΦf, Set.piecewise, Set.mem_prod, Set.mem_univ, true_and, Q_line, hr]
      · have : (fun x : ℝ × (Fin k → ℝ) => Φf x.1 (List.ofFn fun a => (π a, (σ : ℂ) + x.2 a * I))) = fun _ => 0 := by
          funext x
          simp only [hΦf, Q_line, hr, false_and, if_false]
        rw [this]
        exact measurable_const
    · simp only [hΦf]
      split_ifs with hq
      · rw [Q_line] at hq
        simp only [hbdef, norm_mul]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (norm_nonneg _)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hb j hj k π hπ hq.1 t τ hq.2) (norm_nonneg _)
      · rw [norm_zero]
        positivity
  have e1 : W.nu c i σ (fun cf => (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, F t * ∑ j ∈ S, sg j * Ps j t cf) =
      W.nu c i σ fun cf => ∫ t, Φf t cf := by
    refine nu_congr2 ax i σ _ _ fun k π hπ hr τ hτ => ?_
    have hq : Q W c i (List.ofFn fun a => (π a, (σ : ℂ) + τ a * I)) := (Q_line i σ π τ).2 ⟨hr, hτ⟩
    simp only [hΦf, if_pos hq, integral_const_mul]
  have e2 : ∀ t, W.nu c i σ (Φf t) = (2 * Real.pi : ℂ)⁻¹ * (F t * ∑ j ∈ S, sg j * W.nu c i σ (Ps j t)) := by
    intro t
    have e3 : W.nu c i σ (Φf t) = W.nu c i σ fun cf => ((2 * Real.pi : ℂ)⁻¹ * F t) * ∑ j ∈ S, sg j * Ps j t cf := by
      refine nu_congr2 ax i σ _ _ fun k π hπ hr τ hτ => ?_
      have hq : Q W c i (List.ofFn fun a => (π a, (σ : ℂ) + τ a * I)) := (Q_line i σ π τ).2 ⟨hr, hτ⟩
      simp only [hΦf, if_pos hq, mul_assoc]
    rw [e3, nu_mul_sum ax i σ S _ sg _ fun j hj k π hπ hr => ?_, mul_assoc]
    have hct : ContinuousOn (fun τ : Fin k → ℝ => Ps j t (List.ofFn fun a => (π a, (σ : ℂ) + τ a * I)))
        (box W c i k) :=
      (hc j hj k π hπ hr).comp (continuous_const.prodMk continuous_id).continuousOn fun τ hτ => ⟨trivial, hτ⟩
    exact ((dens_cont ax i hσ hσ' π hπ).continuousOn.mul hct).integrableOn_compact
      (box_compact (W := W) (c := c) i k)
  rw [e1, ← hfub.2]
  simp only [e2]
  rw [integral_const_mul]

end ArtinGaloisProofs.A6Swap
