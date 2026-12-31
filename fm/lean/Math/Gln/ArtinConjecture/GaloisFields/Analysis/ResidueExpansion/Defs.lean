import Gln.ArtinConjecture.GaloisFields.Analysis.ResidueExpansion.OneVariable
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open MeasureTheory Complex Filter Topology Set
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MultivariateResidueExpansion

abbrev ContourState (k₀ : ℕ) := Option (Option (Fin k₀))

def nu {k₀ : ℕ} : ContourState k₀ → Measure ℝ
  | some (some _) => Measure.dirac 0
  | _ => volume

instance nu_sf {k₀ : ℕ} (s : ContourState k₀) : SigmaFinite (nu s) := by
  rcases s with _ | (_ | b) <;> unfold nu <;> infer_instance

structure Dat (m k₀ : ℕ) where
  E : Fin m → Fin k₀ → Prop
  p : Fin k₀ → ℂ
  κ' : ℝ
  κ : ℝ
  A : ℝ
  Ψ : (Fin m → ℂ) → ℂ
  U : Set (Fin m → ℂ)
  inj : Function.Injective p
  le : κ' ≤ κ
  hp : ∀ b, κ' < (p b).re ∧ (p b).re < κ
  hU : IsOpen U
  hsub : {u | ∀ a, κ' ≤ (u a).re ∧ (u a).re ≤ κ} ⊆ U
  hd : DifferentiableOn ℂ Ψ U
  hb : ∀ u : Fin m → ℂ, (∀ a, κ' ≤ (u a).re ∧ (u a).re ≤ κ) → ‖Ψ u‖ ≤ A * ∏ a, (1 + |(u a).im|) ^ (-2 : ℝ)

namespace Dat
variable {m k₀ : ℕ} (d : Dat m k₀)

def pt : ContourState k₀ → ℝ → ℂ
  | none => fun t => d.κ + t * I
  | some none => fun t => d.κ' + t * I
  | some (some b) => fun _ => d.p b

def den (a : Fin m) (s : ContourState k₀) (z : ℂ) : ℂ :=
  ∏ b, if d.E a b ∧ s ≠ some (some b) then z - d.p b else 1

def wt (a : Fin m) : ContourState k₀ → ℂ
  | some (some b) => if d.E a b then 2 * Real.pi else 0
  | _ => 1

def pts (σ : Fin m → ContourState k₀) (t : Fin m → ℝ) : Fin m → ℂ := fun a => d.pt (σ a) (t a)

def fn (σ : Fin m → ContourState k₀) (t : Fin m → ℝ) : ℂ :=
  d.Ψ (d.pts σ t) / ∏ a, d.den a (σ a) (d.pts σ t a)

def WeightedIteratedIntegral (σ : Fin m → ContourState k₀) : ℂ :=
  (∏ a, d.wt a (σ a)) * ∫ t, d.fn σ t ∂Measure.pi (fun a => nu (σ a))

theorem pt_re (s : ContourState k₀) (t : ℝ) : d.κ' ≤ (d.pt s t).re ∧ (d.pt s t).re ≤ d.κ := by
  rcases s with _ | (_ | b)
  · simp [pt, d.le]
  · simp [pt, d.le]
  · exact ⟨(d.hp b).1.le, (d.hp b).2.le⟩

theorem pt_cont (s : ContourState k₀) : Continuous (d.pt s) := by
  rcases s with _ | (_ | b)
  · show Continuous fun t : ℝ => (d.κ : ℂ) + t * I; fun_prop
  · show Continuous fun t : ℝ => (d.κ' : ℂ) + t * I; fun_prop
  · exact continuous_const

theorem pts_mem (σ : Fin m → ContourState k₀) (t : Fin m → ℝ) : d.pts σ t ∈ d.U :=
  d.hsub fun a => d.pt_re (σ a) (t a)

theorem pts_cont (σ : Fin m → ContourState k₀) : Continuous (d.pts σ) :=
  continuous_pi fun a => (d.pt_cont (σ a)).comp (continuous_apply a)

theorem fac_lb (a : Fin m) (s : ContourState k₀) (b : Fin k₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ t, c ≤ ‖(if d.E a b ∧ s ≠ some (some b) then d.pt s t - d.p b else 1)‖ := by
  by_cases h : d.E a b ∧ s ≠ some (some b)
  · simp only [if_pos h]
    rcases s with _ | (_ | b')
    · refine ⟨d.κ - (d.p b).re, by linarith [(d.hp b).2], fun t => ?_⟩
      have := Complex.abs_re_le_norm (d.pt none t - d.p b)
      have e : (d.pt none t - d.p b).re = d.κ - (d.p b).re := by simp [pt]
      rw [e] at this
      linarith [le_abs_self (d.κ - (d.p b).re)]
    · refine ⟨(d.p b).re - d.κ', by linarith [(d.hp b).1], fun t => ?_⟩
      have := Complex.abs_re_le_norm (d.pt (some none) t - d.p b)
      have e : (d.pt (some none) t - d.p b).re = d.κ' - (d.p b).re := by simp [pt]
      rw [e] at this
      linarith [neg_abs_le (d.κ' - (d.p b).re)]
    · have hne : b' ≠ b := fun e => h.2 (by rw [e])
      refine ⟨‖d.p b' - d.p b‖, norm_pos_iff.2 (sub_ne_zero.2 (d.inj.ne hne)), fun t => le_refl _⟩
  · refine ⟨1, one_pos, fun t => ?_⟩
    simp [h]

theorem den_lb (a : Fin m) (s : ContourState k₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, d.den a s (d.pt s t) ≠ 0 ∧ ‖(d.den a s (d.pt s t))⁻¹‖ ≤ C := by
  choose c hc0 hc using d.fac_lb a s
  refine ⟨∏ b, (c b)⁻¹, Finset.prod_nonneg fun b _ => (inv_pos.2 (hc0 b)).le, fun t => ⟨?_, ?_⟩⟩
  · unfold den
    rw [Finset.prod_ne_zero_iff]
    intro b _ e
    have := hc b t
    rw [e, norm_zero] at this
    linarith [hc0 b]
  · unfold den
    rw [norm_inv, norm_prod, ← Finset.prod_inv_distrib]
    exact Finset.prod_le_prod₀ (fun b _ => by positivity) fun b _ => inv_anti₀ (hc0 b) (hc b t)

theorem A_nonneg : 0 ≤ d.A := by
  have h := d.hb (fun _ => (d.κ : ℂ)) (fun a => by simp [d.le])
  have hp : 0 < ∏ a : Fin m, (1 + |((fun _ => (d.κ : ℂ)) a).im|) ^ (-2 : ℝ) :=
    Finset.prod_pos fun a _ => by positivity
  by_contra hneg
  have hneg := not_le.1 hneg
  nlinarith [mul_neg_of_neg_of_pos hneg hp, norm_nonneg (d.Ψ fun _ => (d.κ : ℂ))]

theorem den_cont (σ : Fin m → ContourState k₀) : Continuous fun t => ∏ a, d.den a (σ a) (d.pts σ t a) := by
  refine continuous_finsetProd _ fun a _ => ?_
  unfold den
  refine continuous_finsetProd _ fun b _ => ?_
  split_ifs
  · exact (((d.pt_cont (σ a)).comp (continuous_apply a)).sub continuous_const)
  · exact continuous_const

theorem fn_cont (σ : Fin m → ContourState k₀) : Continuous (d.fn σ) := by
  refine Continuous.div (d.hd.continuousOn.comp_continuous (d.pts_cont σ) (d.pts_mem σ)) (d.den_cont σ) fun t => ?_
  rw [Finset.prod_ne_zero_iff]
  intro a _
  exact ((d.den_lb a (σ a)).choose_spec.2 (t a)).1

def hh {k₀ : ℕ} : ContourState k₀ → ℝ → ℝ
  | some (some _) => fun _ => 1
  | _ => fun t => (1 + |t|) ^ (-2 : ℝ)

theorem integrable_one_add_abs_rpow_neg_two₂ : Integrable fun t : ℝ => (1 + |t|) ^ (-2 : ℝ) := by
  refine integrable_inv_one_add_sq.mono' ?_ (Eventually.of_forall fun t => ?_)
  · exact (Continuous.rpow_const (by fun_prop) fun t => Or.inl (by positivity)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact one_add_abs_rpow_neg_two_le t

theorem integrable_majorant {k₀ : ℕ} (s : ContourState k₀) : Integrable (hh s) (nu s) := by
  rcases s with _ | (_ | b)
  · exact integrable_one_add_abs_rpow_neg_two₂
  · exact integrable_one_add_abs_rpow_neg_two₂
  · show Integrable (fun _ : ℝ => (1 : ℝ)) (Measure.dirac 0)
    exact integrable_const _

theorem one_add_abs_im_rpow_neg_two_le_majorant (s : ContourState k₀) (t : ℝ) : (1 + |(d.pt s t).im|) ^ (-2 : ℝ) ≤ hh s t := by
  rcases s with _ | (_ | b)
  · simp [pt, hh]
  · simp [pt, hh]
  · show (1 + |(d.p b).im|) ^ (-2 : ℝ) ≤ 1
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg (d.p b).im]) (by norm_num)

theorem fn_int (σ : Fin m → ContourState k₀) : Integrable (d.fn σ) (Measure.pi fun a => nu (σ a)) := by
  choose C hC0 hC using fun a => d.den_lb a (σ a)
  have hi := (Integrable.fintype_prod (f := fun a => hh (σ a)) (μ := fun a => nu (σ a))
    fun a => integrable_majorant (σ a)).const_mul (d.A * ∏ a, C a)
  refine hi.mono' (d.fn_cont σ).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  have h1 : ‖d.Ψ (d.pts σ t)‖ ≤ d.A * ∏ a, hh (σ a) (t a) := by
    refine (d.hb _ fun a => d.pt_re (σ a) (t a)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ d.A_nonneg
    exact Finset.prod_le_prod₀ (fun a _ => by positivity) fun a _ => d.one_add_abs_im_rpow_neg_two_le_majorant (σ a) (t a)
  have h2 : ‖(∏ a, d.den a (σ a) (d.pts σ t a))⁻¹‖ ≤ ∏ a, C a := by
    rw [norm_inv, norm_prod, ← Finset.prod_inv_distrib]
    refine Finset.prod_le_prod₀ (fun a _ => by positivity) fun a _ => ?_
    rw [← norm_inv]
    exact (hC a (t a)).2
  have e : d.fn σ t = d.Ψ (d.pts σ t) * (∏ a, d.den a (σ a) (d.pts σ t a))⁻¹ := by
    rw [fn, div_eq_mul_inv]
  rw [e, norm_mul]
  have hA := d.A_nonneg
  have hP : 0 ≤ ∏ a, hh (σ a) (t a) := Finset.prod_nonneg fun a _ => by
    rcases σ a with _ | (_ | b) <;> simp [hh] <;> positivity
  calc ‖d.Ψ (d.pts σ t)‖ * ‖(∏ a, d.den a (σ a) (d.pts σ t a))⁻¹‖
      ≤ (d.A * ∏ a, hh (σ a) (t a)) * ∏ a, C a := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = d.A * (∏ a, C a) * ∏ a, hh (σ a) (t a) := by ring

end Dat
end ArtinGaloisProofs.MultivariateResidueExpansion
