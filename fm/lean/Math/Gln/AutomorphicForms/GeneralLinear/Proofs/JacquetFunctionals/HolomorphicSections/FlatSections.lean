import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.HolomorphicSections.FlatSectionHolomorphic

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.HolomorphicFlatSections
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals
open GeneralLinearForms.Proofs₂.SmoothFunctionsOnGL GeneralLinearForms.Proofs₂.LieDerivativeTranslation

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem uni_mul {y y' : GL (Fin n) 𝕜} (h : Uni y) (h' : Uni y') : Uni (y * y') := by
  intro a b hab
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single a]
  · rw [h a a le_rfl, if_pos rfl, one_mul, h' a b hab]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with l | l
    · rw [h a k l.le, if_neg (ne_of_gt l), zero_mul]
    · rw [h' k b (hab.trans l.le), if_neg (ne_of_gt (lt_of_le_of_lt hab l)), mul_zero]
  · simp

theorem diagonal_mul_mul_diagonal_inv_apply (t : Fin n → 𝕜ˣ) (y : GL (Fin n) 𝕜) (a b : Fin n) : (dg t * y * (dg t)⁻¹).val a b = t a * y.val a b * ((t b)⁻¹ : 𝕜ˣ).val := by
  show ((diagonal fun i => (t i : 𝕜)) * y.val * diagonal fun i => ((t i)⁻¹ : 𝕜ˣ).val) a b = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem unipotent_diagonal_conj₃ (t : Fin n → 𝕜ˣ) {y : GL (Fin n) 𝕜} (h : Uni y) : Uni (dg t * y * (dg t)⁻¹) := by
  intro a b hab
  rw [diagonal_mul_mul_diagonal_inv_apply, h a b hab]
  split_ifs with e
  · subst e; simp
  · simp

theorem diagonal_mul_diagonal_units₂ (t t' : Fin n → 𝕜ˣ) : dg t * dg t' = dg (t * t') := by
  refine Units.ext ?_
  simp [dg, diagonal_mul_diagonal]

theorem exists_entry_bound₂ (g : GL (Fin n) 𝕜) : ∃ C, HasEntriesBoundedBy C g := by
  refine ⟨∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖), fun a b => ?_⟩
  have : ‖g.val a b‖ + ‖g.inv a b‖ ≤ ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) :=
    le_trans (Finset.single_le_sum (f := fun b => ‖g.val a b‖ + ‖g.inv a b‖) (fun _ _ => by positivity) (Finset.mem_univ b))
      (Finset.single_le_sum (f := fun a => ∑ b, (‖g.val a b‖ + ‖g.inv a b‖)) (fun _ _ => by positivity) (Finset.mem_univ a))
  exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans this, (le_add_of_nonneg_left (norm_nonneg _)).trans this⟩

def cT (v : Fin n → ℂ) (t : Fin n → 𝕜ˣ) : ℂ := ∑ i, (v i * dd 𝕜) * (Real.log ‖(t i).val‖ : ℂ)

theorem torusExponent_mul (v : Fin n → ℂ) (t t' : Fin n → 𝕜ˣ) : cT v (t * t') = cT v t + cT v t' := by
  unfold cT
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.mul_apply, Units.val_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (t i).ne_zero) (norm_ne_zero_iff.2 (t' i).ne_zero)]
  push_cast; ring

theorem prod_mp (v : Fin n → ℂ) (t : Fin n → 𝕜ˣ) (s : ℂ) : ∏ i, mp (t i).val (s * v i) = exp (s * cT v t) := by
  unfold cT
  rw [Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mp, md, Real.log_pow]
  push_cast
  congr 1; ring

theorem character_shift_exponent (x : CharacterEntry) (u : ℂ) (t : 𝕜ˣ) : ch (x.1, x.2 + u) t = ch x t * mp t.val u := by
  unfold ArchimedeanWhittaker.ch mp
  simp only
  rw [add_mul, Complex.exp_add]; ring

def lam (τ : GL (Fin n) 𝕜 → Fin n → ℝ) (v : Fin n → ℂ) : GL (Fin n) 𝕜 → ℂ := ∑ i, (v i * dd 𝕜) • fun g => (Real.log (τ g i) : ℂ)

theorem main : St_k1 → LieDerivativeRules → St_k2 → IwasawaModuliSmoothLog → JacquetFunctionals.St_hs → ExponentListShiftRules → St_flat := by
  intro k1 k1b k2 kiw hs lst 𝕜 _ n L v f hf
  obtain ⟨τ, -, τs, τv⟩ := kiw 𝕜 n
  have hl : Sm (lam τ v) := (Sm_sum_and_wdk_sum_smul Finset.univ _ _ τs).1
  have l1 : ∀ (y : GL (Fin n) 𝕜) (t : Fin n → 𝕜ˣ) (o : GL (Fin n) 𝕜), Uni y → IsUnitaryGL o → lam τ v (y * dg t * o) = cT v t := by
    intro y t o hy ho
    unfold lam cT
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, τv y t o hy ho]
  have l2 : ∀ (y : GL (Fin n) 𝕜) (t : Fin n → 𝕜ˣ) (g : GL (Fin n) 𝕜), Uni y → lam τ v (y * dg t * g) = cT v t + lam τ v g := by
    intro y t g hy
    obtain ⟨C, hC⟩ := exists_entry_bound₂ g
    obtain ⟨y', t', o, hy', ho, rfl, -⟩ := (k2 𝕜 n).2.2 g C hC
    have e : y * dg t * (y' * dg t' * o) = (y * (dg t * y' * (dg t)⁻¹)) * dg (t * t') * o := by
      rw [← diagonal_mul_diagonal_units₂]; group
    rw [e, l1 _ _ _ (uni_mul hy (unipotent_diagonal_conj₃ t hy')) ho, l1 _ _ _ hy' ho, torusExponent_mul]
  refine ⟨fun s => f * ExpFamily (lam τ v) s, hs_flat k1 k1b hs hl hf.1, ?_, fun s => ⟨smooth_mul_of_smooth hf.1 (Sm_Ex_of_Sm hl s), fun y t g hy => ?_⟩, fun s y t o hy ho => ?_⟩
  · funext g; simp [ExpFamily]
  · show f (y * dg t * g) * exp (s * lam τ v (y * dg t * g)) = _ * (f g * exp (s * lam τ v g))
    have e : ∀ i : Fin n, ch ((auxiliaryItem₄ L (s • v)).getD i 0) (t i) * mp (t i).val (((n : ℂ) - 1) / 2 - i.val) =
        (ch (L.getD i 0) (t i) * mp (t i).val (((n : ℂ) - 1) / 2 - i.val)) * mp (t i).val (s * v i) := by
      intro i
      rw [(lst n L (s • v) 0 0 0).2.1 i, character_shift_exponent]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    simp only [e]
    rw [Finset.prod_mul_distrib, prod_mp, hf.2 y t g hy, l2 y t g hy, mul_add, Complex.exp_add]
    ring
  · show f (y * dg t * o) * exp (s * lam τ v (y * dg t * o)) = _
    rw [l1 y t o hy ho, prod_mp]

end GeneralLinearForms.Proofs₂.HolomorphicFlatSections
