import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.RealQuadraticExtension

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaFactorMultisetShift
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse

def gi (w : ℂ) : ℂ := (Gammaℝ w)⁻¹

theorem pi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero

theorem gne {w : ℂ} (h : w.im ≠ 0) : gi w ≠ 0 := by
  unfold gi
  refine inv_ne_zero fun h0 => h ?_
  obtain ⟨n, rfl⟩ := Gammaℝ_eq_zero_iff.1 h0
  simp

theorem dd1 : dd ℝ = 1 := Module.finrank_self ℝ

theorem weight_real_neg (i : ℤ) : wt ℝ (-i) = wt ℝ i := by
  unfold wt
  rw [if_pos dd1, if_pos dd1]
  omega

theorem weight_eq_zero_or_one (i : ℤ) : (wt ℝ i : ℂ) = 0 ∨ (wt ℝ i : ℂ) = 1 := by
  have : wt ℝ i = 0 ∨ wt ℝ i = 1 := by
    unfold wt
    rw [if_pos dd1]
    omega
  rcases this with h | h <;> simp [h]

theorem iLR (i : ℤ) (w : ℂ) : iL ℝ (i, w) = gi (w + wt ℝ i) := by
  unfold iL gi
  rw [if_pos dd1]

theorem iRR (i : ℤ) (w : ℂ) : iR ℝ (i, w) = I ^ (-(wt ℝ i : ℤ)) * gi (1 - w + wt ℝ i) := by
  unfold iR
  rw [iLR, weight_real_neg]

def pp (s : ℂ) (x : CharacterEntry) : ℂ := (s + x.2 + wt ℝ x.1) / (2 * Real.pi)
def qq (s : ℂ) (x : CharacterEntry) : ℂ := (wt ℝ x.1 - 1 - s - x.2) / (2 * Real.pi)

theorem pq (s : ℂ) (x : CharacterEntry) : pp s x * qq s x = -(1 / (4 * (Real.pi : ℂ) ^ 2)) * ((s + x.2) * (s + x.2 + 1)) := by
  unfold pp qq
  have := pi0
  rcases weight_eq_zero_or_one x.1 with h | h <;> rw [h] <;> field_simp <;> ring

theorem EL_ne_zero_of_im_ne_zero (L : Multiset CharacterEntry) (s : ℂ) (h : ∀ x ∈ L, (s + x.2).im ≠ 0) : GaussianGammaProductLeft ℝ L s ≠ 0 := by
  refine Multiset.prod_ne_zero fun h0 => ?_
  obtain ⟨x, hx, e⟩ := Multiset.mem_map.1 h0
  rw [iLR] at e
  exact mul_ne_zero (exp_ne_zero _) (gne (by simpa using h x hx)) e

theorem ER_ne_zero_of_im_ne_zero (L : Multiset CharacterEntry) (s : ℂ) (h : ∀ x ∈ L, (s + x.2).im ≠ 0) : GaussianGammaProductRight ℝ L s ≠ 0 := by
  refine Multiset.prod_ne_zero fun h0 => ?_
  obtain ⟨x, hx, e⟩ := Multiset.mem_map.1 h0
  rw [iRR] at e
  refine mul_ne_zero (exp_ne_zero _) (mul_ne_zero (zpow_ne_zero _ I_ne_zero) (gne ?_)) e
  have := h x hx
  simp only [add_im, sub_im, one_im, natCast_im, add_zero, zero_sub] at this ⊢
  exact neg_ne_zero.2 this

def AA (L : Multiset CharacterEntry) : Multiset ℂ := L.map (fun x => -x.2) + L.map fun x => -x.2 - 1
def WW (L : Multiset CharacterEntry) : ℂ[X] := ((AA L).map fun a => X - C a).prod

theorem prod_mul_prod_eq_rootPolynomial_eval (L : Multiset CharacterEntry) (s : ℂ) : (L.map (pp s)).prod * (L.map (qq s)).prod =
    (-(1 / (4 * (Real.pi : ℂ) ^ 2))) ^ Multiset.card L * (WW L).eval s := by
  unfold WW AA
  rw [eval_multiset_prod, Multiset.map_add, Multiset.map_add, Multiset.prod_add, Multiset.map_map, Multiset.map_map,
    Multiset.map_map, Multiset.map_map, ← Multiset.prod_map_mul, ← Multiset.prod_map_mul,
    ← Multiset.prod_replicate, ← Multiset.map_const', ← Multiset.prod_map_mul]
  refine congrArg _ (Multiset.map_congr rfl fun x _ => ?_)
  rw [pq]
  simp only [Function.comp, eval_sub, eval_X, eval_C]
  ring

end GeneralLinearForms.Proofs₂.GammaFactorMultisetShift
