import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Universal.Combination
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Steps
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaSeries.RegularConnection
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaSeries.ClassicalPropertiesProofs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family.Universal
open Matrix MumfordTateTateForms MumfordTateTateForms.LG MumfordTateTateForms.LG.LevelRing MumfordTateTateForms.LG.LevelRing.J MumfordTateTateForms.LG.LevelRing.D

variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {Z : Lin n g}
  {r : Option (Fin g) → Φ.ι → IntegersAwayFrom₂ K₀ Φ.b}

variable (Φ) in
def HasDuplication : Prop :=
  ∃ φ : Φ.ι → (Fin n → ℂ) → Fn g,
    (∀ y ∈ Φ.T, ∀ i, AnalyticEverywhere (φ i y) ∧ φ i y 0 = Φ.θ i y 0 / 2 ∧ gr (φ i y) = gr (Φ.θ i y)) ∧
    ∀ i j, IsCombination Φ (fun s y z => Φ.θ s y (z + z)) fun y z => φ i y z * φ j y z

theorem HasDuplication.exists_dual (hd : HasDuplication Φ) (h : Pre Φ) (hr : IsParameterSystem Φ r)
    (k l : Fin g) : ∃ c : Φ.ι → Φ.Reg, ∀ y ∈ Φ.T, ∀ (α : Mat ℂ g) (γ : ℂ), α.IsSymm →
      α k l = 2 * ∑ s, (c s).1 y * (γ * Φ.θ s y 0 + ct α (HessianAtOrigin (Φ.θ s y))) := by
  obtain ⟨φ, hφ, hmul⟩ := hd
  let f (k : Fin g) (y : Fin n → ℂ) : Fn g := fun z => ∑ i, (r (some k) i : ℂ) * φ i y z
  have hf (k) : IsCombination Φ φ (f k) := .sum (fun i => regular_const (r _ i).2) (.self φ)
  obtain ⟨c, hc⟩ := (hf k).mul (hf l) hmul
  refine ⟨c, fun y hy α γ hα => ?_⟩
  have an (k) : AnalyticEverywhere (f k y) := analyticEverywhere_sum_mul (fun i => (hφ y hy i).1) _
  have value (k) : f k y 0 = 0 := by
    simp [f, (hφ y hy _).2.1, ← mul_div_assoc, ← Finset.sum_div, hr.value y hy]
  have grad (k a) : gr (f k y) a = if k = a then 1 else 0 := by
    rw [gr_sum fun i => (hφ y hy i).1]
    simp only [(hφ y hy _).2.2]
    simpa [gr] using hr.deriv y hy (some k) a
  have zero : ∑ s, (c s).1 y * Φ.θ s y 0 = 0 := by simpa [value] using (hc y hy 0).symm
  have hess (a b) : ∑ s, (c s).1 y * HessianAtOrigin (Φ.θ s y) a b =
      (gr (f k y) a * gr (f l y) b + gr (f k y) b * gr (f l y) a) / 4 := by
    have e := hessian_double (analyticEverywhere_sum_mul (function_is_analytic h hy) fun s => (c s).1 y) a b
    rw [← funext (hc y hy), hessian_mul (an k) (an l), hs_sum (function_is_analytic h hy), value, value] at e
    linear_combination e / -4
  have swap : ∑ s, (c s).1 y * ct α (HessianAtOrigin (Φ.θ s y)) =
      ∑ a, ∑ b, α a b * ∑ s, (c s).1 y * HessianAtOrigin (Φ.θ s y) a b := by
    simp only [ct, Finset.mul_sum, mul_left_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp only [mul_add, Finset.sum_add_distrib, mul_left_comm _ γ, ← Finset.mul_sum, zero, swap, hess,
    ← mul_div_assoc, ← Finset.sum_div, grad]
  simp [hα.apply k l]
  ring

theorem connection_regular (hs : Std Φ Z 0) (h : Pre Φ) (hR : Rel Φ Φ.Reg) (hJ : J2 Φ)
    (hr : IsParameterSystem Φ r) (hd : HasDuplication Φ) (ν : Fin n) (a b : Fin (g + g)) :
    (fun y => FrameConnectionMatrix Φ ν y a b) ∈ RegularFunctionSubring Φ := by
  choose! symm γ eqn using fun y (hy : y ∈ Φ.T) => D.heat_equation_chartDeriv (ν := ν) (shapeRow_of stk) hs h hy
  have jet := D.jets h hR hJ
  have der (i L) := (chartDeriv_mem_regularOnBase (ν := ν) h (jet i L)).2
  have origin (y hy i) := eqn y hy i 0
  simp only [psi0] at origin
  have strip (f : Fn n) (hf : ∀ i, (fun y => f y * Φ.θ i y 0) ∈ RegularFunctionSubring Φ) : f ∈ RegularFunctionSubring Φ :=
    regularOnBase_congr (regular_sum fun i => mul_mem (regular_const (r none i).2) (hf i)) fun y hy => by
      simp [mul_left_comm _ (f y), ← Finset.mul_sum, hr.value y hy]
  have hα (k l) : (fun y => al Φ ν y k l) ∈ RegularFunctionSubring Φ := by
    obtain ⟨c, hc⟩ := hd.exists_dual h hr k l
    refine regularOnBase_congr (mul_mem (ofNat_mem _ 2)
      (regular_sum fun s => mul_mem (mem_regularOnBase_of_regular (c s).2) (der s []))) fun y hy => ?_
    simp only [hc y hy _ (γ y) (symm y hy), ← origin y hy]
    rfl
  have hγ : γ ∈ RegularFunctionSubring Φ := strip γ fun i =>
    regularOnBase_congr (sub_mem (der i []) (regular_sum fun k => regular_sum fun l =>
      mul_mem (hα k l) (jet i [k, l]))) fun y hy => eq_sub_of_add_eq (origin y hy i).symm
  have known (i) (L : List (Fin g)) := sub_mem (add_mem (mul_mem hγ (jet i L))
    (regular_sum fun s : Fin g × Fin g => mul_mem (hα s.1 s.2) (jet i (L ++ [s.1, s.2])))) (der i L)
  have diagonal (k m) : (fun y => FrameConnectionMatrix Φ ν y (ca g k) (ca g m)) ∈ RegularFunctionSubring Φ := by
    have row (i) : (fun y => ∑ k, FrameConnectionMatrix Φ ν y (ca g k) (ca g m) * pd k (Φ.θ i y) 0) ∈ RegularFunctionSubring Φ :=
      regularOnBase_congr (known i [m]) fun y hy =>
        eq_sub_of_add_eq' (add_eq_of_eq_sub (jet_equations h hy (eqn y hy i) m m).1)
    refine regularOnBase_congr (regular_sum fun i => mul_mem (regular_const (r (some k) i).2) (row i))
      fun y hy => ?_
    simp only [Pi.mul_apply, Finset.mul_sum, mul_left_comm (r _ _ : ℂ)]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hr.deriv y hy]
  induction a using Fin.addCases with
  | left k =>
    induction b using Fin.addCases with
    | left m => exact diagonal k m
    | right m =>
      refine regularOnBase_congr (neg_mem (add_mem (hα k m) (hα k m))) fun y _ => ?_
      simp only [al, Pi.neg_apply, Pi.add_apply, Matrix.smul_apply, submatrix_apply, smul_eq_mul]
      ring
  | right k =>
    induction b using Fin.addCases with
    | left m =>
      refine strip _ fun i => regularOnBase_congr (sub_mem (regular_sum fun s =>
        add_mem (mul_mem (diagonal s m) (jet i [k, s])) (mul_mem (diagonal s k) (jet i [m, s])))
          (known i [k, m])) fun y hy => ?_
      have e := (jet_equations h hy (eqn y hy i) k m).2
      simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, List.cons_append, List.nil_append,
        List.foldr] at e ⊢
      linear_combination -e
    | right m => exact regularOnBase_congr (neg_mem (diagonal m k)) fun y hy => (connectionMatrix_symplectic_relations h hy k m).2

end MainClauses.AnabelianReciprocity.ProP.Family.Universal
