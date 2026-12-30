import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.TruncatedSeries.MagnusTruncation
namespace AbsoluteGrothendieck.SenOperatorTraceBound.SenBoundCusps
open AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra AbsoluteGrothendieck.SenOperatorTraceBound
noncomputable section
variable (p : ℕ) [Fact p.Prime] {R : ℕ}

theorem senCusp_ev1_add (x y : W0 R 4 → ℂ_[p]) (φ : Fin R → ℂ_[p]) :
    ev1 p (x + y) φ = ev1 p x φ + ev1 p y φ := by
  simp only [ev1, Pi.add_apply, add_mul, Finset.sum_add_distrib]
theorem ev1_sub (x y : W0 R 4 → ℂ_[p]) (φ : Fin R → ℂ_[p]) :
    ev1 p (x - y) φ = ev1 p x φ - ev1 p y φ := by
  simp only [ev1, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
theorem senCusp_ev1_smul (t : ℂ_[p]) (x : W0 R 4 → ℂ_[p]) (φ : Fin R → ℂ_[p]) :
    ev1 p (t • x) φ = t * ev1 p x φ := by
  simp only [ev1, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
theorem quadraticEval_add (x y : W0 R 4 → ℂ_[p]) (φ ψ : Fin R → ℂ_[p]) :
    ev2 p (x + y) φ ψ = ev2 p x φ ψ + ev2 p y φ ψ := by
  simp only [ev2, Pi.add_apply, add_mul, Finset.sum_add_distrib]
theorem ev2_sub (x y : W0 R 4 → ℂ_[p]) (φ ψ : Fin R → ℂ_[p]) :
    ev2 p (x - y) φ ψ = ev2 p x φ ψ - ev2 p y φ ψ := by
  simp only [ev2, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
theorem ev2_smul (t : ℂ_[p]) (x : W0 R 4 → ℂ_[p]) (φ ψ : Fin R → ℂ_[p]) :
    ev2 p (t • x) φ ψ = t * ev2 p x φ ψ := by
  simp only [ev2, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
theorem senCusp_ev2_sum {n : ℕ} (f : Fin n → W0 R 4 → ℂ_[p]) (φ ψ : Fin R → ℂ_[p]) :
    ev2 p (∑ c, f c) φ ψ = ∑ c, ev2 p (f c) φ ψ := by
  simp only [ev2, Finset.sum_apply, Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_comm
theorem ev1_one (φ : Fin R → ℂ_[p]) : ev1 p (truncOne : W0 R 4 → ℂ_[p]) φ = 0 := by
  simp [ev1, truncOne]
theorem ev2_one (φ ψ : Fin R → ℂ_[p]) : ev2 p (truncOne : W0 R 4 → ℂ_[p]) φ ψ = 0 := by
  simp [ev2, truncOne]

theorem ev1_mul (x y : W0 R 4 → ℂ_[p]) (hx : x emptyWord = 1) (hy : y emptyWord = 1) (φ : Fin R → ℂ_[p]) :
    ev1 p (truncMul x y) φ = ev1 p x φ + ev1 p y φ := by
  simp only [ev1, s1, truncMul_apply_one_letter, hx, hy, one_mul, mul_one, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem ev2_mul (x y : W0 R 4 → ℂ_[p]) (hx : x emptyWord = 1) (hy : y emptyWord = 1) (φ ψ : Fin R → ℂ_[p]) :
    ev2 p (truncMul x y) φ ψ = ev2 p x φ ψ + ev2 p y φ ψ + ev1 p x φ * ev1 p y ψ := by
  simp only [ev2, ev1, s2, s1, truncMul_apply_two_letters, hx, hy, one_mul, mul_one, Finset.sum_mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem ev1_low (z : W0 R 4 → ℂ_[p]) (hz : Low p 2 z) (φ : Fin R → ℂ_[p]) : ev1 p z φ = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [hz _ (by simp), zero_mul]
theorem ev2_low (z : W0 R 4 → ℂ_[p]) (hz : Low p 3 z) (φ ψ : Fin R → ℂ_[p]) : ev2 p z φ ψ = 0 :=
  Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [hz _ (by simp), zero_mul]

theorem ev1_lg_and_ev2_lg (y : W0 R 4 → ℂ_[p]) (hy : y emptyWord = 0) (φ ψ : Fin R → ℂ_[p]) :
    ev1 p (lg p y) φ = ev1 p y φ ∧
      ev2 p (lg p y) φ ψ = ev2 p y φ ψ - 1 / 2 * (ev1 p y φ * ev1 p y ψ) := by
  have h1 : Low p 1 y := fun w hw => by
    have : w = emptyWord := Subtype.ext (List.length_eq_zero_iff.1 (by omega))
    rw [this, hy]
  have h2 : Low p 2 (truncMul y y) := fun w hw => truncMul_apply_eq_zero_of_length_lt y y hy 1 h1 w hw
  have h3 : Low p 3 (truncMul y (truncMul y y)) := fun w hw => truncMul_apply_eq_zero_of_length_lt y _ hy 2 h2 w hw
  have h4 : Low p 4 (truncMul y (truncMul y (truncMul y y))) := fun w hw => truncMul_apply_eq_zero_of_length_lt y _ hy 3 h3 w hw
  have h3' : Low p 2 (truncMul y (truncMul y y)) := fun w hw => h3 w (by omega)
  have h4' : Low p 2 (truncMul y (truncMul y (truncMul y y))) := fun w hw => h4 w (by omega)
  have h4'' : Low p 3 (truncMul y (truncMul y (truncMul y y))) := fun w hw => h4 w (by omega)
  have e2 : ev2 p (truncMul y y) φ ψ = ev1 p y φ * ev1 p y ψ := by
    simp only [ev2, ev1, s2, s1, truncMul_apply_two_letters, hy, zero_mul, mul_zero, zero_add, add_zero,
      Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  refine ⟨?_, ?_⟩
  · simp only [lg, ev1_sub, senCusp_ev1_add, senCusp_ev1_smul, ev1_low p _ h2, ev1_low p _ h3',
      ev1_low p _ h4']
    ring
  · simp only [lg, ev2_sub, quadraticEval_add, ev2_smul, e2, ev2_low p _ h3, ev2_low p _ h4'']
    ring

variable {F : Type} [Group F] [TopologicalSpace F] {b : Fin R → (⊤ : Subgroup F)}
  {μ : F → List (Fin R) → ℤ_[p]} (hμ : IsMagnusSeries₂ p b μ)
include hμ

theorem linearEval_magnus_mul (u v : F) (φ : Fin R → ℂ_[p]) :
    ev1 p (mu0 p μ 4 (u * v)) φ = ev1 p (mu0 p μ 4 u) φ + ev1 p (mu0 p μ 4 v) φ := by
  rw [magnusTruncation_mul p hμ]
  exact ev1_mul p _ _ (magnusTruncation_emptyWord p hμ 4 u) (magnusTruncation_emptyWord p hμ 4 v) φ
theorem quadraticEval_magnus_mul (u v : F) (φ ψ : Fin R → ℂ_[p]) :
    ev2 p (mu0 p μ 4 (u * v)) φ ψ = ev2 p (mu0 p μ 4 u) φ ψ + ev2 p (mu0 p μ 4 v) φ ψ +
      ev1 p (mu0 p μ 4 u) φ * ev1 p (mu0 p μ 4 v) ψ := by
  rw [magnusTruncation_mul p hμ]
  exact ev2_mul p _ _ (magnusTruncation_emptyWord p hμ 4 u) (magnusTruncation_emptyWord p hμ 4 v) φ ψ

theorem e1_prod (l : List F) (φ : Fin R → ℂ_[p]) :
    ev1 p (mu0 p μ 4 l.prod) φ = (l.map fun v => ev1 p (mu0 p μ 4 v) φ).sum := by
  induction l with
  | nil => simp [magnusTruncation_one p hμ, ev1_one]
  | cons a l ih => rw [List.prod_cons, linearEval_magnus_mul p hμ, ih, List.map_cons, List.sum_cons]

theorem e2_prod (l : List F) (φ ψ : Fin R → ℂ_[p]) (h : ∀ v ∈ l, ev1 p (mu0 p μ 4 v) φ = 0) :
    ev2 p (mu0 p μ 4 l.prod) φ ψ = (l.map fun v => ev2 p (mu0 p μ 4 v) φ ψ).sum := by
  induction l with
  | nil => simp [magnusTruncation_one p hμ, ev2_one]
  | cons a l ih =>
    rw [List.prod_cons, quadraticEval_magnus_mul p hμ, ih (fun v hv => h v (List.mem_cons_of_mem a hv)),
      h a (by simp), zero_mul, add_zero, List.map_cons, List.sum_cons]

theorem eval_magnus_commutator (a d : F) (φ ψ : Fin R → ℂ_[p]) :
    ev1 p (mu0 p μ 4 (a * d * a⁻¹ * d⁻¹)) φ = 0 ∧
      ev2 p (mu0 p μ 4 (a * d * a⁻¹ * d⁻¹)) φ ψ = ev1 p (mu0 p μ 4 a) φ * ev1 p (mu0 p μ 4 d) ψ -
        ev1 p (mu0 p μ 4 d) φ * ev1 p (mu0 p μ 4 a) ψ := by
  obtain ⟨c, hc⟩ : ∃ c, c = a * d * a⁻¹ * d⁻¹ := ⟨_, rfl⟩
  rw [← hc]
  have h : c * d * a = a * d := by rw [hc]; group
  have hc0 : ∀ χ, ev1 p (mu0 p μ 4 c) χ = 0 := by
    intro χ
    have := congrArg (fun v => ev1 p (mu0 p μ 4 v) χ) h
    simp only [linearEval_magnus_mul p hμ] at this
    linear_combination this
  refine ⟨hc0 φ, ?_⟩
  have := congrArg (fun v => ev2 p (mu0 p μ 4 v) φ ψ) h
  simp only [quadraticEval_magnus_mul p hμ, linearEval_magnus_mul p hμ] at this
  linear_combination this - (ev1 p (mu0 p μ 4 d) ψ + ev1 p (mu0 p μ 4 a) ψ) * hc0 φ

end
end AbsoluteGrothendieck.SenOperatorTraceBound.SenBoundCusps
