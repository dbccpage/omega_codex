import Gln.ArtinConjecture.GaloisFields.LFunctions.WeightFactorization.ExponentialMultiplicitySum
import Gln.ArtinConjecture.GaloisFields.LFunctions.WeightFamilies.TotalWeight
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.WeightFactorizationAssembly
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

section ev
variable {B : Base} (W : TowerWithFamilies B) (i : W.Fam) {h : ℕ}

def ev (f : LineParameters h) (u : ℂ) (t : LineParameters h) : ℂ :=
  exp (-((f.1 : ℂ) * (u + lυ W i u t)) - ∑ k, (f.2.1 k : ℂ) * lz W i t k - (f.2.2 : ℂ) * lα W i t)

theorem ev_add (f g : LineParameters h) (u : ℂ) (t : LineParameters h) : ev W i (f + g) u t = ev W i f u t * ev W i g u t := by
  simp only [ev, ← Complex.exp_add, Prod.fst_add, Prod.snd_add, Pi.add_apply, ofReal_add, add_mul,
    Finset.sum_add_distrib]
  congr 1; ring

theorem ev_zero (u : ℂ) (t : LineParameters h) : ev W i 0 u t = 1 := by simp [ev]

theorem ev_norm (f : LineParameters h) (u : ℂ) (t : LineParameters h) :
    ‖ev W i f u t‖ = Real.exp (-(f.1 * W.ι i) - ∑ k, f.2.1 k * (2 * W.ι i) - f.2.2 * W.ι i) := by
  rw [ev, Complex.norm_exp]; congr 1; simp [lυ, lz, lα, Complex.re_sum]

theorem ev_sum {α : Type} (s : Finset α) (f : α → LineParameters h) (u : ℂ) (t : LineParameters h) :
    ev W i (∑ x ∈ s, f x) u t = ∏ x ∈ s, ev W i (f x) u t := by
  induction s using Finset.induction_on with
  | empty => simp [ev_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ev_add, ih]

theorem ev_nsmul (k : ℕ) (f : LineParameters h) (u : ℂ) (t : LineParameters h) : ev W i (k • f) u t = ev W i f u t ^ k := by
  induction k with
  | zero => simp [ev_zero]
  | succ k ih => rw [succ_nsmul, ev_add, ih, pow_succ]

theorem gm_ev {E : Type} (fr : E → LineParameters h) (μ : E →₀ ℕ) (u : ℂ) (t : LineParameters h) :
    gm (fun e => ev W i (fr e) u t) μ = ev W i (μ.sum fun e k => k • fr e) u t := by
  rw [gm, Finsupp.prod, Finsupp.sum, ev_sum]
  exact Finset.prod_congr rfl fun e _ => (ev_nsmul W i _ _ u t).symm
end ev

abbrev ElementaryTermShape (h : ℕ) := Fin h ⊕ Unit ⊕ Fin h ⊕ Unit ⊕ (Fin h × Fin h)

def rm {h : ℕ} : ElementaryTermShape h → ℝ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => -1
  | .inr (.inr (.inr (.inl _))) => 2
  | .inr (.inr (.inr (.inr _))) => -2

def vc {h : ℕ} : ElementaryTermShape h → Fin h → ℝ
  | .inl k => Pi.single k 1
  | .inr (.inl _) => 0
  | .inr (.inr (.inl k)) => Pi.single k 1
  | .inr (.inr (.inr (.inl _))) => 0
  | .inr (.inr (.inr (.inr x))) => Pi.single x.1 1 + Pi.single x.2 1

def pc {h : ℕ} (big : Prop) : ElementaryTermShape h → Fin 3 → ℂ
  | .inl _ => if big then ![1, 0, 0] else ![0, 2, -1]
  | .inr (.inl _) => ![0, -1, 0]
  | .inr (.inr (.inl _)) => ![1, -1, 0]
  | .inr (.inr (.inr (.inl _))) => ![0, 1, -1 / 2]
  | .inr (.inr (.inr (.inr _))) => ![-1 / 2, 1, -1 / 2]

def fr {B : Base} {h : ℕ} (e : B.P × ElementaryTermShape h × Fin 3) : LineParameters h :=
  (rm e.2.1 * Real.log (nm e.1), fun k => vc e.2.1 k * Real.log (nm e.1), ((e.2.2 : ℕ) : ℝ) * Real.log (nm e.1))

section coef
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) {h : ℕ} (ψ : Fin h → Option B.Form)

def bs (e₂ : ℝ) (z : W.Pt i) (p : B.P) : ElementaryTermShape h → ℂ
  | .inl k => W.φ p * st (off W.S (dt B (ψ k))) (bar p)
  | .inr (.inl _) => WeightExpansionGrouping.ell W c i e₂ z p * W.φ p
  | .inr (.inr (.inl k)) => WeightExpansionGrouping.ell W c i e₂ z p * st (off W.S (dt B (ψ k))) p
  | .inr (.inr (.inr (.inl _))) => W.φ p * W.φ (bar p)
  | .inr (.inr (.inr (.inr x))) => st (off W.S (dt B (ψ x.1))) p * st (off W.S (dt B (ψ x.2))) (bar p)

def ind (s : ℝ) (p : B.P) : ElementaryTermShape h → ℂ
  | .inl _ => 1
  | .inr _ => if (nm p : ℝ) ≤ s then 1 else 0

def cc (e₂ s : ℝ) (z : W.Pt i) (e : B.P × ElementaryTermShape h × Fin 3) : ℂ :=
  ind s e.1 e.2.1 * bs W c i ψ e₂ z e.1 e.2.1 * pc (s < (nm e.1 : ℝ)) e.2.1 e.2.2

def LocalExponent (e₂ s : ℝ) (z : W.Pt i) (u : ℂ) (t : LineParameters h) (p : B.P) : ℂ :=
  W.φ p * az W ψ (lz W i t) (bar p) +
  if (nm p : ℝ) ≤ s then
    (Θφ W i u t p + Θψ W i ψ u t p) * WeightExpansionGrouping.ell W c i e₂ z p -
      (Θφ W i u t p * Θφ W i u t (bar p) + 2 * (Θφ W i u t p * Θψ W i ψ u t (bar p)) +
        Θψ W i ψ u t p * Θψ W i ψ u t (bar p)) / 2 -
      sh W.φ (u + lυ W i u t) p * WeightExpansionGrouping.ell W c i e₂ z p +
      sh W.φ (u + lυ W i u t) p * sh W.φ (u + lυ W i u t) (bar p) / 2
  else 0
end coef


section place
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) {h : ℕ} (ψ : Fin h → Option B.Form)

theorem shift_eq_mul_exp (a : B.P → ℂ) (v : ℂ) (p : B.P) (hn : 1 ≤ nm p) :
    sh a v p = a p * exp (-((Real.log (nm p) : ℝ) : ℂ) * v) := by
  rw [sh, ArtinGaloisProofs.WeightFamilyTotal.cpow_exp _ hn, neg_mul]

theorem shift_conjPlace_eq_mul_exp (a : B.P → ℂ) (v : ℂ) (p : B.P) (hn : 1 ≤ nm p) (hb : nm (bar p) = nm p) :
    sh a v (bar p) = a (bar p) * exp (-((Real.log (nm p) : ℝ) : ℂ) * v) := by
  rw [shift_eq_mul_exp a v (bar p) (hb ▸ hn), hb]

theorem sum_single (k : Fin h) (f : Fin h → ℂ) : ∑ k', (((Pi.single k (1 : ℝ) : Fin h → ℝ) k' : ℝ) : ℂ) * f k' = f k := by
  rw [Finset.sum_eq_single k (fun b _ hb => by rw [Pi.single_eq_of_ne hb]; simp) (by simp)]
  simp

theorem ev_fr (e : B.P × ElementaryTermShape h × Fin 3) (u : ℂ) (t : LineParameters h) :
    ev W i (fr e) u t = exp (-((Real.log (nm e.1) : ℝ) : ℂ) * ((rm e.2.1 : ℂ) * (u + lυ W i u t) +
      ∑ k, (vc e.2.1 k : ℂ) * lz W i t k + ((e.2.2 : ℕ) : ℂ) * lα W i t)) := by
  have hs : ∑ k, ((vc e.2.1 k * Real.log (nm e.1) : ℝ) : ℂ) * lz W i t k =
      ((Real.log (nm e.1) : ℝ) : ℂ) * ∑ k, (vc e.2.1 k : ℂ) * lz W i t k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by push_cast; ring
  simp only [ev, fr]
  rw [hs]
  congr 1
  push_cast
  ring

variable (p : B.P) (u : ℂ) (t : LineParameters h)

theorem ev1 (k : Fin h) (j : Fin 3) : ev W i (fr (p, (Sum.inl k : ElementaryTermShape h), j)) u t =
    exp (-((Real.log (nm p) : ℝ) : ℂ) * lz W i t k) * exp (-((Real.log (nm p) : ℝ) : ℂ) * lα W i t) ^ (j : ℕ) := by
  rw [ev_fr]
  simp only [rm, vc, sum_single, ofReal_zero, zero_mul, zero_add]
  rw [← exp_nat_mul, ← exp_add]; congr 1; ring

theorem ev2 (a : Unit) (j : Fin 3) : ev W i (fr (p, (Sum.inr (Sum.inl a) : ElementaryTermShape h), j)) u t =
    exp (-((Real.log (nm p) : ℝ) : ℂ) * (u + lυ W i u t)) * exp (-((Real.log (nm p) : ℝ) : ℂ) * lα W i t) ^ (j : ℕ) := by
  rw [ev_fr]
  simp only [rm, vc, Pi.zero_apply, ofReal_zero, zero_mul, Finset.sum_const_zero, add_zero, ofReal_one, one_mul]
  rw [← exp_nat_mul, ← exp_add]; congr 1; ring

theorem ev3 (k : Fin h) (j : Fin 3) : ev W i (fr (p, (Sum.inr (Sum.inr (Sum.inl k)) : ElementaryTermShape h), j)) u t =
    exp (-((Real.log (nm p) : ℝ) : ℂ) * (-(u + lυ W i u t))) * exp (-((Real.log (nm p) : ℝ) : ℂ) * lz W i t k) *
      exp (-((Real.log (nm p) : ℝ) : ℂ) * lα W i t) ^ (j : ℕ) := by
  rw [ev_fr]
  simp only [rm, vc, sum_single]
  rw [← exp_nat_mul, ← exp_add, ← exp_add]; congr 1; push_cast; ring

theorem ev4 (a : Unit) (j : Fin 3) : ev W i (fr (p, (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))) : ElementaryTermShape h), j)) u t =
    exp (-((Real.log (nm p) : ℝ) : ℂ) * (u + lυ W i u t)) ^ 2 * exp (-((Real.log (nm p) : ℝ) : ℂ) * lα W i t) ^ (j : ℕ) := by
  rw [ev_fr]
  simp only [rm, vc, Pi.zero_apply, ofReal_zero, zero_mul, Finset.sum_const_zero, add_zero]
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]; congr 1; push_cast; ring

theorem ev5 (k k' : Fin h) (j : Fin 3) : ev W i (fr (p, (Sum.inr (Sum.inr (Sum.inr (Sum.inr (k, k')))) : ElementaryTermShape h), j)) u t =
    exp (-((Real.log (nm p) : ℝ) : ℂ) * (-(u + lυ W i u t))) ^ 2 * exp (-((Real.log (nm p) : ℝ) : ℂ) * lz W i t k) *
      exp (-((Real.log (nm p) : ℝ) : ℂ) * lz W i t k') * exp (-((Real.log (nm p) : ℝ) : ℂ) * lα W i t) ^ (j : ℕ) := by
  rw [ev_fr]
  simp only [rm, vc, Pi.add_apply, ofReal_add, add_mul, Finset.sum_add_distrib, sum_single]
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add]; congr 1; push_cast; ring
end place

end ArtinGaloisProofs.WeightFactorizationAssembly
