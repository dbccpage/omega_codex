import Gln.Functoriality.Statements.CentreFiniteness.Assembly
import Gln.Functoriality.Statements.CentreFiniteness.LieDerivativeCoordinates
import Gln.Functoriality.Statements.CentreFiniteness.LieDerivativeCommutator
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.EnvelopingAlgebraCentre
section
open Polynomial
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.PolynomialCurves
def PolynomialCurveSpace (V : Type) [AddCommGroup V] [Module ℝ V] : Submodule ℝ (ℝ → V) :=
  Submodule.span ℝ {f | ∃ (i : ℕ) (v : V), f = fun t => t ^ i • v}
section
variable {U V W : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
theorem monomial_mem_polynomialCurveSpace (i : ℕ) (v : V) : (fun t : ℝ => t ^ i • v) ∈ PolynomialCurveSpace V := Submodule.subset_span ⟨i, v, rfl⟩
theorem const_mem_Plc (v : V) : (fun t : ℝ => v) ∈ PolynomialCurveSpace V := by simpa using monomial_mem_polynomialCurveSpace 0 v
theorem linearMap_comp_mem_polynomialCurveSpace (l : V →ₗ[ℝ] W) {f : ℝ → V} (h : f ∈ PolynomialCurveSpace V) : (fun t => l (f t)) ∈ PolynomialCurveSpace W := by
  induction h using Submodule.span_induction with
  | mem x hx => obtain ⟨i, v, rfl⟩ := hx; simpa using monomial_mem_polynomialCurveSpace i (l v)
  | zero => simpa using const_mem_Plc (0 : W)
  | add x y _ _ p q => simpa [Pi.add_def] using add_mem p q
  | smul a x _ p => simpa [Pi.smul_def] using Submodule.smul_mem _ a p
theorem bilin_mem_Plc (β : U →ₗ[ℝ] V →ₗ[ℝ] W) {f : ℝ → U} {g : ℝ → V} (h : f ∈ PolynomialCurveSpace U) (k : g ∈ PolynomialCurveSpace V) :
    (fun t => β (f t) (g t)) ∈ PolynomialCurveSpace W := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, v, rfl⟩ := hx
    induction k using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, w, rfl⟩ := hy
      have := monomial_mem_polynomialCurveSpace (j + i) (β v w)
      simpa [pow_add, mul_smul] using this
    | zero => simpa using const_mem_Plc (0 : W)
    | add x y _ _ p q => simpa [Pi.add_def] using add_mem p q
    | smul a x _ p =>
      have := Submodule.smul_mem _ a p
      convert this using 1
      funext t
      simp
  | zero => simpa using const_mem_Plc (0 : W)
  | add x y _ _ p q => simpa [Pi.add_def] using add_mem p q
  | smul a x _ p => simpa [Pi.smul_def] using Submodule.smul_mem _ a p
theorem smul_mem_polynomialCurveSpace {f : ℝ → ℝ} {g : ℝ → V} (h : f ∈ PolynomialCurveSpace ℝ) (k : g ∈ PolynomialCurveSpace V) : (fun t => f t • g t) ∈ PolynomialCurveSpace V :=
  bilin_mem_Plc (LinearMap.lsmul ℝ V) h k
theorem add_mem_Plc {f g : ℝ → V} (h : f ∈ PolynomialCurveSpace V) (k : g ∈ PolynomialCurveSpace V) : (fun t => f t + g t) ∈ PolynomialCurveSpace V := add_mem h k
theorem sub_mem_Plc {f g : ℝ → V} (h : f ∈ PolynomialCurveSpace V) (k : g ∈ PolynomialCurveSpace V) : (fun t => f t - g t) ∈ PolynomialCurveSpace V := sub_mem h k
theorem exists_polynomial_eval_of_mem_Plc {f : ℝ → ℝ} (h : f ∈ PolynomialCurveSpace ℝ) : ∃ p : ℝ[X], ∀ t, f t = p.eval t := by
  induction h using Submodule.span_induction with
  | mem x hx => obtain ⟨i, v, rfl⟩ := hx; exact ⟨X ^ i * C v, fun t => by rw [eval_mul, eval_pow, eval_X, eval_C]; rfl⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ p q => obtain ⟨p, hp⟩ := p; obtain ⟨q, hq⟩ := q; exact ⟨p + q, by simp [hp, hq]⟩
  | smul a x _ p => obtain ⟨p, hp⟩ := p; exact ⟨C a * p, by simp [hp]⟩
theorem polynomialCurve_eq_zero_of_Ioo {f : ℝ → ℝ} (h : f ∈ PolynomialCurveSpace ℝ) {ε : ℝ} (e : 0 < ε) (z : ∀ t ∈ Set.Ioo (-ε) ε, f t = 0) (t : ℝ) : f t = 0 := by
  obtain ⟨p, hp⟩ := exists_polynomial_eval_of_mem_Plc h
  have : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p
    ((Set.Ioo_infinite (by linarith : -ε < ε)).mono fun s hs => by simpa [← hp] using z s hs)
  simp [hp, this]
end
variable {M : Type} [Ring M] [Algebra ℝ M]
theorem mul_mem_polynomialCurveSpace {f g : ℝ → M} (h : f ∈ PolynomialCurveSpace M) (k : g ∈ PolynomialCurveSpace M) : (fun t => f t * g t) ∈ PolynomialCurveSpace M :=
  bilin_mem_Plc (LinearMap.mul ℝ M) h k
theorem pow_mem_Plc {f : ℝ → ℝ} (h : f ∈ PolynomialCurveSpace ℝ) (k : ℕ) : (fun t => f t ^ k) ∈ PolynomialCurveSpace ℝ := by
  induction k with
  | zero => simpa using const_mem_Plc (1 : ℝ)
  | succ k ih => simpa [pow_succ] using mul_mem_polynomialCurveSpace ih h
theorem smul_const_mem_Plc (N : M) : (fun t : ℝ => t • N) ∈ PolynomialCurveSpace M := by simpa using monomial_mem_polynomialCurveSpace 1 N
theorem geo (N : M) (i : ℕ) : ∃ g ∈ PolynomialCurveSpace M, ∀ t : ℝ, t ^ i • N ^ i - ((-1 : ℝ) ^ i) • (1 : M) = (1 + t • N) * g t := by
  induction i with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ i ih =>
    obtain ⟨g, hg, e⟩ := ih
    refine ⟨fun t => t ^ i • N ^ i - g t, sub_mem_Plc (monomial_mem_polynomialCurveSpace _ _) hg, fun t => ?_⟩
    rw [mul_sub, ← e, add_mul, one_mul, smul_mul_smul_comm, ← pow_succ', ← pow_succ', pow_succ (-1 : ℝ)]
    simp
theorem exists_polynomial_resolvent [FiniteDimensional ℝ M] (N : M) (u : IsUnit (1 + N)) :
    ∃ D ∈ PolynomialCurveSpace ℝ, ∃ g ∈ PolynomialCurveSpace M, D 1 ≠ 0 ∧ ∀ t : ℝ, (1 + t • N) * g t = D t • (1 : M) := by
  have hi : IsIntegral ℝ N := Algebra.IsIntegral.isIntegral N
  set p := minpoly ℝ N with hp
  choose g hg e using geo N
  let n := p.natDegree
  have a0 : ∑ i ∈ Finset.range (n + 1), p.coeff i • N ^ i = 0 := by
    rw [← aeval_eq_sum_range]; exact minpoly.aeval ℝ N
  refine ⟨∑ i ∈ Finset.range (n + 1), fun t => t ^ (n - i) • (-(p.coeff i * (-1) ^ i)), sum_mem fun i _ => monomial_mem_polynomialCurveSpace _ _,
    ∑ i ∈ Finset.range (n + 1), fun t => (t ^ (n - i) • p.coeff i) • g i t,
    sum_mem fun i _ => smul_mem_polynomialCurveSpace (monomial_mem_polynomialCurveSpace _ _) (hg i), ?_, fun t => ?_⟩
  · intro h
    have r : p.IsRoot (-1) := by
      rw [IsRoot, eval_eq_sum_range]
      simpa [Finset.sum_apply] using h
    obtain ⟨q, hq⟩ := dvd_iff_isRoot.2 r
    have p0 : p ≠ 0 := minpoly.ne_zero hi
    have q0 : q ≠ 0 := by rintro rfl; simp [p0] at hq
    have aq : aeval N q = 0 := by
      have := minpoly.aeval ℝ N
      rw [← hp, hq, map_mul] at this
      refine (u.mul_right_eq_zero).1 ?_
      simpa [add_comm] using this
    have := natDegree_le_of_dvd (minpoly.dvd ℝ N aq) q0
    rw [← hp, hq, natDegree_mul (X_sub_C_ne_zero _) q0, natDegree_X_sub_C] at this
    omega
  · have : (0 : M) = ∑ i ∈ Finset.range (n + 1), t ^ n • p.coeff i • N ^ i := by
      rw [← Finset.smul_sum, a0, smul_zero]
    rw [Finset.sum_apply, Finset.sum_apply, Finset.mul_sum, Finset.sum_smul, ← sub_eq_zero, ← Finset.sum_sub_distrib, this]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hn : t ^ n = t ^ (n - i) * t ^ i := by
      rw [← pow_add]; congr 1; have := Finset.mem_range.1 hi; omega
    rw [mul_smul_comm, ← e, hn]
    simp only [smul_eq_mul, smul_sub, smul_smul]
    module
end AutomorphicRepComparison.PolynomialCurves
end
end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepComparison.PolynomialCurves
open AutomorphicRepComparison.Z.M Filter Topology
variable {M B : Type} [NormedRing M] [NormedAlgebra ℝ M] [FiniteDimensional ℝ M] [Ring B] [Algebra ℂ B]
  (L : M →ₗ[ℝ] B)
def Lcj (x : M) (Y : M) : B := L (x * Y * Ring.inverse x)
theorem wordOperator_single {ι : Type} (f : ι → B) (w : List ι) (c : ℂ) : opE f (Finsupp.single w c) = c • (w.map f).prod := by
  simp [opE]
theorem hcg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E} {a b : E} {t : ℝ} (h : HasDerivAt f a t)
    (e : g = f) (k : b = a) : HasDerivAt g b t := by rw [e, k]; exact h
theorem inv_der (N : M) (t : ℝ) (u : IsUnit (1 + t • N)) (Y : M) :
    HasDerivAt (fun s : ℝ => (1 + s • N) * Y * Ring.inverse (1 + s • N))
      (N * Ring.inverse (1 + t • N) * ((1 + t • N) * Y * Ring.inverse (1 + t • N)) -
        ((1 + t • N) * Y * Ring.inverse (1 + t • N)) * (N * Ring.inverse (1 + t • N))) t := by
  have : CompleteSpace M := FiniteDimensional.complete ℝ M
  have h1 : HasDerivAt (fun s : ℝ => 1 + s • N) N t := by
    simpa using ((hasDerivAt_id t).smul_const N).const_add 1
  have h2 := (hasFDerivAt_ringInverse (𝕜 := ℝ) u.unit).comp_hasDerivAt_of_eq t h1 u.unit_spec
  have h3 := (h1.mul_const Y).mul h2
  have e : (↑u.unit⁻¹ : M) = Ring.inverse (1 + t • N) := by
    rw [← Ring.inverse_unit, u.unit_spec]
  refine hcg h3 rfl ?_
  have k := Ring.inverse_mul_cancel _ u
  simp only [neg_apply, ContinuousLinearMap.mulLeftRight_apply, e, Function.comp]
  generalize Ring.inverse (1 + t • N) = y at *
  generalize (1 + t • N) = x at *
  have : N * y * (x * Y * y) = N * (y * x) * Y * y := by noncomm_ring
  rw [this, k]; noncomm_ring
theorem weak_mul {Z : ℝ → M} {Z' : M} {γ : ℝ → B} {γ' : B} {t : ℝ} (hZ : HasDerivAt Z Z' t)
    (hγ : ∀ l : B →ₗ[ℝ] ℝ, HasDerivAt (fun s => l (γ s)) (l γ') t) (l : B →ₗ[ℝ] ℝ) :
    HasDerivAt (fun s => l (L (Z s) * γ s)) (l (L Z' * γ t + L (Z t) * γ')) t := by
  let bs := Module.finBasis ℝ M
  have ex : ∀ (Y : M) (b : B), l (L Y * b) = ∑ i, bs.coord i Y * l (L (bs i) * b) := fun Y b => by
    conv_lhs => rw [← bs.sum_repr Y]
    rw [map_sum, Finset.sum_mul, map_sum]
    simp
  have := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (((bs.coord i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hZ).mul
      (hγ (l ∘ₗ LinearMap.mulLeft ℝ (L (bs i)))))
  refine hcg this ?_ ?_
  · funext s; rw [ex]; rfl
  · rw [map_add, ex, ex, ← Finset.sum_add_distrib]; rfl
theorem op_der (br : ∀ Y Y', L Y * L Y' - L Y' * L Y = L (Y * Y' - Y' * Y)) (N : M) (t : ℝ) (u : IsUnit (1 + t • N))
    (z : List M →₀ ℂ) : ∀ l : B →ₗ[ℝ] ℝ, HasDerivAt (fun s : ℝ => l (opE (Lcj L (1 + s • N)) z))
      (l (L (N * Ring.inverse (1 + t • N)) * opE (Lcj L (1 + t • N)) z -
        opE (Lcj L (1 + t • N)) z * L (N * Ring.inverse (1 + t • N)))) t := by
  induction z using Finsupp.induction_linear with
  | zero => intro l; simpa using hasDerivAt_const t (0 : ℝ)
  | add f g p q =>
    intro l
    refine hcg ((p l).add (q l)) ?_ ?_
    · funext s; simp
    · rw [← map_add, map_add (opE _)]; congr 1; noncomm_ring
  | single w c =>
    simp only [wordOperator_single]
    induction w with
    | nil => intro l; simpa using hasDerivAt_const t (l (c • (1 : B)))
    | cons Y w ih =>
      intro l
      have := weak_mul L (inv_der N t u Y) ih l
      refine hcg this ?_ ?_
      · funext s; simp [Lcj]
      · rw [← br]
        simp only [List.map_cons, List.prod_cons, ← mul_smul_comm]
        congr 1
        change _ = (_ * Lcj L (1 + t • N) Y - Lcj L (1 + t • N) Y * _) * _ + Lcj L (1 + t • N) Y * _
        generalize c • (List.map (Lcj L (1 + t • N)) w).prod = P
        generalize Lcj L (1 + t • N) Y = Q
        generalize L (N * Ring.inverse (1 + t • N)) = R
        noncomm_ring
theorem op_pol (N : M) (D : ℝ → ℝ) (g : ℝ → M) (hD : D ∈ PolynomialCurveSpace ℝ) (hg : g ∈ PolynomialCurveSpace M)
    (e : ∀ t : ℝ, (1 + t • N) * g t = D t • (1 : M)) (z : List M →₀ ℂ) :
    ∃ k, ∃ P ∈ PolynomialCurveSpace B, ∀ t : ℝ, IsUnit (1 + t • N) → D t ^ k • opE (Lcj L (1 + t • N)) z = P t := by
  induction z using Finsupp.induction_linear with
  | zero => exact ⟨0, 0, zero_mem _, by simp⟩
  | add f g p q =>
    obtain ⟨k, P, hP, p⟩ := p
    obtain ⟨m, Q, hQ, q⟩ := q
    refine ⟨k + m, _, add_mem_Plc (smul_mem_polynomialCurveSpace (pow_mem_Plc hD m) hP) (smul_mem_polynomialCurveSpace (pow_mem_Plc hD k) hQ), fun t u => ?_⟩
    rw [← p t u, ← q t u, map_add, pow_add]; module
  | single w c =>
    simp only [wordOperator_single]
    induction w with
    | nil => exact ⟨0, _, const_mem_Plc (c • 1), by simp⟩
    | cons Y w ih =>
      obtain ⟨k, P, hP, p⟩ := ih
      refine ⟨k + 1, _, mul_mem_polynomialCurveSpace (linearMap_comp_mem_polynomialCurveSpace L (mul_mem_polynomialCurveSpace (mul_mem_polynomialCurveSpace (add_mem_Plc (const_mem_Plc 1) (smul_const_mem_Plc N)) (const_mem_Plc Y)) hg)) hP, fun t u => ?_⟩
      have : g t = D t • Ring.inverse (1 + t • N) := by
        have := congrArg (Ring.inverse (1 + t • N) * ·) (e t)
        simpa [← mul_assoc, Ring.inverse_mul_cancel _ u] using this
      rw [← p t u, this, List.map_cons, List.prod_cons, ← mul_smul_comm, mul_smul_comm (D t), map_smul, smul_mul_smul_comm,
        pow_succ', Lcj]
variable (ρ : Mˣ →* B)
theorem mul_wordOperator_conj (cj : ∀ h Y, ρ h * L Y = L (h.val * Y * h⁻¹.val) * ρ h) (h : Mˣ) (z : List M →₀ ℂ) :
    ρ h * opE L z = opE (Lcj L h.val) z * ρ h := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g p q => simp [mul_add, add_mul, p, q]
  | single w c =>
    simp only [wordOperator_single, mul_smul_comm, smul_mul_assoc]
    congr 1
    induction w with
    | nil => simp
    | cons Y w ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← mul_assoc, cj, mul_assoc, ih, Lcj,
        Ring.inverse_unit, mul_assoc (L _)]
theorem sep {b : B} (h : ∀ l : B →ₗ[ℝ] ℝ, l b = 0) : b = 0 := (Module.forall_dual_apply_eq_zero_iff ℝ b).1 h
theorem near (N : M) : ∀ᶠ t : ℝ in 𝓝 0, IsUnit (1 + t • N) := by
  have : CompleteSpace M := FiniteDimensional.complete ℝ M
  have : Continuous fun t : ℝ => 1 + t • N := by fun_prop
  exact (Units.isOpen.preimage this).mem_nhds (by simp)
theorem main (br : ∀ Y Y', L Y * L Y' - L Y' * L Y = L (Y * Y' - Y' * Y))
    (cj : ∀ h Y, ρ h * L Y = L (h.val * Y * h⁻¹.val) * ρ h) (z : List M →₀ ℂ) :
    (∀ h, ρ h * opE L z = opE L z * ρ h) ↔ ∀ X, opE L z * L X = L X * opE L z := by
  have cn : ∀ (h : Mˣ) (a b : B), a * ρ h = b * ρ h → a = b := fun h a b e => (Group.isUnit h).map ρ |>.mul_right_cancel e
  have o1 : Lcj L (1 + (0 : ℝ) • (0 : M)) = L := by funext Y; simp [Lcj]
  have o2 : ∀ N : M, Lcj L (1 + (0 : ℝ) • N) = L := fun N => by funext Y; simp [Lcj]
  constructor
  · intro c N
    refine (sub_eq_zero.1 (sep fun l => ?_)).symm
    have d := op_der L br N 0 (by simp) z l
    have k : HasDerivAt (fun s : ℝ => l (opE (Lcj L (1 + s • N)) z)) 0 0 := by
      refine (hasDerivAt_const (0 : ℝ) (l (opE L z))).congr_of_eventuallyEq ((near N).mono fun s u => ?_)
      have := mul_wordOperator_conj L ρ cj u.unit z
      rw [c, u.unit_spec] at this
      simp only [← cn _ _ _ this]
    have := d.unique k
    rw [o2] at this
    simpa using this
  · intro c h
    obtain ⟨N, hN⟩ : ∃ N : M, h.val = 1 + N := ⟨h.val - 1, by simp⟩
    obtain ⟨D, hD, g, hg, d1, e⟩ := exists_polynomial_resolvent N (hN ▸ h.isUnit)
    obtain ⟨k, P, hP, p⟩ := op_pol L N D g hD hg e z
    obtain ⟨ε, e0, hε⟩ := Metric.eventually_nhds_iff_ball.1 (near N)
    rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hε
    have u1 : IsUnit (1 + (1 : ℝ) • N) := by rw [one_smul, ← hN]; exact h.isUnit
    rw [mul_wordOperator_conj L ρ cj]
    congr 1
    refine sub_eq_zero.1 (sep fun l => ?_)
    have dz : ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt (fun s : ℝ => l (opE (Lcj L (1 + s • N)) z)) 0 t := fun t ht => by
      have u := hε t ht
      refine hcg (op_der L br N t u z l) rfl ?_
      obtain ⟨x, hx⟩ := u
      rw [← hx]
      generalize N * Ring.inverse x.val = X
      have a := cj x (x⁻¹.val * X * x.val)
      have a' : x.val * (x⁻¹.val * X * x.val) * x⁻¹.val = X := by simp [mul_assoc]
      rw [a'] at a
      have b := mul_wordOperator_conj L ρ cj x z
      have : L X * opE (Lcj L x.val) z = opE (Lcj L x.val) z * L X := by
        refine cn x _ _ ?_
        rw [mul_assoc, ← b, ← mul_assoc, ← a, mul_assoc, ← c, ← mul_assoc, b, mul_assoc, a, mul_assoc]
      rw [this, sub_self, map_zero]
    have cs : ∀ t ∈ Set.Ioo (-ε) ε, l (opE (Lcj L (1 + t • N)) z) = l (opE L z) := fun t ht => by
      have := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun s hs => (dz s hs).differentiableAt.differentiableWithinAt) (fun s hs => (dz s hs).deriv) ht
        (show (0 : ℝ) ∈ Set.Ioo (-ε) ε from ⟨by linarith, e0⟩)
      rw [o2] at this
      exact this
    have := polynomialCurve_eq_zero_of_Ioo (linearMap_comp_mem_polynomialCurveSpace l (sub_mem_Plc hP (smul_mem_polynomialCurveSpace (pow_mem_Plc hD k) (const_mem_Plc (opE L z))))) e0
      (fun t ht => by rw [← p t (hε t ht), map_sub, map_smul, map_smul, cs t ht, sub_self]) 1
    rw [← p 1 u1, ← smul_sub, map_smul, smul_eq_mul, one_smul, ← hN] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ d1)
end AutomorphicRepComparison.PolynomialCurves
end
end
section
open NumberField
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.PolynomialCurves
open AutomorphicRepComparison.Z.M
set_option backward.isDefEq.respectTransparency false in
open scoped Matrix.Norms.Operator in
theorem wordOperator_group_commute_iff_lie_commute {A B : Type} [NormedCommRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] {n : ℕ} [Ring B] [Algebra ℂ B]
    (L : Matrix (Fin n) (Fin n) A →ₗ[ℝ] B) (ρ : GL (Fin n) A →* B)
    (br : ∀ Y Y', L Y * L Y' - L Y' * L Y = L (Y * Y' - Y' * Y))
    (cj : ∀ h Y, ρ h * L Y = L (h.val * Y * h⁻¹.val) * ρ h) (z : List (Matrix (Fin n) (Fin n) A) →₀ ℂ) :
    (∀ h, ρ h * opE L z = opE L z * ρ h) ↔ ∀ X, opE L z * L X = L X * opE L z :=
  main (M := Matrix (Fin n) (Fin n) A) L ρ br cj z
end AutomorphicRepComparison.PolynomialCurves
open AutomorphicRepComparison.Z AutomorphicRepComparison.Z.M AutomorphicRepresentation in
theorem AutomorphicRepComparison.centralIff : AutomorphicRepresentation.CentralIff := by
  intro F _ _ n z
  obtain ⟨L, ρ, hL, hρ, lb, cj, ts⟩ := zL1 zL0 F n
  have l2 := zL2 zL0 F n
  have br : ∀ Y Y', L Y * L Y' - L Y' * L Y = L (Y * Y' - Y' * Y) := fun Y Y' => LinearMap.ext fun f => Subtype.ext (by
    rw [hL, ← l2 f.1 Y Y' f.2, ← hL Y', ← hL Y f, ← hL, ← hL]; rfl)
  have ov : ∀ z f, (opE L z f).1 = op z f.1 := fun z f => op_val _ L D hL z f
  have ce : Central z ↔ ∀ h, ρ h * opE L z = opE L z * ρ h := by
    constructor
    · intro c h
      refine LinearMap.ext fun f => Subtype.ext ?_
      rw [Module.End.mul_apply, Module.End.mul_apply, hρ, ov, ov, hρ, c h _ f.2]
    · intro c h ψ s
      have := congrArg (fun b : SmoothFunctionEnd₂ F n => (b ⟨ψ, s⟩).1) (c h)
      simp only [Module.End.mul_apply, hρ, ov] at this
      exact this.symm
  refine ce.trans ((AutomorphicRepComparison.PolynomialCurves.wordOperator_group_commute_iff_lie_commute (B := SmoothFunctionEnd₂ F n) L ρ br cj z).trans ?_)
  constructor
  · intro c X ψ s
    have := congrArg (fun b : SmoothFunctionEnd₂ F n => (b ⟨ψ, s⟩).1) (c X)
    simp only [Module.End.mul_apply, hL, ov] at this
    exact this
  · intro c X
    refine LinearMap.ext fun f => Subtype.ext ?_
    rw [Module.End.mul_apply, Module.End.mul_apply, hL, ov, ov, hL, c X _ f.2]
end
end
