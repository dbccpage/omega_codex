import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# AlephExternal.Sciences.Physics.Quantum.Gauge.GaugeFiveSphereObstructions

Moved verbatim from `fm/lean/Sciences/Physics/Quantum/Gauge/GaugeFiveSphereObstructions.lean` (pin `abc966fa`) when the
`fm/lean/Sciences` folder was eliminated (no shims). Route: aleph-external-substantive-mathlib.
AuthorityEffect: None. Original sha256: 2fae618db98de632738baa11275ac25efedb7297a6988806075b9e6a697de0af
-/

/-!
Obstructions to the five-sphere mass derivation, PDF pp. 126-135.
The wedge calculation uses actual Mathlib exterior powers. Its application
to smooth forms on a closed manifold still imports the Leibniz rule and
Stokes theorem explicitly. The skew-operator statement imports the
geometric formal-adjoint identity and does not construct the curl domain.
The zeta and coefficient checks use Mathlib's actual functions. The small
twisted cellular complex is explicit; identifying it with a chosen Hopf
link coefficient system and identifying its basis ratio with Reidemeister
torsion remain written topological imports. No particle-mass theorem is claimed.
-/

noncomputable section
namespace GaugeFiveSphereObstructions

theorem two_three_wedge_commute {M : Type*} [AddCommGroup M] [Module ℝ M]
    (c : ⋀[ℝ]^2 M) (q : ⋀[ℝ]^3 M) :
    (c : ExteriorAlgebra ℝ M) * q = q * c := by
  rcases c with ⟨c, hc⟩
  rcases q with ⟨q, hq⟩
  change c * q = q * c
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree] at hc hq
  have hgen (a : Fin 2 → M) :
      ExteriorAlgebra.ιMulti ℝ 2 a * q = q * ExteriorAlgebra.ιMulti ℝ 2 a := by
    induction hq using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v, rfl⟩ := hy
      have heven : (-1 : ℤˣ) ^ (3 * 2) = 1 := by decide
      simpa only [heven, one_smul] using
        ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm ℝ a v
    | zero => simp
    | add x y hx hy ihx ihy => simp only [mul_add, add_mul, ihx, ihy]
    | smul r x hx ih => simp only [mul_smul_comm, smul_mul_assoc, ih]
  induction hc using Submodule.span_induction with
  | mem x hx => obtain ⟨a, rfl⟩ := hx; exact hgen a
  | zero => simp
  | add x y hx hy ihx ihy => simp only [mul_add, add_mul, ihx, ihy]
  | smul r x hx ih => simp only [mul_smul_comm, smul_mul_assoc, ih]

theorem even_square_leibniz {M : Type*} [AddCommGroup M] [Module ℝ M]
    (c : ⋀[ℝ]^2 M) (dc : ⋀[ℝ]^3 M)
    (D : ExteriorAlgebra ℝ M → ExteriorAlgebra ℝ M)
    (hleibniz : D ((c : ExteriorAlgebra ℝ M) * c) = dc * c + c * dc) :
    D ((c : ExteriorAlgebra ℝ M) * c) = 2 • ((c : ExteriorAlgebra ℝ M) * dc) := by
  rw [hleibniz, ← two_three_wedge_commute c dc, two_smul]

theorem even_action_zero_of_leibniz_stokes
    {M : Type*} [AddCommGroup M] [Module ℝ M]
    (c : ⋀[ℝ]^2 M) (dc : ⋀[ℝ]^3 M)
    (D : ExteriorAlgebra ℝ M → ExteriorAlgebra ℝ M)
    (integral : ExteriorAlgebra ℝ M →ₗ[ℝ] ℝ)
    (hleibniz : D ((c : ExteriorAlgebra ℝ M) * c) = dc * c + c * dc)
    (hstokes : integral (D ((c : ExteriorAlgebra ℝ M) * c)) = 0) :
    integral ((c : ExteriorAlgebra ℝ M) * dc) = 0 := by
  rw [even_square_leibniz c dc D hleibniz, map_nsmul] at hstokes
  simpa using hstokes

theorem skew_inner_self_zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (B : V →ₗ[ℝ] V)
    (hskew : ∀ x y, inner ℝ (B x) y = -inner ℝ x (B y)) (x : V) :
    inner ℝ x (B x) = 0 := by
  have h := hskew x x
  have hc := real_inner_comm (B x) x
  linarith

theorem skew_real_eigenvalue_zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (B : V →ₗ[ℝ] V)
    (hskew : ∀ x y, inner ℝ (B x) y = -inner ℝ x (B y))
    (x : V) (hx : x ≠ 0) (lam : ℝ) (heig : B x = lam • x) : lam = 0 := by
  have h := skew_inner_self_zero B hskew x
  rw [heig, inner_smul_right] at h
  exact (mul_eq_zero.mp h).resolve_right (ne_of_gt (real_inner_self_pos.mpr hx))

theorem transitive_invariant_nonempty_eq_univ
    {G X : Type*} [Group G] [MulAction G X] [MulAction.IsPretransitive G X]
    (s : Set X) (hne : s.Nonempty) (hinv : ∀ (g : G) (x : X), x ∈ s → g • x ∈ s) :
    s = Set.univ := by
  apply Set.eq_univ_iff_forall.mpr
  intro y
  obtain ⟨x, hx⟩ := hne
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x y
  simpa [hg] using hinv g x hx

def fiveSphereZeta (s : ℂ) : ℂ :=
  (riemannZeta (s - 4) - 5 * riemannZeta (s - 2) + 4 * riemannZeta s) / 2

theorem fiveSphereZeta_derivative :
    HasDerivAt fiveSphereZeta
      ((deriv riemannZeta (-4) - 5 * deriv riemannZeta (-2) + 4 * deriv riemannZeta 0) / 2) 0 := by
  have shift (a : ℂ) (ha : (0 : ℂ) - a ≠ 1) :
      HasDerivAt (fun s : ℂ => riemannZeta (s - a)) (deriv riemannZeta (-a)) 0 := by
    have h := (differentiableAt_riemannZeta ha).hasDerivAt.comp 0
      ((hasDerivAt_id (0 : ℂ)).sub_const a)
    simpa [Function.comp_def] using h
  exact (((shift 4 (by norm_num)).sub ((shift 2 (by norm_num)).const_mul 5)).add
    ((differentiableAt_riemannZeta (by norm_num : (0 : ℂ) ≠ 1)).hasDerivAt.const_mul 4)).div_const 2

theorem fiveSphereZeta_derivative_log_term :
    deriv fiveSphereZeta 0 =
      (deriv riemannZeta (-4) - 5 * deriv riemannZeta (-2)) / 2 -
        Complex.log (2 * (Real.pi : ℂ)) := by
  rw [fiveSphereZeta_derivative.deriv, deriv_riemannZeta_zero]
  ring

theorem fiveSphereZeta_derivative_not_truncated :
    deriv fiveSphereZeta 0 ≠ (deriv riemannZeta (-4) - 5 * deriv riemannZeta (-2)) / 2 := by
  have hlog : Complex.log (2 * (Real.pi : ℂ)) ≠ 0 := by
    have h : (Real.log (2 * Real.pi) : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt (Real.log_pos (by linarith [Real.pi_gt_three]))
    simpa only [Complex.ofReal_log (by positivity : 0 ≤ 2 * Real.pi),
      Complex.ofReal_mul, Complex.ofReal_ofNat] using h
  rw [fiveSphereZeta_derivative_log_term]
  intro h
  exact hlog (sub_eq_self.mp h)

theorem zeta_three_re_le_zeta_two : (riemannZeta 3).re ≤ Real.pi ^ 2 / 6 := by
  have hs : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hz : riemannZeta 3 = (((∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 3) : ℝ) : ℂ) := by
    rw [show (3 : ℂ) = (3 : ℕ) by norm_num,
      zeta_nat_eq_tsum_of_gt_one (by norm_num), Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    simp
  have hr := congrArg Complex.re hz
  simp only [Complex.ofReal_re] at hr
  rw [hr, ← hasSum_zeta_two.tsum_eq]
  apply Summable.tsum_le_tsum _ hs hasSum_zeta_two.summable
  intro n
  rcases n with _ | n
  · norm_num
  · have hn : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    apply one_div_le_one_div_of_le (by positivity)
    calc
      (((n + 1 : ℕ) : ℝ)) ^ 2 ≤ (((n + 1 : ℕ) : ℝ)) ^ 2 * (n + 1 : ℕ) :=
        le_mul_of_one_le_right (sq_nonneg _) hn
      _ = _ := by ring

theorem five_helicity_product (u : ℝ) :
    ((1 / (8 * Real.pi ^ 3)) * Real.exp u) * (8 * Real.pi ^ 3 * Real.sqrt 3) * 6 =
      Real.exp u * Real.sqrt 3 * 6 := by
  field_simp

theorem five_helicity_assembly_ne (u : ℝ) :
    ((1 / (8 * Real.pi ^ 3)) * Real.exp u) * (8 * Real.pi ^ 3 * Real.sqrt 3) * 6 ≠
      Real.exp u * Real.sqrt 3 * (2 + (riemannZeta 3).re / (4 * Real.pi ^ 2)) := by
  rw [five_helicity_product]
  have hpos : 0 < Real.exp u * Real.sqrt 3 := mul_pos (Real.exp_pos u) (Real.sqrt_pos.2 (by norm_num))
  have hbound := zeta_three_re_le_zeta_two
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  intro h
  have hcancel := (mul_left_cancel₀ (ne_of_gt hpos)) h
  have hz : (riemannZeta 3).re = 16 * Real.pi ^ 2 := by
    have hd : (riemannZeta 3).re / (4 * Real.pi ^ 2) = 4 := by linarith
    exact (div_eq_iff (by positivity)).mp hd |>.trans (by ring)
  nlinarith

theorem printed_hopf_rational_is_zero :
    (((-1 : ℝ) * (-1) - 1) / ((-1 - 1) * (-1 - 1))) = 0 ∧
      ((-1 : ℝ) - 1) * (-1 - 1) ≠ 0 := by norm_num

def hopfBoundaryOne : (Fin 2 → ℝ) →ₗ[ℝ] ℝ where
  toFun x := -2 * x 0 - 2 * x 1
  map_add' x y := by simp; ring
  map_smul' r x := by simp; ring

def hopfBoundaryTwo : ℝ →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun x := ![2 * x, -2 * x]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring

theorem hopf_boundaries_compose_zero : hopfBoundaryOne.comp hopfBoundaryTwo = 0 := by
  apply LinearMap.ext
  intro x
  simp [hopfBoundaryOne, hopfBoundaryTwo]

theorem hopf_boundary_two_injective : Function.Injective hopfBoundaryTwo := by
  intro x y h
  have h0 := congrFun h 0
  simp [hopfBoundaryTwo] at h0
  linarith

theorem hopf_boundary_one_surjective : Function.Surjective hopfBoundaryOne := by
  intro x
  refine ⟨![-x / 2, 0], ?_⟩
  simp [hopfBoundaryOne]
  ring

theorem hopf_complex_exact : LinearMap.range hopfBoundaryTwo = LinearMap.ker hopfBoundaryOne := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    simp [LinearMap.mem_ker, hopfBoundaryOne, hopfBoundaryTwo]
  · intro hx
    have h : -2 * x 0 - 2 * x 1 = 0 := hx
    refine ⟨x 0 / 2, ?_⟩
    ext i
    fin_cases i <;> simp [hopfBoundaryTwo] <;> linarith

theorem hopf_based_torsion_ratio :
    Matrix.det (!![(2 : ℝ), 1; -2, 0]) / (-2) = -1 := by
  norm_num [Matrix.det_fin_two]

theorem component_ratio_not_normalized_fraction :
    (4 / 6 : ℝ) ≠ 4 / (4 + 6) := by norm_num

/-- The rounded printed bottom-quark prediction lies below the lower edge
of the supplied 2024 PDG 90-percent interval. Scheme identification remains
an independent physical obligation. -/
theorem printed_bottom_below_reported_interval (m : ℝ)
    (hround : |m - (208611 / 50 : ℝ)| ≤ 1 / 200) : m < 4183 - 7 := by
  have hhi := (abs_le.mp hround).2
  linarith

end GaugeFiveSphereObstructions

#print axioms GaugeFiveSphereObstructions.two_three_wedge_commute
#print axioms GaugeFiveSphereObstructions.even_square_leibniz
#print axioms GaugeFiveSphereObstructions.even_action_zero_of_leibniz_stokes
#print axioms GaugeFiveSphereObstructions.skew_inner_self_zero
#print axioms GaugeFiveSphereObstructions.skew_real_eigenvalue_zero
#print axioms GaugeFiveSphereObstructions.transitive_invariant_nonempty_eq_univ
#print axioms GaugeFiveSphereObstructions.fiveSphereZeta_derivative
#print axioms GaugeFiveSphereObstructions.fiveSphereZeta_derivative_log_term
#print axioms GaugeFiveSphereObstructions.fiveSphereZeta_derivative_not_truncated
#print axioms GaugeFiveSphereObstructions.zeta_three_re_le_zeta_two
#print axioms GaugeFiveSphereObstructions.five_helicity_product
#print axioms GaugeFiveSphereObstructions.five_helicity_assembly_ne
#print axioms GaugeFiveSphereObstructions.printed_hopf_rational_is_zero
#print axioms GaugeFiveSphereObstructions.hopf_boundaries_compose_zero
#print axioms GaugeFiveSphereObstructions.hopf_boundary_two_injective
#print axioms GaugeFiveSphereObstructions.hopf_boundary_one_surjective
#print axioms GaugeFiveSphereObstructions.hopf_complex_exact
#print axioms GaugeFiveSphereObstructions.hopf_based_torsion_ratio
#print axioms GaugeFiveSphereObstructions.component_ratio_not_normalized_fraction
#print axioms GaugeFiveSphereObstructions.printed_bottom_below_reported_interval
