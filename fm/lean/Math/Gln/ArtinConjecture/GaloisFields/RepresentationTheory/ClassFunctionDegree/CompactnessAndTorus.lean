import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
import Gln.Functoriality.SmallRank.Topology.EuclideanSpace.InvarianceOfDomain
import Mathlib.Analysis.Matrix.Spectrum
set_option autoImplicit false
open MeasureTheory Complex Filter Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Grp
open ArtinGalois.AW

theorem balance : ArtinGalois.BalanceStatements.Balance := by
  intro I _ _ M m₀ m hM hm₀ hc hs
  set C : Set (I → ℝ) := Set.univ.pi fun _ => Set.Icc (-M) 0 with hC
  let e := Fintype.equivFin I
  let φ : (Fin (Fintype.card I) → ℝ) → I → ℝ := fun y t => (y (e t) - 1) * (M / 2)
  let f : (I → ℝ) → I → ℝ := fun x t => max (-M) (min 0 (x t + (m₀ - m x t)))
  let h : (Fin (Fintype.card I) → ℝ) → Fin (Fintype.card I) → ℝ := fun y i =>
    2 / M * f (φ y) (e.symm i) + 1
  have hφ : ∀ y, ‖y‖ ≤ 1 → φ y ∈ C := fun y hy t _ => by
    have h1 := abs_le.1 ((Real.norm_eq_abs _).ge.trans ((norm_le_pi_norm y (e t)).trans hy))
    constructor <;> simp only [φ] <;> nlinarith [h1.1, h1.2]
  have hcont : ContinuousOn h (Metric.closedBall 0 1) := by
    have hφc : Continuous φ := by fun_prop
    have hmc : ContinuousOn (fun y => m (φ y)) (Metric.closedBall 0 1) :=
      hc.comp hφc.continuousOn fun y hy => hφ y (mem_closedBall_zero_iff.1 hy)
    refine continuousOn_pi.2 fun i => ?_
    have h2 := continuousOn_pi.1 hmc (e.symm i)
    have h3 : Continuous fun y => φ y (e.symm i) := by fun_prop
    simp only [h, f]
    have hcl : Continuous fun s : ℝ => max (-M) (min 0 s) := by fun_prop
    exact (continuousOn_const.mul (hcl.comp_continuousOn
      (h3.continuousOn.add (continuousOn_const.sub h2)))).add continuousOn_const
  have hball : ∀ y, ‖y‖ ≤ 1 → ‖h y‖ ≤ 1 := fun y _ => by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    rw [Real.norm_eq_abs, abs_le]
    have l1 : -M ≤ f (φ y) (e.symm i) := le_max_left _ _
    have l2 : f (φ y) (e.symm i) ≤ 0 := max_le (by linarith) (min_le_left _ _)
    have h2 : 0 ≤ 2 / M := by positivity
    have h3 : 2 / M * M = 2 := by field_simp
    simp only [h]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left l1 h2, mul_le_mul_of_nonneg_left l2 h2]
  obtain ⟨y, hy, hfix⟩ := UniformisedCohomology.BrouwerFixedPoint.brouwer_cube h hcont hball
  refine ⟨φ y, hφ y hy, ?_⟩
  have hx : ∀ t, f (φ y) t = φ y t := fun t => by
    have h1 := congrFun hfix (e t)
    simp only [h, Equiv.symm_apply_apply] at h1
    have h2 : φ y t = (y (e t) - 1) * (M / 2) := rfl
    rw [h2, ← h1]
    field_simp
    ring
  have hb : ∀ t, -M ≤ φ y t ∧ φ y t ≤ 0 := fun t => hφ y hy t (Set.mem_univ t)
  refine ⟨?_, fun t ht => ?_⟩
  · obtain ⟨t, ht⟩ : ∃ t, m (φ y) t < m₀ := by
      by_contra hne
      push Not at hne
      have h1 := hs (φ y) (hφ y hy)
      have h2 : (Fintype.card I : ℝ) * m₀ ≤ ∑ t, m (φ y) t := by
        simpa using Finset.sum_le_sum (s := Finset.univ) fun t _ => hne t
      have h3 : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
      nlinarith
    refine ⟨t, le_antisymm (hb t).2 ?_⟩
    by_contra hlt
    push Not at hlt
    have h1 := hx t
    have h2 : φ y t < min 0 (φ y t + (m₀ - m (φ y) t)) := lt_min hlt (by linarith)
    have h4 : φ y t < f (φ y) t := h2.trans_le (le_max_right _ _)
    linarith
  · by_contra hgt
    push Not at hgt
    have h1 := hx t
    have h2 : -M < φ y t := lt_of_le_of_ne (hb t).1 (Ne.symm ht)
    have h4 : f (φ y) t < φ y t := max_lt h2 ((min_le_right _ _).trans_lt (by linarith))
    linarith

theorem unitary_compact (k : Type) [Fintype k] [DecidableEq k] :
    IsCompact (unitary (Matrix k k ℂ) : Set (Matrix k k ℂ)) := by
  have hc : IsClosed (unitary (Matrix k k ℂ) : Set (Matrix k k ℂ)) := isClosed_unitary
  refine (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset hc fun (M : Matrix k k ℂ) hM i _ j _ => ?_
  rw [mem_closedBall_zero_iff]
  exact entry_norm_bound_of_unitary hM i j

theorem cpt : ArtinGalois.BalanceStatements.Cpt := by
  intro n sp
  have : CompactSpace (OddUnitaryGroup n) := isCompact_iff_compactSpace.1 (unitary_compact _)
  refine isCompact_iff_compactSpace.1 (IsClosed.isCompact ?_)
  have hv : Continuous fun g : OddUnitaryGroup n => g.val := continuous_subtype_val
  by_cases h : sp
  · have : (grp n sp : Set (OddUnitaryGroup n)) = {g | g.val.det = 1} := by ext g; simp [grp, h]
    rw [this]
    exact isClosed_eq hv.matrix_det continuous_const
  · have : (grp n sp : Set (OddUnitaryGroup n)) = {g | g.valᵀ * DegenerateAlternatingMatrix n * g.val = DegenerateAlternatingMatrix n} ∩
        {g | g.val *ᵥ Pi.single 0 1 = Pi.single 0 1} := by ext g; simp [grp, h]
    rw [this]
    exact (isClosed_eq ((hv.matrix_transpose.matrix_mul continuous_const).matrix_mul hv)
      continuous_const).inter (isClosed_eq (hv.matrix_mulVec continuous_const) continuous_const)

variable {k : Type} [Fintype k] [DecidableEq k]

theorem diag_cayley (g : Matrix k k ℂ) (hg : g ∈ unitaryGroup k ℂ) (h1 : (1 - g).det ≠ 0) :
    ∃ U ∈ unitaryGroup k ℂ, (star U * g * U).IsDiag := by
  have hgg : star g * g = 1 := mem_unitaryGroup_iff'.1 hg
  have hu : IsUnit (1 - g).det := isUnit_iff_ne_zero.2 h1
  set r := (1 - g)⁻¹ with hr
  have e1 : (1 - g) * r = 1 := mul_nonsing_inv _ hu
  have e2 : r * (1 - g) = 1 := nonsing_inv_mul _ hu
  have e3 : star r * star (1 - g) = 1 := by rw [← star_mul, e1, star_one]
  have e4 : star (1 - g) * (1 + g) = -(star (1 + g) * (1 - g)) := by
    simp only [star_sub, star_add, star_one]
    noncomm_ring
    rw [hgg]
    abel
  have e5 : (1 + g) * r = -(star r * star (1 + g)) := by
    calc (1 + g) * r = (star r * star (1 - g)) * (1 + g) * r := by rw [e3, one_mul]
      _ = star r * (star (1 - g) * (1 + g)) * r := by simp only [mul_assoc]
      _ = -(star r * star (1 + g) * ((1 - g) * r)) := by
          rw [e4]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = _ := by rw [e1, mul_one]
  set h : Matrix k k ℂ := I • ((1 + g) * r) with hh
  have hH : h.IsHermitian := by
    show star h = h
    rw [hh, star_smul, star_mul, ← neg_neg (star r * star (1 + g)), ← e5]
    simp
  have e6 : (h + I • 1) * g = h - I • 1 := by
    have : h * (1 - g) = I • (1 + g) := by rw [hh, smul_mul_assoc, mul_assoc, e2, mul_one]
    rw [mul_sub, mul_one, smul_add, sub_eq_iff_eq_add] at this
    rw [add_mul, smul_mul_assoc I (1 : Matrix k k ℂ) g, one_mul]
    calc h * g + I • g = I • 1 + I • g + h * g - I • 1 := by abel
      _ = _ := by rw [← this]
  set U : Matrix k k ℂ := (hH.eigenvectorUnitary : Matrix k k ℂ) with hU
  have hU1 : star U * U = 1 := mem_unitaryGroup_iff'.1 hH.eigenvectorUnitary.2
  have hU2 : U * star U = 1 := mem_unitaryGroup_iff.1 hH.eigenvectorUnitary.2
  refine ⟨U, hH.eigenvectorUnitary.2, ?_⟩
  have hD : star U * h * U = diagonal (fun i => (hH.eigenvalues i : ℂ)) := by
    have := hH.conjStarAlgAut_star_eigenvectorUnitary
    simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using this
  have e7 : (diagonal (fun i => (hH.eigenvalues i : ℂ)) + I • 1) * (star U * g * U) =
      diagonal (fun i => (hH.eigenvalues i : ℂ)) - I • 1 := by
    rw [← hD]
    calc (star U * h * U + I • 1) * (star U * g * U)
        = star U * (h * (U * star U) + I • 1) * g * U := by
          simp [add_mul, mul_add, mul_assoc]
      _ = star U * ((h + I • 1) * g) * U := by rw [hU2, mul_one]; simp only [mul_assoc]
      _ = _ := by rw [e6]; simp [mul_sub, sub_mul, hU1]
  intro i j hij
  have := congrFun (congrFun e7 i) j
  rw [smul_one_eq_diagonal, diagonal_add, diagonal_sub, diagonal_mul, diagonal_apply_ne _ hij] at this
  refine (mul_eq_zero.1 this).resolve_left fun h0 => ?_
  simpa using congrArg Complex.im h0

theorem diag_unitary (g : Matrix k k ℂ) (hg : g ∈ unitaryGroup k ℂ) :
    ∃ U ∈ unitaryGroup k ℂ, (star U * g * U).IsDiag := by
  obtain ⟨c, hc, hne⟩ : ∃ c : ℂ, ‖c‖ = 1 ∧ g.charpoly.eval c ≠ 0 := by
    have harg : ∀ a : ℕ, Complex.arg (Circle.exp (1 / ((a : ℝ) + 1)) : ℂ) = 1 / ((a : ℝ) + 1) := fun a => by
      have h0 : 0 < 1 / ((a : ℝ) + 1) := by positivity
      have h1 : 1 / ((a : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; simp
      exact Circle.arg_exp (by linarith [Real.pi_pos]) (by linarith [Real.two_le_pi])
    have himg : (Set.range (fun a : ℕ => (Circle.exp (1 / ((a : ℝ) + 1)) : ℂ))).Infinite :=
      Set.infinite_range_of_injective fun a b hab => by
        have h2 := congrArg Complex.arg hab
        simp only [harg] at h2
        simpa using h2
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := himg.exists_notMem_finset g.charpoly.roots.toFinset
    refine ⟨(Circle.exp (1 / ((z : ℝ) + 1)) : ℂ), Circle.norm_coe _, fun h0 => hz ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (charpoly_monic g).ne_zero]
    exact h0
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc
  have hcc : star c * c = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hc]; simp
  rw [eval_charpoly] at hne
  have hg' : star c • g ∈ unitaryGroup k ℂ := mem_unitaryGroup_iff'.2 (by
    rw [star_smul, star_star, smul_mul_smul_comm, mul_comm c, hcc, mem_unitaryGroup_iff'.1 hg, one_smul])
  have hd : (1 - star c • g).det ≠ 0 := by
    have : scalar k c - g = c • (1 - star c • g) := by
      rw [smul_sub, smul_smul, mul_comm c, hcc, one_smul, smul_one_eq_diagonal]; rfl
    rw [this, det_smul] at hne
    exact (mul_ne_zero_iff.1 hne).2
  obtain ⟨U, hU, hdg⟩ := diag_cayley _ hg' hd
  refine ⟨U, hU, ?_⟩
  have : star U * g * U = c • (star U * (star c • g) * U) := by
    rw [mul_smul_comm, smul_mul_assoc, smul_smul, mul_comm c, hcc, one_smul]
  rw [this]
  exact hdg.smul c

theorem torusSU : ArtinGalois.MeanValueIntermediateSteps.Torus True := by
  intro n g
  obtain ⟨U, hU, hd⟩ := diag_unitary g.val.val g.val.2
  set u := U.det with hu
  have huu : star u * u = 1 := by
    have := congrArg det (mem_unitaryGroup_iff'.1 hU)
    rwa [det_mul, star_eq_conjTranspose, det_conjTranspose, det_one] at this
  set d : Fin (2 * n + 1) → ℂ := Function.update 1 0 (star u) with hdd
  have hdd1 : ∀ i, star (d i) * d i = 1 := fun i => by
    rw [hdd, Function.update_apply]
    split_ifs
    · rw [star_star, mul_comm, huu]
    · simp
  have hP : diagonal d ∈ unitaryGroup (Fin (2 * n + 1)) ℂ := mem_unitaryGroup_iff'.2 (by
    rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext hdd1))
  have hdet : (U * diagonal d).det = 1 := by
    rw [det_mul, det_diagonal, hdd, Finset.prod_update_of_mem (Finset.mem_univ _)]
    simpa [← hu, mul_comm u] using huu
  let V : OddUnitaryGroup n := ⟨U * diagonal d, mul_mem hU hP⟩
  have hmem : star V ∈ grp n True := by
    have hv : (star V).val.det = 1 := by
      show (star (U * diagonal d)).det = 1
      rw [star_eq_conjTranspose, det_conjTranspose, hdet, star_one]
    simpa [grp] using hv
  refine ⟨⟨star V, hmem⟩, ?_⟩
  show (star (U * diagonal d) * g.val.val * star (star (U * diagonal d))).IsDiag
  rw [star_star, star_mul, star_eq_conjTranspose (diagonal d), diagonal_conjTranspose]
  rw [show diagonal (star d) * star U * g.val.val * (U * diagonal d) =
    diagonal (star d) * (star U * g.val.val * U) * diagonal d by simp only [mul_assoc]]
  intro i j hij
  rw [mul_diagonal, diagonal_mul, hd hij, mul_zero, zero_mul]

end ArtinGaloisProofs.A6Grp

namespace ArtinGalois.MeanValueTheory

theorem balance_holds : ArtinGalois.MeanValueTheory.Balance := ArtinGaloisProofs.A6Grp.balance
theorem cpt_holds : ArtinGalois.MeanValueTheory.Cpt := ArtinGaloisProofs.A6Grp.cpt
theorem torusSU_holds : ArtinGalois.MeanValueTheory.TorusSU := ArtinGaloisProofs.A6Grp.torusSU

end ArtinGalois.MeanValueTheory
