import Gln.ArtinConjecture.GaloisFields.Analysis.LandauLemma.LogarithmicDerivative
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.AbstractAxioms
noncomputable section
open Filter Topology MeasureTheory Real ArtinGalois.AW ArtinGalois.AW.Places
open scoped ComplexConjugate
namespace ArtinSoluble.X.Fr.AsaiMeanBound
open Metric

theorem landau_real {r : ℝ} (r0 : 0 < r) : ∃ c > 0, ∀ (Z : ℂ → ℂ) (b σ : ℝ), 0 ≤ b → σ ∈ Set.Ico 0 r → DifferentiableOn ℂ Z (ball 0 (2 * r)) →
    (∀ z ∈ ball 0 (2 * r), ‖Z z‖ ≤ exp b) → Z 0 ≠ 0 → (∀ z, 0 < z.re → Z z ≠ 0) → log ‖Z 0‖ ≤ c * σ * b + max 0 (log ‖Z σ‖) := by
  obtain ⟨C, C0, L⟩ := ArtinGalois.LandauGramTools.landauLogDerivative_holds
  refine ⟨C / r, by positivity, fun Z b σ b0 ⟨s0, s1⟩ d bd z0 nz => ?_⟩
  have key (t : ℝ) (h : t ∈ Set.Icc 0 σ) : ∃ y, HasDerivAt (fun t : ℝ => log ‖Z t‖) y t ∧ -y ≤ C * (b - log ‖Z t‖) / r := by
    have n : Z t ≠ 0 := h.1.eq_or_lt.elim (fun e => e ▸ z0) (nz t)
    have n' := norm_ne_zero_iff.2 n
    have sub : closedBall (t : ℂ) r ⊆ ball 0 (2 * r) := closedBall_subset_ball' (by simp [abs_of_nonneg h.1]; linarith [h.2])
    have an := (d.analyticOnNhd isOpen_ball).mono sub
    have dz := (an t (mem_closedBall_self r0.le)).differentiableAt.hasDerivAt
    refine ⟨(logDeriv Z t).re, ?_, ?_⟩
    · refine ((((dz.div_const (Z t)).clog (by simp [n])).real_of_complex.add_const (log ‖Z t‖)).congr_deriv (by simp [n, logDeriv_apply])).congr_of_eventuallyEq ?_
      filter_upwards [dz.comp_ofReal.continuousAt.eventually_ne n] with x hx
      simp [Complex.log_re, log_div (norm_ne_zero_iff.2 hx) n']
    obtain ⟨R, g, near, -, ag, e, le⟩ := L Z t r (exp b / ‖Z t‖) r0 an n fun z k => (bd z (sub k)).trans (div_mul_cancel₀ _ n').ge
    have m := mem_closedBall_self (x := (t : ℂ)) (half_pos r0).le
    have root : ∀ ρ ∈ R, Z ρ = 0 := fun ρ k => by
      rw [(e ρ (mem_closedBall_iff_norm.2 (near ρ k))).2, Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨ρ, k, sub_self _⟩), zero_mul]
    have ind (R : Multiset ℂ) : (∀ ρ ∈ R, Z ρ = 0) → ∃ F : ℂ → ℂ, (∀ z, (R.map (z - ·)).prod * g z = F z) ∧ DifferentiableAt ℂ F t ∧ F t ≠ 0 ∧
        (logDeriv g t).re ≤ (logDeriv F t).re := by
      induction R using Multiset.induction with
      | empty => exact fun _ => ⟨g, by simp, (ag _ m).differentiableAt, (e _ m).1, le_rfl⟩
      | cons ρ R ih =>
        rw [Multiset.forall_mem_cons]; rintro ⟨z, k⟩
        obtain ⟨F, e, d, f0, l⟩ := ih k
        have ne : (t : ℂ) - ρ ≠ 0 := sub_ne_zero.2 fun e => n (e ▸ z)
        refine ⟨fun z => (z - ρ) * F z, by simp [← e, mul_assoc], by fun_prop, mul_ne_zero ne f0, ?_⟩
        rw [CompatibilityTheory.logDeriv_mul (f := (· - ρ)) _ ne f0 (by fun_prop) d]
        exact le_add_of_nonneg_of_le (by simpa [logDeriv_apply] using div_nonneg (sub_nonneg.2 ((not_lt.1 (nz ρ · z)).trans h.1)) (Complex.normSq_nonneg (t - ρ))) l
    obtain ⟨F, eF, -, -, l⟩ := ind R root
    have ev : Z =ᶠ[𝓝 (t : ℂ)] F := eventually_of_mem (closedBall_mem_nhds _ (half_pos r0)) fun z k => (e z k).2.trans (eF z)
    have := (abs_le.1 ((Complex.abs_re_le_norm _).trans (le t (mem_closedBall_self (by positivity))))).1.trans l
    rwa [log_div (exp_ne_zero _) n', log_exp, logDeriv_apply, ← ev.deriv_eq, ← ev.eq_of_nhds, neg_le] at this
  choose! y dy ly using key
  have D (t h) := ((hasDerivAt_id' t).const_mul (-(C / r))).exp.mul ((dy t h).const_sub b)
  have := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 σ) (HasDerivAt.continuousOn D) (fun t h => (D t (interior_subset h)).hasDerivWithinAt)
    (fun t h => by linear_combination exp (-(C / r) * t) * ly t (interior_subset h)) ⟨le_rfl, s0⟩ ⟨s0, le_rfl⟩ s0
  simp only [Pi.mul_apply, mul_zero, neg_zero, exp_zero, one_mul, Complex.ofReal_zero, neg_mul] at this
  have e : exp (-(C / r * σ)) * log ‖Z σ‖ ≤ max 0 (log ‖Z σ‖) := (mul_le_mul_of_nonneg_left (le_max_right 0 _) (exp_pos _).le).trans
    (mul_le_of_le_one_left (le_max_left ..) (exp_le_one_iff.2 (neg_nonpos.2 (by positivity))))
  linear_combination this + e + b * add_one_le_exp (-(C / r * σ))

open Matrix
variable {n : ℕ} {sp : Prop} (μ : Measure (grp n sp)) [IsProbabilityMeasure μ]
scoped instance grpBorel : BorelSpace (grp n sp) := ⟨rfl⟩

theorem integ (f : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ → ℂ) (c : Continuous f := by fun_prop) : Integrable (fun g => f g.1.1) μ := by
  obtain ⟨C, h⟩ := (isCompact_closedBall (0 : ℂ) 1).matrix.exists_bound_of_continuousOn c.continuousOn
  exact .of_bound (Continuous.aestronglyMeasurable (by fun_prop)) C
    (.of_forall fun g => h _ fun i j => mem_closedBall_zero_iff.2 (entry_norm_bound_of_unitary g.1.2 i j))

theorem diag_mem {d : Fin (2 * n + 1) → ℂ} (h : ∀ i, ‖d i‖ = 1) : diagonal d ∈ OddUnitaryGroup n :=
  mem_unitaryGroup_iff.2 (by simp [star_eq_conjTranspose, Complex.mul_conj', h])

variable [μ.IsMulLeftInvariant]

theorem mean_inert (h : ¬sp) : ∫ g, g.1.1.trace ∂μ = 1 := by
  simp only [trace, diag_apply]
  rw [integral_finset_sum _ fun i _ => integ μ (· i i), Fintype.sum_eq_single 0 fun i ne => ?_]
  · have (g : grp n sp) : g.1.1 0 0 = 1 := by simpa using congrFun ((if_neg h).mp g.2).2 0
    simp [this]
  refine integral_eq_zero_of_mul_left_eq_neg (g := ⟨⟨diagonal fun i => if i = 0 then 1 else -1, diag_mem fun _ => by split_ifs <;> simp⟩,
    (if_neg h).mpr ⟨?_, by simp⟩⟩) fun g => by simp [ne]
  ext a b
  simp only [diagonal_transpose, mul_diagonal, diagonal_mul, DegenerateAlternatingMatrix, of_apply, Fin.ext_iff, Fin.val_zero]
  split_ifs <;> first | omega | simp

theorem mean_split (h : sp) : ∫ g, conj g.1.1.trace * g.1.1.trace ∂μ = 1 := by
  have I (a b c d) := integ μ fun g => conj (g a b) * g c d
  have one (g : grp n sp) : ∑ i, conj (g.1.1 0 i) * g.1.1 0 i = 1 := by simpa [-SetLike.coe_mem, mul_apply, mul_comm] using congrFun₂ g.1.2.2 0 0
  refine .trans (b := ∫ g, ∑ i, conj (g.1.1 0 i) * g.1.1 0 i ∂μ) ?_ (by simp [one])
  simp only [trace, diag_apply, map_sum, Finset.sum_mul_sum]
  rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => I i i j j, integral_finset_sum _ fun i _ => I 0 i 0 i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ fun j _ => I i i j j, Fintype.sum_eq_single i fun j ne => ?_]
  · obtain rfl | ne := eq_or_ne 0 i
    · rfl
    rw [← integral_mul_left_eq_self _ (⟨⟨-swap ℂ 0 i, mem_unitaryGroup_iff.2 (by simp [star_eq_conjTranspose, swap_mul_self])⟩,
      (if_pos h).mpr (by simp [det_neg, swap, ne, pow_succ])⟩ : grp n sp)]
    simp
  refine integral_eq_zero_of_mul_left_eq_neg (g := ⟨⟨diagonal fun a => (if a = i then Complex.I else 1) * if a = j then -Complex.I else 1,
    diag_mem fun _ => by split_ifs <;> simp⟩, (if_pos h).mpr (by rw [det_diagonal, Finset.prod_mul_distrib]; simp)⟩) fun g => ?_
  simp [ne, ne.symm, mul_mul_mul_comm Complex.I _ Complex.I]

end ArtinSoluble.X.Fr.AsaiMeanBound
