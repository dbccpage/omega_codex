import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.MatrixRepresentation
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CharacterPowerFamily.QuadraticFieldLogarithm

open Filter Topology IsLocalRing
open scoped Nat
open ArtinSoluble ArtinSoluble.L ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal
noncomputable section
namespace ArtinAllFieldsProofs.UnramifiedQuadraticLogarithm
variable {p : ℕ} [hp : Fact p.Prime] {E : PField p} (B : Dom E)

theorem map_mem_pow {x : IntegerSubring₂ E} {n : ℕ} (h : ‖x.1‖ ≤ ((p : ℝ)⁻¹) ^ n) :
    algebraMap (IntegerSubring₂ E) B x ∈ maximalIdeal (B : Type) ^ n := by
  have pn : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap', Padic.norm_p]
  let y : IntegerSubring₂ E := ⟨x.1 / (p : PadicAlgCl p) ^ n, div_mem x.2.1 (pow_mem (natCast_mem E p) n), by
    rw [norm_div, norm_pow, pn]; exact div_le_one_of_le₀ h (by positivity)⟩
  have e : x = (p : IntegerSubring₂ E) ^ n * y := Subtype.ext (by
    simp only [Subring.coe_mul, Subring.coe_pow, SubringClass.coe_natCast, y]
    rw [mul_div_cancel₀ _ (pow_ne_zero _ (NeZero.ne _))])
  rw [e, map_mul, map_pow, map_natCast]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow B.p_nonunit n)

variable (h7 : 7 ≤ p) (w : B)

def coef (k : ℕ) : IntegerSubring₂ E := ⟨algebraMap ℚ_[p] (PadicAlgCl p) ((p : ℚ_[p]) ^ k / (k ! : ℕ)), E.algebraMap_mem _, by
  rw [norm_algebraMap', div_eq_mul_inv, norm_mul, norm_fac, norm_pow, Padic.norm_p, inv_pow, inv_mul_eq_div,
    div_le_one (pow_pos (one_pos.trans p_gt) _)]
  exact pow_le_pow_right₀ p_gt.le (by have := val_fac h7 k; omega)⟩

def part (t : IntegerSubring₂ E) (N : ℕ) : B := ∑ k ∈ Finset.range N, algebraMap (IntegerSubring₂ E) B (coef h7 k * t ^ k) * w ^ k

variable (hw : w ∈ maximalIdeal (B : Type))
include hw

theorem exists_ser (t : IntegerSubring₂ E) : ∃ X : B, ∀ N, part B h7 w t N - X ∈ maximalIdeal (B : Type) ^ N := by
  obtain ⟨X, hX⟩ := IsPrecomplete.prec (I := maximalIdeal (B : Type)) (M := (B : Type)) inferInstance (f := part B h7 w t) fun {m n} hmn => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← neg_sub, neg_mem_iff, part, part, ← Finset.sum_Ico_eq_sub _ hmn]
    exact sum_mem fun k hk => Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (Finset.mem_Ico.1 hk).1 (Ideal.pow_mem_pow hw k))
  refine ⟨X, fun N => ?_⟩
  have := hX N
  rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this

def ser (t : IntegerSubring₂ E) : B := (exists_ser B h7 w hw t).choose

theorem ser_spec (t : IntegerSubring₂ E) (N : ℕ) : part B h7 w t N - ser B h7 w hw t ∈ maximalIdeal (B : Type) ^ N :=
  (exists_ser B h7 w hw t).choose_spec N

theorem ser_sub {t t' : IntegerSubring₂ E} {n : ℕ} (h : ‖(t' - t).1‖ ≤ ((p : ℝ)⁻¹) ^ n) :
    ser B h7 w hw t' - ser B h7 w hw t ∈ maximalIdeal (B : Type) ^ n := by
  have k : part B h7 w t' n - part B h7 w t n ∈ maximalIdeal (B : Type) ^ n := by
    rw [part, part, ← Finset.sum_sub_distrib]
    refine sum_mem fun k _ => ?_
    rw [← sub_mul, ← map_sub, ← mul_sub, map_mul, map_sub, map_pow, map_pow]
    refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow _ _ k) ?_))
    rw [← map_sub]; exact map_mem_pow B h
  have := sub_mem k (sub_mem (ser_spec B h7 w hw t' n) (ser_spec B h7 w hw t n))
  convert this using 1
  ring

theorem ser_pt (t : IntegerSubring₂ E) (b : B.Pt) :
    (algebraMap (PadicAlgCl p) ℂ_[p] (b.f (ser B h7 w hw t))) =
      NormedSpace.exp (algebraMap (PadicAlgCl p) ℂ_[p] (b.f w) * ((p : ℂ_[p]) * algebraMap (PadicAlgCl p) ℂ_[p] t.1)) := by
  have lf : ‖algebraMap (PadicAlgCl p) ℂ_[p] (b.f w) * ((p : ℂ_[p]) * algebraMap (PadicAlgCl p) ℂ_[p] t.1)‖ ≤ (p : ℝ)⁻¹ := by
    rw [norm_mul, norm_mul, norm_algebraMap', norm_algebraMap', norm_p]
    exact (mul_le_of_le_one_left (by positivity) (b.le w)).trans (mul_le_of_le_one_right (by positivity) t.2.2)
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian (maximalIdeal (B : Type))
  let c : NNReal := S.sup fun a => ‖b.f a‖₊
  have c1 : c < 1 := (Finset.sup_lt_iff (by simp)).2 fun a ha => NNReal.coe_lt_coe.1 (b.lt a (hS.le (Submodule.subset_span ha)))
  have gen : ∀ a ∈ maximalIdeal (B : Type), ‖b.f a‖ ≤ c := by
    intro a ha
    rw [← hS] at ha
    induction ha using Submodule.span_induction with
    | mem x hx => exact NNReal.coe_le_coe.2 (Finset.le_sup (f := fun a => ‖b.f a‖₊) hx)
    | zero => simp
    | add x y _ _ a a' => rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a a')
    | smul r x _ a => rw [smul_eq_mul, map_mul, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (b.le r)).trans a
  have pw : ∀ N, ∀ a ∈ maximalIdeal (B : Type) ^ N, ‖b.f a‖ ≤ (c : ℝ) ^ N := by
    intro N
    induction N with
    | zero => intro a _; simpa using b.le a
    | succ N ih =>
      intro a ha
      rw [pow_succ] at ha
      induction ha using Submodule.mul_induction_on' with
      | mem_mul_mem x hx y hy => rw [map_mul, norm_mul, pow_succ]; gcongr; exacts [ih x hx, gen y hy]
      | add x _ y _ a a' => rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a a')
  refine tendsto_nhds_unique (l := atTop) (f := fun N => algebraMap (PadicAlgCl p) ℂ_[p] (b.f (part B h7 w t N))) ?_ ?_
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one c.2 (NNReal.coe_lt_one.2 c1))
    rw [← map_sub, ← map_sub, norm_algebraMap']
    exact pw N _ (ser_spec B h7 w hw t N)
  · refine (hasSum_exp h7 lf).tendsto_sum_nat.congr fun N => ?_
    rw [part, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, b.lin, coef, Subring.coe_mul, Subring.coe_pow, Algebra.smul_def]
    simp only [map_mul, map_pow, ← IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p], div_eq_mul_inv, map_natCast, mul_pow]
    ring

end ArtinAllFieldsProofs.UnramifiedQuadraticLogarithm
