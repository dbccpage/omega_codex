import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Ample.Volume
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Statement
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.KodairaGlobalGeneration

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Filter Topology Asymptotics Transfer Transfer.Analytic
open scoped Pointwise

namespace Ample
variable {F : Type} [Field F] [Algebra Qbar F] {d p : ℕ} [Fact p.Prime] {C : Coordinates F d}
  {ι : Qbar →+* ℂ} {R : AffineModel C} {W : IntermediateField Qbar F} {t : Set F}

theorem log_sub_log_isBigO {I : Type*} {u v : I → ℝ} (h : u =Θ[⊤] v) :
    (fun i => Real.log (u i) - Real.log (v i)) =O[⊤] fun _ => (1 : ℝ) := by
  obtain ⟨c, hc⟩ := isBigO_top.1 h.1
  obtain ⟨c', hc'⟩ := isBigO_top.1 h.2
  refine isBigO_top.2 ⟨|c| + |c'|, fun i => ?_⟩
  have e := eventually_top.1 h.eq_zero_iff i
  by_cases hv : v i = 0
  · simp [hv, e.2 hv, add_nonneg]
  have key {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (h : ‖a‖ ≤ c * ‖b‖) : Real.log a - Real.log b ≤ |c| := by
    rw [← Real.log_div ha hb, ← Real.log_abs, abs_div]
    exact (Real.log_le_self (by positivity)).trans (((div_le_iff₀ (abs_pos.2 hb)).2 h).trans (le_abs_self c))
  rw [norm_one, mul_one, Real.norm_eq_abs, abs_sub_le_iff]
  exact ⟨le_add_of_le_of_nonneg (key (mt e.1 hv) hv (hc i)) (abs_nonneg _),
    le_add_of_nonneg_of_le (abs_nonneg _) (key hv (mt e.1 hv) (hc' i))⟩

theorem fubiniStudy_sub_isBigO (ht : IsLinearSystem W t) :
    (fun r : R.domain ι => fubiniStudy ht r - Real.log (size t r ^ 2)) =O[⊤] fun _ => (1 : ℝ) :=
  log_sub_log_isBigO ⟨.fun_sum fun s hs => (IsBigO.of_norm_le fun r =>
    norm_le_size r ht.finite (ht.finite.mem_toFinset.1 hs)).norm_left.pow 2,
    .of_norm_le fun r => by simpa using size_sq_le ht r⟩

theorem inverts_mul {t' : Set F} (h : R.Inverts t) (h' : R.Inverts t') : R.Inverts (t * t') :=
  Set.forall_mem_image2.2 fun a ha b hb =>
    ⟨mul_mem (h a ha).1 (h' b hb).1, mul_inv a b ▸ mul_mem (h a ha).2 (h' b hb).2⟩

theorem inverts_pow (h : R.Inverts t) : ∀ n, R.Inverts (t ^ n)
  | 0 => by simp [AffineModel.Inverts]
  | n + 1 => pow_succ t n ▸ inverts_mul (inverts_pow h n) h

theorem exists_linearSystem_of_weight (B : PeriodMap p F) (hx : ∀ i, C.x i ∈ B.X) {u : Set F}
    (hu : IsFree B.X B.t u) (hR : R.IsModelOf B.X) (it : R.Inverts B.t) (iu : R.Inverts u)
    (iw : R.Inverts (wronskians C B.t)) {k : ℕ} {φ : R.domain ι → ℝ} (hφ : ∀ r, SmoothPshAt φ r)
    (hb : (fun r => φ r - 2 * Real.log (size (wronskians C B.t ^ k) r) +
      2 * Real.log (size (u * B.t ^ ((d + 1) * k + B.t.ncard)) r)) =O[⊤] fun _ => (1 : ℝ)) :
    ∃ e, IsLinearSystem B.X e ∧ ∀ z : Point F, Submodule.span z.ring (e * u) =
      .span z.ring ((C.jacobian · ^ (k + 1)) '' {y | ∀ i, y i ∈ z.stalk B.X B.t}) := by
  have ht := B.isLinearSystem
  have hw := isFree_wronskians B hx
  obtain ⟨c, hc⟩ := isBigO_top.1 hb
  choose s hs using ht.exists_inChart
  choose a ha using hu.1.exists_inChart
  choose C' hC hy using fun z => B.exists_isEtaleAt C (hs z)
  have hW (z) := inChart_wronskians ht hx (hs z) (hC z) (hy z)
  have s₀ (z) := ht.ne_zero (hs z).1
  have J₀ (z) := C.jacobian_ne_zero (C' z)
  choose f hf htop h₀ using fun z => exists_adjoint_generator B.isSmoothLevel hR (hw.pow ht k)
    (hu.mul ht (ht.isFree.pow ht _))
    (fun f h => h.elim (·.elim (inverts_pow iw _ f) (inverts_mul iu (inverts_pow it _) f)) (it f)) hφ hc
    (hs z) ((hW z).pow k) ((ha z).mul ((hs z).pow _)) (hC z) le_rfl
  have cancel (z) (f g : F) : f * (g * s z ^ ((d + 1) * k + B.t.ncard)) /
      ((s z ^ (d + 1) * C.jacobian (C' z).x) ^ k * s z ^ B.t.ncard * C.jacobian (C' z).x) =
        f * g / C.jacobian (C' z).x ^ (k + 1) := by
    rw [div_eq_div_iff (by simp [s₀, J₀]) (by simp [J₀])]
    ring
  simp only [cancel] at h₀
  have f₀ (z) : f z * a z ≠ 0 := (div_ne_zero_iff.1 (z.ne_zero_of_value_ne_zero (h₀ z))).1
  have hreg (z z' : Point F) (g) (hg : g ∈ u) : f z' * g / C.jacobian (C' z).x ^ (k + 1) ∈ z.ring := by
    rw [← cancel]
    exact Point.mem_ring_of_mem_stalk <| topForm_div_mem_stalk ht hx (hC z)
      ((hw.pow ht k).mul ht (ht.isFree.pow ht _)) (((hW z).pow k).mul ((hs z).pow _))
      (htop z' _ (Set.mul_mem_mul hg ((hs z).pow _).1))
      (mul_mem (hf z') (mul_mem (hu.1.subset hg) (pow_mem (ht.subset (hs z).1) _)))
  obtain ⟨I, hI⟩ := Point.exists_finite_cover Set.finite_empty
    (u := fun z => (fun w => (w / s z ^ (d + 1)) ^ (k + 1) / (f z * a z)) '' wronskians C B.t)
    (fun _ => hw.1.finite.image _) fun z _ => ⟨z, Set.image_subset_iff.2 fun w hw => by
      have := z.div_mem (pow_mem ((hW z).2 w hw) (k + 1)) (h₀ z)
      rwa [← div_div, div_pow, div_div_div_cancel_right₀ (pow_ne_zero _ (J₀ z))] at this⟩
  replace hI (z : Point F) := hI z.ring z.algebraMap_mem (Set.empty_subset _)
  refine ⟨f '' I, ⟨I.finite_toSet.image f, .image f ((hI Classical.ofNonempty).imp fun _ => And.left),
    fun ⟨z, _, e⟩ => f₀ z (by simp [e]), Set.image_subset_iff.2 fun z _ => hf z⟩, fun z => ?_⟩
  have hJ : z.InChart ((C.jacobian · ^ (k + 1)) '' {y | ∀ i, y i ∈ z.stalk B.X B.t})
      (C.jacobian (C' z).x ^ (k + 1)) := ⟨⟨_, (hC z).x_mem, rfl⟩, Set.forall_mem_image.2 fun y hy => by
    rw [← div_pow, C.jacobian_eq_mul (C' z) y, mul_div_cancel_left₀ _ (J₀ z)]
    exact pow_mem (Point.mem_ring_of_mem_stalk ((hC z).jacobian_mem ht hy)) _⟩
  rw [span_eq_singleton hJ (pow_ne_zero _ (J₀ z))]
  refine le_antisymm (Submodule.span_le.2 ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
  · rintro _ ⟨_, ⟨z', -, rfl⟩, g, hg, rfl⟩
    exact Submodule.mem_span_singleton.2 ⟨⟨_, hreg z z' g hg⟩, div_mul_cancel₀ _ (pow_ne_zero _ (J₀ z))⟩
  obtain ⟨z', hz', h⟩ := hI z
  have := mul_mem (pow_mem (pow_mem ((hs z).2 _ (hs z').1) (d + 1)) (k + 1)) (h ⟨_, (hW z).1, rfl⟩)
  convert Submodule.smul_mem _ (⟨_, this⟩ : z.ring)
    (Submodule.subset_span (Set.mul_mem_mul (Set.mem_image_of_mem f hz') (ha z').1)) using 1
  change _ = _ * _ * (f z' * a z')
  rw [mul_assoc, div_mul_cancel₀ _ (f₀ z'), ← mul_pow, div_pow]
  field_simp [s₀]

end Ample

open Ample in
theorem canonicalIsAmple {p : ℕ} [Fact p.Prime] (h : Hecke.ThetaInputs p) : CanonicalIsAmple p := by
  intro F _ _ d C A hx
  obtain ⟨ι⟩ : Nonempty (Qbar →+* ℂ) := ⟨(IsAlgClosed.lift : Qbar →ₐ[ℚ] ℂ)⟩
  obtain ⟨P, hP⟩ := Hecke.exists_isAnalytification h ι A
  obtain ⟨a, ha⟩ := exists_levi_fubiniStudy_le C hP
  refine ⟨8 * a + 1, by positivity, fun B hle hAB => ?_⟩
  obtain ⟨Q, hQ⟩ := Hecke.exists_isAnalytification h ι B
  obtain ⟨b, hb⟩ := exists_levi_fubiniStudy_le C hQ
  have hA := A.isLinearSystem
  have hB := B.isLinearSystem
  replace hx (i) := hle (hx i)
  have hw := isFree_wronskians B hx
  have hfree : IsFree B.X B.t A.t := by simpa only [IsFree, hAB] using (hA.mono hle).isFree
  replace hAB (z : Point F) : z.stalk A.X A.t ⊆ z.stalk B.X B.t := hAB z ▸ Point.stalk_mono hle
  obtain ⟨R, hR, hu⟩ := exists_affineModel B.fg hx (hA.finite.union (hB.finite.union hw.1.finite))
    (Set.union_subset hfree.1.subset (Set.union_subset hB.subset hw.1.subset))
  obtain ⟨iA, iB, iw⟩ : R.Inverts A.t ∧ R.Inverts B.t ∧ R.Inverts (wronskians C B.t) :=
    ⟨fun f h => hu f (.inl h), fun f h => hu f (.inr (.inl h)), fun f h => hu f (.inr (.inr h))⟩
  choose π hπ using fun x => (Hecke.ComplexPoint.existsUnique_liesOver (ι := ι) hA hB hAB x).exists
  obtain ⟨q, hq⟩ := exists_isCentreMap ι hR hB iB
  have hq' := hq.comp hR hle hA iA hπ
  have hvol := isTheta_det hP hQ hx hAB hπ hq hq' iw
  have h₀ (r) := mul_ne_zero_iff.1 <|
    mt (eventually_top.1 hvol.eq_zero_iff r).1 (pow_ne_zero _ (size_ne_zero hw.1 iw r))
  obtain ⟨m, k, hm, e, ka, kb⟩ : ∃ m k : ℕ, 0 < m ∧ (8 * a + 1) * m = k + 1 ∧ 8 * a * m ≤ k ∧
      8 * b * B.t.ncard ≤ k :=
    ⟨8 * b * B.t.ncard + 1, _, by positivity, by ring, le_self_add, le_add_self⟩
  refine ⟨m, hm, ?_⟩
  rw [e]
  refine exists_linearSystem_of_weight B hx (hfree.pow hB m) hR iB (inverts_pow iA m) iw
    (φ := fun r => k * Real.log ‖(periodMetric P (π ∘ q) r + periodMetric Q q r).det‖ +
      (-m * fubiniStudy hA r + -B.t.ncard * fubiniStudy hB r)) (fun r => ?_) ?_
  · obtain ⟨s₁, hl⟩ := (hq'.isHolomorphicMap hP).le_levi (hq.isHolomorphicMap hQ)
      (fun r => norm_ne_zero_iff.1 (h₀ r).2) r
    have s₂ := smoothAt_fubiniStudy hA iA r
    have s₃ := smoothAt_fubiniStudy hB iB r
    have hs {φ} (h : SmoothAt ℝ φ r) {c : ℝ} := (smoothAt_const c).mul h
    refine ⟨(hs s₁).add ((hs s₂).add (hs s₃)), fun ξ => ?_⟩
    rw [levi_add ξ (hs s₁) ((hs s₂).add (hs s₃)), levi_add ξ (hs s₂) (hs s₃), levi_const_mul ξ s₁,
      levi_const_mul ξ s₂, levi_const_mul ξ s₃]
    have n₁ := realForm_nonneg (posSemidef_periodMetric P (π ∘ q) r) ξ
    have n₂ := realForm_nonneg (posSemidef_periodMetric Q q r) ξ
    rify at ka kb
    linear_combination (k : ℝ) / 8 * hl ξ + (m : ℝ) * ha R _ hq' r ξ + (B.t.ncard : ℝ) * hb R _ hq r ξ +
      (mul_le_mul_of_nonneg_right ka n₁ + mul_le_mul_of_nonneg_right kb n₂) / 8
  refine ((((log_sub_log_isBigO hvol).const_mul_left k).sub ((fubiniStudy_sub_isBigO hA).const_mul_left m)).sub
    ((fubiniStudy_sub_isBigO hB).const_mul_left B.t.ncard)).congr_left fun r => ?_
  have hs {t} (h : R.Inverts t) : t ⊆ R.ring := fun f hf => (h f hf).1
  rw [size_mul r (hA.pow _).finite (hB.pow _).finite (hs (inverts_pow iA _)) (hs (inverts_pow iB _)),
    size_pow r hA.finite (hs iA), size_pow r hB.finite (hs iB), size_pow r hw.1.finite (hs iw),
    Real.log_mul (h₀ r).1 (h₀ r).2,
    Real.log_mul (pow_ne_zero _ (size_ne_zero hA iA r)) (pow_ne_zero _ (size_ne_zero hB iB r))]
  push_cast [Real.log_pow]
  ring

end MainClauses.AnabelianReciprocity.Forms.Moduli
