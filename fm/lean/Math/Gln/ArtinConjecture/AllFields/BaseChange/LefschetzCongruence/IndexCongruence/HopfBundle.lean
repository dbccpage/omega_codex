import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.KTheory.BottPeriodicity
noncomputable section
namespace ArtinAllFields.ComplexKTheory.IndexCongruence
open Matrix
open scoped Kronecker ComplexOrder

variable {X Y Z ι κ : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [Fintype ι] [Fintype κ]

theorem descend [CompactSpace Y] [T2Space X] {π : Y → X} (hc : Continuous π) (hs : Function.Surjective π) (F : Y → Z)
    (hF : Continuous F) (h : ∀ y y', π y = π y' → F y = F y') : ∃ f : C(X, Z), ∀ y, f (π y) = F y := by
  have e y : F (Function.surjInv hs (π y)) = F y := h _ _ (Function.surjInv_eq hs _)
  exact ⟨⟨F ∘ Function.surjInv hs, (hc.isClosedMap.isQuotientMap hc hs).continuous_iff.2 (hF.congr fun y => (e y).symm)⟩, e⟩

abbrev Sph (ι : Type) [Fintype ι] := {v : ι → ℂ // star v ⬝ᵥ v = 1}

theorem Sph.ne_zero (v : Sph ι) : v.1 ≠ 0 := fun h => by simpa [h] using v.2

instance : CompactSpace (Sph ι) := by
  refine isCompact_iff_compactSpace.1 ((isCompact_closedBall (0 : ι → ℂ) 1).of_isClosed_subset (t := {v | star v ⬝ᵥ v = 1})
    (isClosed_eq (by fun_prop) continuous_const) fun v hv => ?_)
  have h : ∑ i, ‖v i‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    simpa [dotProduct, Complex.conj_mul'] using hv
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have := Finset.single_le_sum (fun i _ => sq_nonneg ‖v i‖) (Finset.mem_univ i)
  nlinarith

theorem conj_circle (t : Circle) : starRingEnd ℂ t = (t : ℂ)⁻¹ := (Circle.coe_inv_eq_conj t).symm

def rot (t : ι → Circle) (v : Sph ι) : Sph ι := ⟨fun i => t i * v.1 i, Eq.trans (Finset.sum_congr rfl fun i _ => by
  have := (t i).coe_ne_zero
  simp [conj_circle]; field_simp) v.2⟩

def tens (v : Sph ι) (w : ι → Sph κ) : Sph (ι × κ) := ⟨fun i => v.1 i.1 * (w i.1).1 i.2, by
  rw [dotProduct, Fintype.sum_prod_type]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) v.2
  refine Eq.trans ?_ ((congrArg _ (w i).2).trans (mul_one _))
  rw [dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp; ring⟩

def proj : C(Sph ι, ComplexProjectiveSpace ι) := ⟨fun v => ⟨vecMulVec v.1 (star v.1), by rw [vecMulVec_mul_vecMulVec, v.2, one_smul], by simp,
  by rw [trace_vecMulVec, dotProduct_comm, v.2]⟩, by fun_prop⟩

theorem proj_val (v : Sph ι) : (proj v).1 = vecMulVec v.1 (star v.1) := rfl

theorem proj_eq_iff {v w : Sph ι} : proj v = proj w ↔ ∃ t : Circle, w.1 = (t : ℂ) • v.1 := by
  rw [Subtype.ext_iff, proj_val, proj_val]
  refine ⟨fun h => ?_, fun ⟨t, h⟩ => by simp [h, conj_circle]⟩
  obtain ⟨c, hc⟩ : ∃ c : ℂ, w.1 = c • v.1 := ⟨star v.1 ⬝ᵥ w.1, by
    simpa [vecMulVec_mulVec, w.2] using congrArg (· *ᵥ w.1) h.symm⟩
  have : ‖c‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    simpa [hc, v.2, Complex.conj_mul', Complex.mul_conj'] using w.2
  exact ⟨⟨c, mem_sphere_zero_iff_norm.2 (by nlinarith [norm_nonneg c])⟩, hc⟩

theorem proj_surjective : Function.Surjective (proj (ι := ι)) := by
  classical
  rintro ⟨e, h₁, h₂, h₃⟩
  obtain ⟨x, hx⟩ : ∃ x, e *ᵥ x ≠ 0 := by
    by_contra! h
    simp [show e = 0 from ext_iff_mulVec.2 (by simpa using h)] at h₃
  obtain ⟨v, hv⟩ : ∃ v : Sph ι, e *ᵥ v.1 = v.1 := by
    obtain ⟨r, hr, h⟩ := RCLike.pos_iff_exists_ofReal.1 (dotProduct_star_self_pos_iff.2 hx)
    refine ⟨⟨(√r)⁻¹ • e *ᵥ x, ?_⟩, by simp [mulVec_smul, h₁]⟩
    rw [star_smul, smul_dotProduct, dotProduct_smul, ← h, star_trivial, smul_smul, ← mul_inv, Real.mul_self_sqrt hr.le]
    simp [hr.ne']
  have h : e * (proj v).1 = (proj v).1 := by rw [proj_val, mul_vecMulVec, hv]
  refine ⟨v, Subtype.ext (sub_eq_zero.1 (trace_conjTranspose_mul_self_eq_zero_iff.1 ?_))⟩
  simp [mul_sub, sub_mul, h₁, h₂, h₃, (proj v).2, trace_mul_comm (proj v).1 e, h]

instance : CompactSpace (ComplexProjectiveSpace ι) := proj_surjective.compactSpace proj.continuous

def ln (e : C(X, ComplexProjectiveSpace ι)) : K X := pull e (hopf ι)

theorem pull_lineBundleClass (f : C(Y, X)) (e : C(X, ComplexProjectiveSpace ι)) : pull f (ln e) = ln (e.comp f) := pull_pull _ _ _

def mat (a : X → Matrix ι κ ℂ) (h : Continuous a) : Matrix ι κ C(X, ℂ) := .of fun i j => ⟨_, h.matrix_elem i j⟩

omit [Fintype ι] in
theorem mat_mul {a : X → Matrix ι κ ℂ} {b : X → Matrix κ ι ℂ} {c} (ha hb hc) (h : ∀ x, a x * b x = c x) :
    mat a ha * mat b hb = mat c hc := by
  ext i j x; simp [mat, ← h, Matrix.mul_apply]

theorem ln_eq_cls_mat (e : C(X, ComplexProjectiveSpace ι)) : ln e = cls (mat (fun x => (e x).1) (by fun_prop)) (mat_mul _ _ _ fun x => (e x).2.1) :=
  map_cls _ _

theorem ln_eq_ln_of_vecMulVec {e : C(X, ComplexProjectiveSpace ι)} {e' : C(X, ComplexProjectiveSpace κ)} (a : C(X, Matrix ι κ ℂ))
    (h : ∀ x, ∃ (v w : _) (c : ℂ), c ≠ 0 ∧ e x = proj v ∧ e' x = proj w ∧ a x = c • vecMulVec v.1 (star w.1)) : ln e = ln e' := by
  choose v w c hc he he' ha using h
  have h₁ x : a x * (a x)ᴴ = (c x * star (c x)) • (e x).1 := by
    simp [ha, he, proj_val, vecMulVec_mul_vecMulVec, (w x).2, smul_smul, mul_comm]
  have h₂ x : (a x)ᴴ * a x = (c x * star (c x)) • (e' x).1 := by
    simp [ha, he', proj_val, vecMulVec_mul_vecMulVec, (v x).2, smul_smul]
  have h₀ x : c x * star (c x) ≠ 0 := by simp [hc]
  have h₃ : Continuous fun x => c x * star (c x) :=
    Continuous.congr (f := fun x => (a x * (a x)ᴴ).trace) (by fun_prop) fun x => by simp [h₁, (e x).2]
  rw [ln_eq_cls_mat, ln_eq_cls_mat]
  refine cls_eq _ _ (mat a a.2) (mat (fun x => (c x * star (c x))⁻¹ • (a x)ᴴ) ((h₃.inv₀ h₀).smul a.2.matrix_conjTranspose))
    (mat_mul _ _ _ fun x => ?_) (mat_mul _ _ _ fun x => ?_)
  · rw [Matrix.mul_smul, h₁, inv_smul_smul₀ (h₀ x)]
  · rw [Matrix.smul_mul, h₂, inv_smul_smul₀ (h₀ x)]

def one : Sph Unit := ⟨1, by simp⟩

theorem ln_eq_one_of_section {e : C(X, ComplexProjectiveSpace ι)} (s : C(X, ι → ℂ)) (h : ∀ x, ∃ (v : _) (c : ℂ), c ≠ 0 ∧ e x = proj v ∧ s x = c • v.1) :
    ln e = 1 := by
  refine (ln_eq_ln_of_vecMulVec (e' := .const _ (proj one)) ⟨fun x => vecMulVec (s x) (star one.1), by fun_prop⟩ fun x => ?_).trans ?_
  · obtain ⟨v, c, h₁, h₂, h₃⟩ := h x
    exact ⟨v, one, c, h₁, h₂, rfl, by simp [h₃]⟩
  · refine (ln_eq_cls_mat _).trans (Eq.trans ?_ ((cls_one (ι := Unit)).trans (by simp)))
    congr 1
    ext; simp [mat, proj_val, one]

theorem segre_aux (e : ComplexProjectiveSpace ι) (f : ComplexProjectiveSpace κ) :
    e.1 ⊗ₖ f.1 * e.1 ⊗ₖ f.1 = e.1 ⊗ₖ f.1 ∧ (e.1 ⊗ₖ f.1)ᴴ = e.1 ⊗ₖ f.1 ∧ (e.1 ⊗ₖ f.1).trace = 1 := by
  simp [← mul_kronecker_mul, conjTranspose_kronecker, trace_kronecker, e.2, f.2]

def segre : C(ComplexProjectiveSpace ι × ComplexProjectiveSpace κ, ComplexProjectiveSpace (ι × κ)) := ⟨fun e => ⟨e.1.1 ⊗ₖ e.2.1, segre_aux _ _⟩, by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  exact (continuous_fst.subtype_val.matrix_elem i.1 j.1).mul (continuous_snd.subtype_val.matrix_elem i.2 j.2)⟩

theorem segre_proj (v : Sph ι) (w : Sph κ) : segre (proj v, proj w) = proj (tens v fun _ => w) := by
  ext i j; simp [segre, proj_val, tens, vecMulVec_apply]; ring

theorem ln_segre_eq_mul (e : C(X, ComplexProjectiveSpace ι)) (e' : C(X, ComplexProjectiveSpace κ)) : ln (segre.comp (e.prodMk e')) = ln e * ln e' := by
  simp only [ln_eq_cls_mat]
  exact cls_kronecker (e := mat (fun x => (e x).1) (by fun_prop)) (f := mat (fun x => (e' x).1) (by fun_prop)) _ _ _

theorem hopf_pow : (hopf ι - 1) ^ Fintype.card ι = 0 := by
  have hc (i j : ι) : Continuous fun e : ComplexProjectiveSpace ι => e.1 i j := continuous_subtype_val.matrix_elem i j
  have hn (e : ComplexProjectiveSpace ι) : ∃ i, e.1 i i ≠ 0 := by
    by_contra! h
    simpa [trace, h] using e.2.2.2
  refine Eq.trans (by simp) (prod_eq_zero (fun i => ⋂ j, {e : ComplexProjectiveSpace ι | ‖e.1 j j‖ ≤ ‖e.1 i i‖})
    (fun i => isClosed_iInter fun j => isClosed_le (hc j j).norm (hc i i).norm) (fun e => ?_) (fun _ => hopf ι - 1) fun i => ?_)
  · have := (hn e).nonempty
    simpa using Finite.exists_max fun i => ‖e.1 i i‖
  rw [map_sub, map_one, sub_eq_zero]
  refine ln_eq_one_of_section ⟨fun e j => e.1.1 j i, continuous_pi fun j => (hc j i).comp continuous_subtype_val⟩ fun ⟨e, he⟩ => ?_
  obtain ⟨j, hj⟩ := hn e
  have := (norm_pos_iff.2 hj).trans_le (Set.mem_iInter.1 he j)
  obtain ⟨v, rfl⟩ := proj_surjective e
  exact ⟨v, star (v.1 i), right_ne_zero_of_mul (norm_pos_iff.1 this), rfl, funext fun j => mul_comm _ _⟩

theorem ln_sub_one_pow_card_eq_zero (e : C(X, ComplexProjectiveSpace ι)) : (ln e - 1) ^ Fintype.card ι = 0 := by
  simpa [ln] using congrArg (pull e) hopf_pow

theorem exists_nontorsion (M : ℕ) : ∃ (ι : Type) (_ : Fintype ι), ∀ c : ℤ, c * (hopf ι - 1) ^ M = 0 → c = 0 := by
  induction M with
  | zero =>
    refine ⟨Unit, inferInstance, fun c h => (point (X := Unit)).1 ?_⟩
    simpa using congrArg (pull (.const Unit (proj one))) h
  | succ M ih =>
    obtain ⟨ι, _, ih⟩ := ih
    refine ⟨ι × Fin 2, inferInstance, fun c h => ?_⟩
    have key {R : Type} [CommRing R] (q H : R) (h : (H - 1) ^ 2 = 0) :
        (q * H - 1) ^ (M + 1) = (q - 1) ^ (M + 1) + (M + 1) * (q - 1) ^ M * q * (H - 1) := by
      obtain ⟨k, hk⟩ := Polynomial.powAddExpansion (q - 1) (q * (H - 1)) (M + 1)
      rw [show q * H - 1 = q - 1 + q * (H - 1) by ring, hk, mul_pow, h]
      simp [mul_assoc]
    have hs : pull segre (hopf (ι × Fin 2)) = ln .fst * ln .snd := ln_segre_eq_mul .fst .snd
    replace h := congrArg (pull segre) h
    rw [map_mul, map_pow, map_sub, map_one, map_zero, map_intCast, hs, key _ _ (ln_sub_one_pow_card_eq_zero (ι := Fin 2) _)] at h
    have := @(bott (ComplexProjectiveSpace ι)).1 (c * (hopf ι - 1) ^ (M + 1), (c * (M + 1) : ℤ) * (hopf ι - 1) ^ M * hopf ι) (0, 0) (by
      simp only [ln] at h
      simp only [map_mul, map_pow, map_sub, map_one, map_zero, map_intCast]
      push_cast
      linear_combination h)
    have hu : IsUnit (hopf ι) := by simpa using IsNilpotent.isUnit_add_one ⟨_, hopf_pow (ι := ι)⟩
    exact (mul_eq_zero.1 (ih _ (hu.mul_left_eq_zero.1 (congrArg Prod.snd this)))).resolve_right (by omega)

open Polynomial in
theorem exists_faithful (M : ℕ) : ∃ (ι : Type) (_ : Fintype ι), ∀ f : Polynomial ℤ, aeval (hopf ι) f = 0 → (.X - 1) ^ M ∣ f := by
  obtain ⟨ι, _, h⟩ := exists_nontorsion M
  refine ⟨ι, ‹_›, fun f hf => ?_⟩
  suffices ∀ j ≤ M, (.X - 1) ^ j ∣ f from this M le_rfl
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨g, rfl⟩ := ih (by omega)
    refine mul_dvd_mul_left _ ((dvd_iff_isRoot (a := 1)).2 (eq_zero_of_pow_eq_zero (h (_ ^ Fintype.card ι) ?_)))
    have h₁ := pow_dvd_pow_of_dvd (_root_.map_dvd (aeval (hopf ι)) (dvd_sub_comm.1 (X_sub_C_dvd_sub_C_eval (a := 1) (p := g))))
      (Fintype.card ι)
    simp only [map_sub, map_one, aeval_X, hopf_pow, zero_dvd_iff, aeval_C, algebraMap_int_eq, Int.coe_castRingHom] at h₁
    have h₂ := sub_dvd_pow_sub_pow ((g.eval 1 : ℤ) : K (ComplexProjectiveSpace ι)) ((g.eval 1 : ℤ) - aeval (hopf ι) g) (Fintype.card ι)
    rw [h₁, sub_zero, sub_sub_cancel] at h₂
    rw [← zero_dvd_iff, ← hf, mul_comm]
    simpa using mul_dvd_mul h₂ (pow_dvd_pow (hopf ι - 1) (show j ≤ M by omega))

end ArtinAllFields.ComplexKTheory.IndexCongruence
