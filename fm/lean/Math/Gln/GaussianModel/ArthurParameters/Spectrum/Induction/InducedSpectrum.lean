import Gln.GaussianModel.ArthurParameters.Spectrum.Induction.HeckeNormCriterion

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Spectrum.Induce
open MeasureTheory Filter Topology
open scoped ENNReal NNReal
variable {A B H X ι : Type} [Group A] [Group B] [Group H] [MulAction H X] [MeasurableSpace X] (J R : Subgroup A) (J' : Subgroup B)
  (t : (ι → ℤ) → A) (iw : A → ι → ℤ) (f : A → ℂ) (f' : B → ℂ) (pr : R →* B) (π : B →* H) (τ : R →* H) (m : Measure X) (𝒩 : (A → X → ℂ) → ℝ≥0∞)

def cell (x : A) := DoubleCoset.mk R J x

local notation "cls" => cell J R

structure IsIwasawaMultiplicative : Prop where
  add (μ ν) : t (μ + ν) = t μ * t ν
  normal (μ) : ∀ ρ ∈ R, t μ * ρ * (t μ)⁻¹ ∈ R
  right : RightInv J f
  decomp (x) : ∃ u ∈ R, ∃ k ∈ J, u * t (iw x) * k = x ∧ ∀ y, iw (u * t (iw x) * y) = iw x + iw y ∧ f (u * t (iw x) * y) = f x * f y

structure IsInduced (F : A → X → ℂ) : Prop where
  measurable (x) : Measurable (F x)
  right (η) : RightInv J (F · η)
  left (ρ : R) (x η) : F (ρ * x) (τ ρ • η) = F x η

structure IsCentral (z : A) : Prop where
  down (ρ : R) : z⁻¹ * ρ * z ∈ J → pr ρ ∈ J'
  up : ∀ k ∈ J', ∃ ρ, pr ρ = k ∧ z⁻¹ * ρ * z ∈ J
  wave (ρ : R) : f (ρ * z) = f z * f' (pr ρ)
  ne : f z ≠ 0
  norm (F) : IsInduced J R (π.comp pr) F → (∀ x η, cls x ≠ cls z → F x η = 0) → ‖f z‖ₑ ^ 2 * 𝒩 F = ∫⁻ η, ‖F z η‖ₑ ^ 2 ∂m

structure IsKernel (K : (A → ℂ) → A → ℂ) : Prop where
  finite (x) : IsFinite (K · x)
  right {F} : RightInv J F → RightInv J (K F)
  left (ρ : R) (F : A → ℂ) (x) : K (fun y => F (ρ * y)) x = K F (ρ * x)

local instance decEqCell : DecidableEq (DoubleCoset.Quotient (R : Set A) J) := Classical.decEq _

def cut (o : DoubleCoset.Quotient (R : Set A) J) (F : A → ℂ) (x : A) : ℂ := if cls x = o then F x else 0

variable {J R J' t iw f f' pr π τ m 𝒩} {ℓ : (A → ℂ) → ℂ} {K K' : (A → ℂ) → A → ℂ} {z : A}

theorem cls_left {ρ} (h : ρ ∈ R) (x) : cls (ρ * x) = cls x := ((DoubleCoset.eq ..).2 ⟨ρ, h, 1, one_mem _, by simp⟩).symm
theorem cls_right {k} (h : k ∈ J) (x) : cls (x * k) = cls x := ((DoubleCoset.eq ..).2 ⟨1, one_mem _, k, h, by simp⟩).symm

theorem isKernel_cut (o) : IsKernel J R (cut J R o) where
  finite x := by simpa [cut] using (IsFinite.eval x).mul (if cls x = o then 1 else 0)
  right r x k h := by simp only [cut, cls_right h, r x k h]
  left ρ F x := by simp only [cut, cls_left ρ.2]

theorem IsHecke.isKernel (h : IsHecke J ℓ) : IsKernel J R (conv ℓ) := ⟨fun _ => h.1.comp fun _ => .eval _, h.rightInv, by simp [conv, mul_assoc]⟩

theorem IsKernel.comp (p : IsKernel J R K) (q : IsKernel J R K') : IsKernel J R (K ∘ K') :=
  ⟨fun x => (p.1 x).comp q.1, p.right ∘ q.right, fun ρ F x => (congrArg (K · x) (funext (q.left ρ F))).trans (p.left ..)⟩

theorem IsInduced.map {F : A → X → ℂ} (h : IsInduced J R τ F) (p : IsKernel J R K) : IsInduced J R τ fun x η => K (F · η) x :=
  ⟨fun x => (p.1 x).measurable h.1, fun η => p.right (h.right η), fun ρ x η => by simp only [← p.left, h.left]⟩

namespace IsIwasawaMultiplicative
variable (W : IsIwasawaMultiplicative J R t iw f)
include W

theorem cls_mul (μ) {x y} : cls (t μ * x) = cls (t μ * y) ↔ cls x = cls y := by
  have key (μ) {x y} (e : cls x = cls y) : cls (t μ * x) = cls (t μ * y) := by
    obtain ⟨ρ, p, k, q, rfl⟩ := (DoubleCoset.eq ..).1 e
    exact (DoubleCoset.eq ..).2 ⟨_, W.normal μ ρ p, k, q, by group⟩
  exact ⟨fun e => by simpa [← mul_assoc, ← W.add, show t 0 = 1 by simpa using W.add 0 0] using key (-μ) e, key μ⟩

theorem class_torus_iwasawa (x) : cls (t (iw x)) = cls x :=
  let ⟨u, p, k, q, e, _⟩ := W.decomp x
  (DoubleCoset.eq ..).2 ⟨u, p, k, q, e.symm⟩

variable (h : IsHecke J ℓ)
include h

theorem conv_eq : conv ℓ f = (ℓ f * f ·) := funext fun x => by
  obtain ⟨u, p, k, q, e, mul⟩ := W.decomp x
  conv_lhs => rw [← e, h.rightInv W.right _ k q]
  simp only [conv, mul, h.1.map_mul, mul_comm (ℓ f)]

theorem conv_cut (κ μ) : cut J R (cls (t κ)) (conv ℓ (cut J R (cls (t (κ + μ))) f)) = (ℓ (cut J R (cls (t μ)) f) * cut J R (cls (t κ)) f ·) := by
  ext x
  rw [cut, cut]
  split_ifs with same; swap; · simp
  obtain ⟨u, p, k, q, e, mul⟩ := W.decomp x
  rw [← W.class_torus_iwasawa x, ← W.cls_mul μ, ← W.add, ← W.add, add_comm μ, add_comm μ, W.add] at same
  conv_lhs => rw [← e, h.rightInv ((isKernel_cut _).right W.right) _ k q]
  rw [mul_comm (ℓ _), ← h.1.map_mul]
  refine congrArg ℓ (funext fun y => ?_)
  rw [cut, (mul y).2]
  simp only [mul_assoc, cls_left p, ← same, W.cls_mul, cut, mul_ite, mul_zero]

theorem norm_le_of_parts [Fintype ι] {π : A →* H} [MeasurableConstSMul H X]
    (parts : ∀ ℓ (c : ℝ≥0), IsHecke J ℓ → NormLe J π m ℓ c → ∀ μ, ‖ℓ (cut J R (cls (t μ)) f)‖ ≤ c) {c : ℝ≥0} (le : NormLe J π m ℓ c) : ‖ℓ f‖ ≤ c := by
  classical
  let Reach (ℓ : (A → ℂ) → ℂ) (M : ℕ) := ∀ F, RightInv J F → (∀ y, (∀ i, (iw y i).natAbs ≤ M) → F y = 0) → ℓ F = 0
  obtain ⟨M, reach⟩ : ∃ M, Reach ℓ M := by
    obtain ⟨I, _, z, y, e⟩ := h.1
    obtain ⟨M, le⟩ := Finite.exists_le fun p : I × ι => (iw (y p.1) p.2).natAbs
    exact ⟨M, fun F _ z => by simp [e, fun j => z (y j) fun i => le (j, i)]⟩
  have power (n : ℕ) (pos : 1 ≤ n) : ∃ L, IsHecke J L ∧ L f = ℓ f ^ n ∧ NormLe J π m L ↑(c ^ n) ∧ Reach L (n * M) := by
    induction n, pos using Nat.le_induction with
    | base => exact ⟨ℓ, h, by simp, by simpa, by simpa⟩
    | succ n _ ih =>
      obtain ⟨L, p, e, b, r⟩ := ih
      refine ⟨_, p.comp h, by simp only [W.conv_eq h, p.1.map_mul, e, pow_succ'], fun φ q => ?_, fun F q z => r _ (h.rightInv q) fun x near => ?_⟩
      · grw [act_comp, b _ (q.act h), le φ q]
        simp [pow_succ _ n, mul_pow, mul_assoc]
      obtain ⟨u, -, k, hk, e, mul⟩ := W.decomp x
      rw [← e, h.rightInv q _ k hk]
      refine reach _ (q.left _) fun y small => z _ fun i => ?_
      rw [(mul y).1, add_one_mul]
      exact (Int.natAbs_add_le _ _).trans (add_le_add (near i) (small i))
  have bound (n : ℕ) (pos : 1 ≤ n) : ‖ℓ f‖ ^ n ≤ ((2 * M + 1) * n : ℕ) ^ Fintype.card ι * c ^ n := by
    obtain ⟨L, p, e, b, r⟩ := power n pos
    let S := (Fintype.piFinset fun _ : ι => Finset.Icc (-(n * M : ℕ) : ℤ) (n * M : ℕ)).image fun μ => cls (t μ)
    have := r (fun x => f x - ∑ o ∈ S, cut J R o f x) (fun x k q => by simp only [cut, cls_right q, W.right x k q]) fun y near => by
      simp [cut, show cls y ∈ S from Finset.mem_image.2 ⟨_, Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (by have := near i; omega), W.class_torus_iwasawa y⟩]
    rw [p.1.map_sub, sub_eq_zero, p.1.map_sum, e] at this
    rw [← norm_pow, this, ← Nat.cast_pow, ← nsmul_eq_mul]
    refine (norm_sum_le _ _).trans ((S.sum_le_card_nsmul (fun o => ‖L (cut J R o f)‖) _ (Finset.forall_mem_image.2 fun μ _ => parts L _ p b μ)).trans
      (nsmul_le_nsmul_left (c ^ n).2 (Finset.card_image_le.trans ?_)))
    rw [Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ]
    exact Nat.pow_le_pow_left (by lia) _
  by_contra! lt
  have pos := c.coe_nonneg.trans_lt lt
  obtain ⟨n, big, small⟩ := ((eventually_ge_atTop 1).and (((tendsto_pow_const_mul_const_pow_of_lt_one (Fintype.card ι) (by positivity)
    ((div_lt_one pos).2 lt)).const_mul ((2 * M + 1 : ℝ) ^ Fintype.card ι)).eventually_lt_const (u := 1) (by simp))).exists
  rw [div_pow, ← mul_assoc, ← mul_div_assoc, div_lt_one (by positivity), ← mul_pow] at small
  exact small.not_ge (by simpa using bound n big)

end IsIwasawaMultiplicative

theorem IsCentral.exists_extension (Z : IsCentral J R J' f f' pr π m 𝒩 z) (r : RightInv J f) (r' : RightInv J' f') :
    ∃ e : (B → ℂ) → A → ℂ, (∀ x, IsFinite (e · x)) ∧ (∀ ψ x, cls x ≠ cls z → e ψ x = 0) ∧ cut J R (cls z) f = (f z * e f' ·) ∧
      ∀ ψ, RightInv J' ψ → RightInv J (e ψ) ∧ e ψ z = ψ 1 ∧ ∀ (ρ : R) x, e ψ (ρ * x) = e (fun y => ψ (pr ρ * y)) x := by
  have ex (x : A) : ∃ y, ∀ ψ : B → ℂ, RightInv J' ψ → ∀ ρ : R, ∀ k ∈ J, x = ρ * z * k → ψ y = ψ (pr ρ) := by
    by_cases! h : ∃ ρ : R, ∃ k ∈ J, x = ρ * z * k
    swap; · exact ⟨1, fun _ _ ρ k p e => (h ρ k p e).elim⟩
    obtain ⟨σ, j, p, rfl⟩ := h
    refine ⟨pr σ, fun ψ r ρ k q e => ?_⟩
    have : z⁻¹ * ↑(ρ⁻¹ * σ) * z = k * j⁻¹ := by rw [eq_inv_mul_of_mul_eq e.symm]; simp [mul_assoc]
    exact Eq.trans (by simp) (r (pr ρ) _ (Z.down (ρ⁻¹ * σ) (this ▸ mul_mem q (inv_mem p))))
  choose y eq using ex
  have val {ψ} (r : RightInv J' ψ) (ρ : R) {k} (p : k ∈ J) : cut J R (cls z) (ψ ∘ y) (ρ * z * k) = ψ (pr ρ) :=
    (ite_eq_left (by rw [cls_right p, cls_left ρ.2])).trans (eq _ ψ r ρ k p rfl)
  have cases (x) : cls x ≠ cls z ∨ ∃ ρ : R, ∃ k ∈ J, x = ρ * z * k := (em' _).imp_right fun e => by simpa using (DoubleCoset.eq ..).1 e.symm
  refine ⟨fun ψ => cut J R (cls z) (ψ ∘ y), fun x => ((isKernel_cut _).1 x).comp fun _ => .eval _, fun _ _ => (ite_eq_right ·), funext fun x => ?_,
    fun ψ r => ⟨fun x j q => ?_, by simpa using val r 1 (one_mem _), fun σ x => ?_⟩⟩ <;> obtain ne | ⟨ρ, k, p, rfl⟩ := cases x
  · simp [cut, ne]
  · simp only [val r' ρ p]
    simp [cut, cls_right p, cls_left ρ.2, r _ k p, Z.wave]
  · simp [cut, cls_right q, ne]
  · simp only [mul_assoc _ k, val r ρ p, val r ρ (mul_mem p q)]
  · simp [cut, cls_left σ.2, ne]
  · simp only [val (r.left _) ρ p]
    simpa [mul_assoc] using val r (σ * ρ) p

variable [MeasurableConstSMul H X] (bound : ∀ ℓ c, IsHecke J' ℓ → NormLe J' π m ℓ c → ‖ℓ f'‖ₑ ≤ c) (r' : RightInv J' f')
include bound r'

theorem IsKernel.enorm_le (p : IsKernel J R K) (r : RightInv J f) {y} (Y : IsCentral J R J' f f' pr π m 𝒩 y) (Z : IsCentral J R J' f f' pr π m 𝒩 z)
    (supp : ∀ F x, cls x ≠ cls y → K F x = 0) {c} (le : ∀ F, IsInduced J R (π.comp pr) F → 𝒩 (fun x η => K (F · η) x) ≤ c ^ 2 * 𝒩 F) :
    ‖K (cut J R (cls z) f) y‖ₑ ≤ c * ‖f y‖ₑ := by
  obtain ⟨e, fin, zero, wave, h⟩ := Z.exists_extension r r'
  rw [wave, (p.1 y).map_mul]
  refine bound (fun ψ => f z * K (e ψ) y) _ (.mul ⟨(p.1 y).comp fin, fun {ψ} r k q => ?_⟩ _) fun φ q => ?_
  · obtain ⟨ρ, rfl, mem⟩ := Y.up k q
    rw [← funext ((h ψ r).2.2 ρ), p.left]
    simpa [mul_assoc] using p.right (h ψ r).1 y _ mem
  replace h (η) := h _ (q.rightInv η)
  have i : IsInduced J R (π.comp pr) fun x η => e (fun y => φ (π y⁻¹ • η)) x :=
    ⟨fun x => (fin x).measurable fun _ => q.1.comp (measurable_const_smul _), fun η => (h η).1, fun ρ x η => ((h _).2.2 ρ x).trans (by simp [mul_smul])⟩
  have a := Y.norm _ (i.map p) fun _ _ => supp _ _
  have b := Z.norm _ i fun _ _ => zero _ _
  simp only [fun η => (h η).2.1, inv_one, map_one, one_smul] at b
  simp only [act, enorm_mul, mul_pow]
  grw [lintegral_const_mul' _ _ (by simp), ← a, ← b, le _ i]
  exact le_of_eq (by ring)

theorem IsIwasawaMultiplicative.enorm_part_le (W : IsIwasawaMultiplicative J R t iw f) (h : IsHecke J ℓ) (mono : ∀ F F', (∀ x η, ‖F x η‖ₑ ≤ ‖F' x η‖ₑ) → 𝒩 F ≤ 𝒩 F') {c}
    (le : ∀ F, IsInduced J R (π.comp pr) F → 𝒩 (fun x η => conv ℓ (F · η) x) ≤ c ^ 2 * 𝒩 F) {κ μ} {n : ℕ} (ne : n ≠ 0)
    (Y : IsCentral J R J' f f' pr π m 𝒩 (t κ)) (Z : IsCentral J R J' f f' pr π m 𝒩 z) (same : cls (t (κ + n • μ)) = cls z) :
    ‖ℓ (cut J R (cls (t μ)) f)‖ₑ ≤ c := by
  have less (o) (F : A → X → ℂ) : 𝒩 (fun x η => cut J R o (F · η) x) ≤ 𝒩 F := mono _ _ fun x η => by unfold cut; split_ifs <;> simp
  have chain (n : ℕ) (κ) : ∃ K, IsKernel J R K ∧ (∀ F x, cls x ≠ cls (t κ) → K F x = 0) ∧
      (∀ F, IsInduced J R (π.comp pr) F → 𝒩 (fun x η => K (F · η) x) ≤ (c ^ n) ^ 2 * 𝒩 F) ∧
      K (cut J R (cls (t (κ + n • μ))) f) = (ℓ (cut J R (cls (t μ)) f) ^ n * cut J R (cls (t κ)) f ·) := by
    clear Y Z same
    induction n generalizing κ with
    | zero => exact ⟨_, isKernel_cut (cls (t κ)), fun _ _ => (ite_eq_right ·), fun F _ => by simpa using less _ F, by ext; simp +contextual [cut]⟩
    | succ n ih =>
      obtain ⟨K, p, -, b, e⟩ := ih (κ + μ)
      have q := (isKernel_cut (cls (t κ))).comp h.isKernel
      refine ⟨_, q.comp p, fun _ _ => (ite_eq_right ·), fun F i => (less _ _).trans ((le _ (i.map p)).trans ?_), funext fun x => ?_⟩
      · grw [b F i]
        exact le_of_eq (by ring)
      · rw [Function.comp_apply, succ_nsmul', ← add_assoc, e, (q.1 x).map_mul, Function.comp_apply, W.conv_cut h, pow_succ, mul_assoc]
  obtain ⟨K, p, supp, b, e⟩ := chain n κ
  have := p.enorm_le bound r' W.right Y Z supp b
  simp only [← same, e] at this
  rwa [cut, ite_eq_left rfl, enorm_mul, ENNReal.mul_le_mul_iff_left (by simpa using Y.ne) (by simp), enorm_pow, ENNReal.pow_le_pow_left_iff ne] at this

end ArthurParameters.Spectrum.Induce
