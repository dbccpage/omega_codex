import Gln.GaussianModel.FiniteCovers.Defs
import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.RepresentationOperations.UnitarySpectra
import Gln.GaussianModel.RankTwo.Automorphic.Covers.Curve.InducedRepresentations

noncomputable section
namespace FiniteCoverTheory.Join
open GaussianFoundations Filter Automorphic Polynomial
open LanglandsGroupTheory.Forms (powerSum)
open Motives.Arithmetic (eq_of_power_sums)
open scoped ComplexConjugate

variable {Z : Flow} (R : Rep Z) {z : Z} {α : ℂ} {Λ : Local Z} {a : ℕ}

def size (a : ℕ) (z : Z) : ℝ := Real.exp (a * Z.pos z / 2)

theorem size_pow (z : Z) (n : ℕ) : size a (z ^ n) = size a z ^ n := by
  rw [size, size, ← Real.exp_nat_mul, Z.pos_pow]; congr 1; ring

theorem size_conj (g z : Z) : size a (g * z * g⁻¹) = size a z := by simp [size, Z.pos_mul]

theorem size_eq {x : ℝ} (p : 0 < x) (h : Z.pos z = Real.log x) : size a z = √x ^ a := by
  rw [size, h, mul_div_assoc, Real.exp_nat_mul, Real.exp_half, Real.exp_log p]

theorem theta_of_mem (m : z ∈ R.H) : R.Θ z = (size R.a z : ℂ) • (R.ρ ⟨z, m⟩).1 := dite_eq_left m

theorem theta_of_notMem (m : z ∉ R.H) : R.Θ z = 0 := dite_eq_right m

theorem tr_of_mem (m : z ∈ R.H) : R.tr z = size R.a z * (R.ρ ⟨z, m⟩).1.trace := by
  rw [Rep.tr, theta_of_mem R m, Matrix.trace_smul, smul_eq_mul]

theorem tr_of_notMem (m : z ∉ R.H) : R.tr z = 0 := by rw [Rep.tr, theta_of_notMem R m, Matrix.trace_zero]

theorem theta_pow (m : z ∈ R.H) (n : ℕ) : R.Θ (z ^ n) = R.Θ z ^ n := by
  rw [theta_of_mem R m, theta_of_mem R (pow_mem m n), _root_.smul_pow, size_pow, Complex.ofReal_pow, ← SubmonoidClass.coe_pow, ← map_pow]; rfl

theorem tr_pow (m : z ∈ R.H) (n : ℕ) : R.tr (z ^ n) = powerSum (R.Θ z).charpoly.roots n := by
  rw [Rep.tr, theta_pow R m, Motives.Induction.trace_pow]; rfl

theorem tr_one : R.tr 1 = R.d := by rw [← pow_zero 1, Rep.tr, theta_pow R (one_mem _)]; simp

theorem isChar_trace : IsChar R.d fun x : R.H => (R.ρ x).1.trace :=
  ⟨(Submonoid.subtype _).comp R.ρ.toMonoidHom, continuous_subtype_val.comp R.ρ.continuous, fun x => (R.ρ x).2, fun _ => rfl⟩

theorem tr_conj {g} (m : g ∈ R.H) (z) : R.tr (g * z * g⁻¹) = R.tr z := by
  by_cases h : z ∈ R.H
  · rw [tr_of_mem R h, tr_of_mem R (mul_mem (mul_mem m h) (inv_mem m)), size_conj]
    exact congrArg _ ((isChar_trace R).map_conj ⟨z, h⟩ ⟨g, m⟩)
  · rw [tr_of_notMem R h, tr_of_notMem R (by rwa [mul_mem_cancel_right (inv_mem m), mul_mem_cancel_left m])]

theorem roots_smul {n : Type} [Fintype n] [DecidableEq n] (c : ℂ) (A : Matrix n n ℂ) : (c • A).charpoly.roots = A.charpoly.roots.map (c * ·) :=
  eq_of_power_sums fun k => by
    rw [← Motives.Induction.trace_pow, _root_.smul_pow, Matrix.trace_smul, Motives.Induction.trace_pow]
    simp [mul_pow, Multiset.sum_map_mul_left]

theorem norm_unitary_root {d} {A : Matrix.unitaryGroup (Fin d) ℂ} (h : α ∈ A.1.charpoly.roots) : ‖α‖ = 1 := by
  have := (LanglandsGroupTheory.Forms.isSpectrum_roots (Matrix.unitaryGroup (Fin d) ℂ).subtype continuous_subtype_val (·.2)).norm_eq (g := A) (z := α)
  rw [Submonoid.subtype_apply] at this
  exact this h

open scoped ComplexOrder in
theorem eq_one_of_trace_card {n : Type} [Fintype n] [DecidableEq n] {A : Matrix.unitaryGroup n ℂ} (h : A.1.trace = Fintype.card n) : A = 1 :=
  Subtype.ext <| sub_eq_zero.1 <| Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 <| by
    simp [mul_sub, sub_mul, show A.1.conjTranspose * A.1 = 1 from A.2.1, h]

theorem eq_one_of_trace {d} {A : Matrix.unitaryGroup (Fin d) ℂ} (h : A.1.trace = d) : A = 1 := eq_one_of_trace_card (by simpa)

theorem roots_of_mem (m : z ∈ R.H) : (R.Θ z).charpoly.roots = (R.ρ ⟨z, m⟩).1.charpoly.roots.map ((size R.a z : ℂ) * ·) := by
  rw [theta_of_mem R m, roots_smul]

theorem roots_pow (m : z ∈ R.H) (n : ℕ) : (R.Θ (z ^ n)).charpoly.roots = (R.Θ z).charpoly.roots.map (· ^ n) := eq_of_power_sums fun k => by
  refine (tr_pow R (pow_mem m n) k).symm.trans ?_
  rw [← pow_mul, tr_pow R m]
  simp [powerSum, pow_mul]

theorem norm_root (m : z ∈ R.H) (h : α ∈ (R.Θ z).charpoly.roots) : ‖α‖ = size R.a z := by
  rw [roots_of_mem R m, Multiset.mem_map] at h
  obtain ⟨x, h, rfl⟩ := h
  rw [norm_mul, norm_unitary_root h, mul_one]
  exact Complex.norm_of_nonneg (Real.exp_pos _).le

theorem root_of_notMem (m : z ∉ R.H) (h : α ∈ (R.Θ z).charpoly.roots) : α = 0 := by
  rw [theta_of_notMem R m, Matrix.charpoly_zero] at h
  exact eq_zero_of_pow_eq_zero (n := R.d) (by simpa only [IsRoot, eval_pow, eval_X, Fintype.card_fin] using isRoot_of_mem_roots h)

def monomials (a : ℕ) : AddSubmonoid (ℂˣ → ℂ) where
  carrier := {f | ∃ (d : ℕ) (h : Fin d → ℕ), (∀ i, h i ≤ a) ∧ ∀ u, f u = ∑ i, u.1 ^ h i * conj u.1 ^ (a - h i)}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := fun ⟨_, h, l, e⟩ ⟨_, h', l', e'⟩ =>
    ⟨_, Fin.append h h', Fin.addCases (by simpa) (by simpa), by simp [e, e', Fin.sum_univ_add]⟩

theorem star_mem_monomials {f} : f ∈ monomials a → star f ∈ monomials a := fun ⟨d, h, l, e⟩ =>
  ⟨d, (a - h ·), by simp, by simp [e, Nat.sub_sub_self (l _), mul_comm]⟩

theorem isAlgebraic_iff {ι} : R.IsAlgebraic ι ↔ ∀ g, (fun u => R.tr (g * ι u * g⁻¹)) ∈ monomials R.a := by
  refine forall_congr' fun g => ⟨fun h => ⟨_, h⟩, fun ⟨d, h, l, e⟩ => ?_⟩
  obtain rfl : R.d = d := by simpa [tr_one] using e 1
  exact ⟨h, l, e⟩

structure IsInduced (R' : Rep Z) : Prop where
  real : R'.IsReal
  weight : R'.a = R.a
  tr : ∃ s : Multiset Z, (∃ g ∈ s, g ∈ R.H) ∧ ∀ z, R'.tr z = (s.map fun g => R.tr (g * z * g⁻¹) + conj (R.tr (g * z * g⁻¹))).sum

theorem exists_induced : ∃ R', IsInduced R R' := by
  have := Curve.finite_cosets (H := R.H.1) R.H.isOpen
  let _ := Fintype.ofFinite (Z ⧸ R.H.1)
  obtain ⟨σ, -, char, -⟩ := Curve.exists_induced (H := R.H.1) R.H.isOpen ((Submonoid.subtype _).comp R.ρ.toMonoidHom)
    (continuous_subtype_val.comp R.ρ.continuous) (fun g => congrArg Subtype.val (map_inv R.ρ g)) fun t => congrArg Subtype.val (R.ρ_real t _)
  have c : IsChar _ σ.char := Automorphic.isChar_trace σ.hom σ.continuous fun g => by
    rw [Matrix.mem_unitaryGroup_iff, ← σ.unitary, ← map_mul, mul_inv_cancel, map_one]
  have sum (z) : size R.a z * σ.char z = ∑ c : Z ⧸ R.H.1, R.tr (c.out⁻¹ * z * c.out) := by
    rw [char, ind, finsum_eq_sum_of_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with h
    · rw [tr_of_mem R h, ← size_conj c.out⁻¹ z, inv_inv]; rfl
    · rw [tr_of_notMem R h, mul_zero]
  obtain ⟨ρ, cont, unitary, tr⟩ := c.add c.star
  have one (t) : (⟨_, unitary (Z.real t)⟩ : Matrix.unitaryGroup _ ℂ) = 1 := eq_one_of_trace (by simp [tr, Zeros.URep.char, σ.real])
  let R' : Rep Z := ⟨⊤, _, ⟨(ρ.codRestrict _ unitary).comp (Subgroup.subtype _), (cont.comp continuous_subtype_val).subtype_mk _⟩,
    fun t _ => one t, R.a⟩
  have e (z) : R'.tr z = size R.a z * σ.char z + conj (size R.a z * σ.char z) := by
    rw [map_mul, Complex.conj_ofReal, ← mul_add]
    exact (tr_of_mem R' trivial).trans (congrArg _ (tr z))
  refine ⟨R', ⟨fun _ => trivial, fun z => by rw [e, Complex.add_conj, Complex.ofReal_im]⟩, rfl,
    Finset.univ.val.map fun c : Z ⧸ R.H.1 => c.out⁻¹, ⟨_, Multiset.mem_map_of_mem _ (Finset.mem_univ_val ((1 : Z) : Z ⧸ R.H.1)), ?_⟩, fun z => ?_⟩
  · simpa using QuotientGroup.eq.1 (QuotientGroup.out_eq' ((1 : Z) : Z ⧸ R.H.1))
  · rw [e, sum]; simp [Finset.sum_add_distrib]

namespace IsInduced
variable {R} {R' : Rep Z} (h : IsInduced R R')
include h

theorem isAlgebraic {ι} (k : R.IsAlgebraic ι) : R'.IsAlgebraic ι := by
  obtain ⟨s, -, e⟩ := h.tr
  rw [isAlgebraic_iff] at k ⊢
  intro x
  simp only [e, h.weight]
  clear e
  induction s using Multiset.induction with
  | empty => exact zero_mem _
  | cons g s i =>
    convert add_mem (add_mem (k (g * x)) (star_mem_monomials (k (g * x)))) i using 1
    ext u; simp [mul_assoc]

theorem exists_pow : ∃ n > 0, ∀ z ∈ R.H, ∀ α ∈ (R.Θ z).charpoly.roots, α ^ (n : ℕ) ∈ (R'.Θ (z ^ n)).charpoly.roots := by
  obtain ⟨s, ⟨x, i, j⟩, e⟩ := h.tr
  have := Curve.finite_cosets (H := R.H.1) R.H.isOpen
  have := R.H.1.finiteIndex_of_finite_quotient
  refine ⟨R.H.1.normalCore.index, Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero, fun z m α r => ?_⟩
  have core : ∀ g, g * _ * g⁻¹ ∈ R.H := R.H.1.normalCore.pow_index_mem z
  generalize R.H.1.normalCore.index = n at core
  let t (g : Z) := (R.Θ (g * z ^ n * g⁻¹)).charpoly.roots
  have first : t x = (R.Θ z).charpoly.roots.map (· ^ n) := eq_of_power_sums fun k => by
    refine (tr_pow R (core x) k).symm.trans ?_
    rw [conj_pow, tr_conj R j, ← pow_mul, tr_pow R m]
    simp [powerSum, pow_mul]
  have all : (R'.Θ (z ^ n)).charpoly.roots = s.bind fun g => t g + (t g).map conj := eq_of_power_sums fun k => by
    refine (tr_pow R' (h.real.mem _) k).symm.trans ?_
    rw [e, Multiset.map_bind, Multiset.sum_bind]
    refine congrArg _ (Multiset.map_congr rfl fun g _ => ?_)
    rw [← conj_pow, tr_pow R (core g)]
    simp [powerSum, t, map_multiset_sum]
  exact all ▸ Multiset.mem_bind.2 ⟨x, i, Multiset.mem_add.2 (.inl (first ▸ Multiset.mem_map_of_mem _ r))⟩

theorem forall_roots {P : ℂ → Prop} {p} (zero : P 0) (root : ∀ α, ∀ n > 0, P (α ^ (n : ℕ)) → P α)
    (k : ∀ z, Λ.IsPower p z → ∀ α ∈ (R'.Θ z).charpoly.roots, P α) : ∀ z, Λ.IsPower p z → ∀ α ∈ (R.Θ z).charpoly.roots, P α := by
  rintro z ⟨r, pos, c⟩ α m
  obtain ⟨n, l, e⟩ := h.exists_pow
  by_cases i : z ∈ R.H
  · exact root α n l (k _ ⟨r * n, mul_pos pos l, pow_mul (Λ.cls p) r n ▸ c.pow n⟩ _ (e z i α m))
  · rwa [root_of_notMem R i m]

theorem isIntegral (k : R'.IsIntegral Λ) : R.IsIntegral Λ := fun p g => h.forall_roots isIntegral_zero (fun _ _ => .of_pow) (k p g)

theorem pure {p} : (∀ z, Λ.IsPower p z → ∀ α ∈ (R'.Θ z).charpoly.roots, ∀ α' ∈ (minpoly ℚ α).aroots ℂ, ‖α'‖ = ‖α‖) →
    ∀ z, Λ.IsPower p z → ∀ α ∈ (R.Θ z).charpoly.roots, ∀ α' ∈ (minpoly ℚ α).aroots ℂ, ‖α'‖ = ‖α‖ := by
  refine h.forall_roots (P := fun α => ∀ α' ∈ (minpoly ℚ α).aroots ℂ, ‖α'‖ = ‖α‖) (by simp) fun α n pos k β m => ?_
  have i : IsIntegral ℚ α := minpoly.ne_zero_iff.1 (mem_aroots.1 m).1
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) pos.ne').1 ?_
  rw [← norm_pow, ← norm_pow]
  refine k _ (mem_aroots.2 ⟨minpoly.ne_zero (i.pow n), ?_⟩)
  rw [← expand_aeval]
  exact aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ α (by rw [expand_aeval, minpoly.aeval])) (mem_aroots.1 m).2

theorem isPure (k : R'.IsPure Λ) : R.IsPure Λ := k.mono fun _ => h.pure

end IsInduced
end FiniteCoverTheory.Join
