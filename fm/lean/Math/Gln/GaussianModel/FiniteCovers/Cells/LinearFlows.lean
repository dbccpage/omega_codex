import Gln.GaussianModel.FiniteCovers.Defs
import Gln.GaussianModel.Foundations.Flow.Constructions
import Gln.GaussianModel.Foundations.Galois.CompactGroups.PeterWeyl
import Gln.GaussianModel.Foundations.Zeros.HarmonicAnalysis.Haar
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations Set Filter Topology
variable {Z Z' : Flow} {n : Type} [Fintype n] [DecidableEq n] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

namespace Cells

theorem real_mem {H : Subgroup Z} (o : IsOpen (H : Set Z)) (t : ℝ) : Z.real t ∈ H :=
  (IsClopen.eq_univ (IsClopen.preimage ⟨H.isClosed_of_isOpen o, o⟩ Z.continuous_real) ⟨0, by simp⟩).ge (mem_univ t)

theorem mul_norm_le_of_pow {a : A} {n : ℕ} (h : ∀ k ≤ n, ‖a ^ k - 1‖ ≤ 2⁻¹) : n * ‖a - 1‖ ≤ 1 := by
  have e : (n : ℝ) • (a - 1) = (a ^ n - 1) - ∑ k ∈ Finset.range n, (a ^ k - 1) * (a - 1) := by
    rw [← geom_sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    simp only [← sub_mul, sub_sub_cancel, one_mul, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
  have s := norm_sum_le_of_le (Finset.range n) fun k m => norm_mul_le_of_le (h k (Finset.mem_range.1 m).le) (le_refl ‖a - 1‖)
  have := norm_sub_le_of_le (h n le_rfl) s
  rw [← e, norm_smul] at this
  simp at this
  linarith

theorem le_of_forall_nat {x t δ : ℝ} (p : 0 < δ) (z : 0 ≤ t) (l : t ≤ δ) (h : ∀ n : ℕ, n * t ≤ δ → n * x ≤ 1) : x ≤ 2 / δ * t := by
  by_contra! c
  have x0 : 0 < x := lt_of_le_of_lt (by positivity) c
  have x1 : x ≤ 1 := by simpa using h 1 (by simpa)
  rw [div_mul_eq_mul_div, div_lt_iff₀ p] at c
  have f := (le_div_iff₀ x0).1 (Nat.floor_le (one_div_pos.2 x0).le)
  have g := (div_lt_iff₀ x0).1 (Nat.lt_floor_add_one (1 / x))
  refine (h (⌊1 / x⌋₊ + 1) (le_of_mul_le_mul_left ?_ x0)).not_gt (by exact_mod_cast g)
  push_cast
  nlinarith

theorem norm_le_of_pow {a : A} {t δ : ℝ} (p : 0 < δ) (z : 0 ≤ t) (l : t ≤ δ) (h : ∀ k : ℕ, k * t ≤ δ → ‖a ^ k - 1‖ ≤ 2⁻¹) : ‖a - 1‖ ≤ 2 / δ * t :=
  le_of_forall_nat p z l fun _ m => mul_norm_le_of_pow fun k l => h k (le_trans (by gcongr) m)

theorem dist_pow_le (z : Z) (k : ℕ) : dist (z ^ k) 1 ≤ k * dist z 1 := by
  induction k with
  | zero => simp
  | succ k h => have := Z.dist_mul_mul_le (z ^ k) z 1 1; rw [pow_succ]; push_cast; rw [mul_one] at this; linarith

theorem dist_inv_mul (x y : Z) : dist (y⁻¹ * x) 1 = dist x y := by rw [← dist_mul_left y]; simp

@[simp] theorem dist_conj (g z : Z) : dist (g * z * g⁻¹) 1 = dist z 1 := by rw [← dist_mul_left g z 1, ← dist_mul_right _ (g * 1) g⁻¹]; simp

@[simp] theorem dist_mul_self (z u : Z) : dist (z * u) z = dist u 1 := by rw [← dist_mul_left z u 1, mul_one]

@[simp] theorem dist_real_one (t : ℝ) : dist (Z.real t) 1 = |t| := by simpa using Z.dist_real t 0

theorem lipschitz_of_near {X E : Type*} [SeminormedAddCommGroup E] {i : X → Z} {f : X → E} {M K δ : ℝ} (m : 1 ≤ M) (k : 0 ≤ K) (p : 0 < δ)
    (b : ∀ x, ‖f x‖ ≤ M * Real.exp (M * |Z.pos (i x)|))
    (h : ∀ b x y, |Z.pos (i x)| ≤ b → |Z.pos (i y)| ≤ b → dist (i x) (i y) ≤ δ → ‖f x - f y‖ ≤ K * Real.exp (M * b) * dist (i x) (i y)) : ∃ C ≥ 1,
    (∀ x, ‖f x‖ ≤ C * Real.exp (C * |Z.pos (i x)|)) ∧
      ∀ b x y, |Z.pos (i x)| ≤ b → |Z.pos (i y)| ≤ b → ‖f x - f y‖ ≤ C * Real.exp (C * b) * dist (i x) (i y) := by
  obtain ⟨C, c₁, c₂, c₃⟩ := ((eventually_ge_atTop M).and ((eventually_ge_atTop K).and (eventually_ge_atTop (2 * M / δ)))).exists
  have c := m.trans c₁
  refine ⟨C, c, fun x => (b x).trans (by gcongr), fun t x y u v => ?_⟩
  have t0 := (abs_nonneg _).trans u
  obtain l | l := le_total (dist (i x) (i y)) δ
  · exact (h t x y u v l).trans (by gcongr)
  · calc _ ≤ M * Real.exp (M * t) + M * Real.exp (M * t) := norm_sub_le_of_le ((b x).trans (by gcongr)) ((b y).trans (by gcongr))
      _ = 2 * M / δ * Real.exp (M * t) * δ := by field_simp; ring
      _ ≤ _ := by gcongr

section
open scoped Matrix.Norms.Frobenius

theorem norm_eq_sqrt (M : Matrix n n ℂ) : ‖M‖ = √(∑ i, ∑ j, ‖M i j‖ ^ 2) := by simp [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]

theorem norm_entry_le {𝕜 : Type} [RCLike 𝕜] (M : Matrix n n 𝕜) (i j) : ‖M i j‖ ≤ ‖M‖ :=
  (PiLp.norm_apply_le (WithLp.toLp 2 (M i)) j).trans (PiLp.norm_apply_le (WithLp.toLp 2 fun i => WithLp.toLp 2 (M i)) i)

theorem norm_mul_unitary (M : Matrix n n ℂ) (u : Matrix.unitaryGroup n ℂ) : ‖M * u.1‖ = ‖M‖ := by
  have (M : Matrix n n ℂ) : ‖M‖ = √(M * star M).trace.re := by
    simp [norm_eq_sqrt, Matrix.trace, Matrix.mul_apply, Complex.sq_norm, Complex.normSq_apply]
  rw [this, this, star_mul, mul_assoc, ← mul_assoc u.1, u.2.2, one_mul]

theorem norm_unitary_mul (u : Matrix.unitaryGroup n ℂ) (M : Matrix n n ℂ) : ‖u.1 * M‖ = ‖M‖ := by
  rw [← norm_star, star_mul, ← Unitary.coe_star, norm_mul_unitary, norm_star]

theorem exists_linear_fin {d : ℕ} (π : Z →ₜ* Matrix.unitaryGroup (Fin d) ℂ) (h : ∀ t, π (Z.real t) = 1) :
    ∃ (Z' : Flow) (_ : Linear Z') (f : Z.Hom Z'), ∀ z, f z = 1 ↔ Z.pos z = 0 ∧ π z = 1 := by
  let S := Z.ker ⊓ π.toMonoidHom.ker
  let P := Z.preQuotient S inf_le_left
  let ρ : Z ⧸ S →ₜ* Matrix.unitaryGroup (Fin d) ℂ :=
    ⟨QuotientGroup.lift S π.toMonoidHom inf_le_right, (QuotientGroup.isQuotientMap_mk S).continuous_iff.2 π.continuous⟩
  have e (a b) : ‖(ρ (a⁻¹ * b)).1 - 1‖ = ‖(ρ a).1 - (ρ b).1‖ := by
    rw [← norm_unitary_mul (ρ a), mul_sub, ← Submonoid.coe_mul, ← map_mul, mul_inv_cancel_left, mul_one, norm_sub_rev]
  have e' (a b) : ‖(ρ (b * a⁻¹)).1 - 1‖ = ‖(ρ a).1 - (ρ b).1‖ := by
    rw [← norm_mul_unitary _ (ρ a), sub_mul, ← Submonoid.coe_mul, ← map_mul, inv_mul_cancel_right, one_mul, norm_sub_rev]
  have i (a) : ‖(ρ a⁻¹).1 - 1‖ = ‖(ρ a).1 - 1‖ := by simpa using e a 1
  let ν : GroupSeminorm (Z ⧸ S) := ⟨fun z => ‖(ρ z).1 - 1‖, by simp, fun a b => by
    rw [← i a, norm_sub_rev (ρ b).1, ← inv_inv a, e, inv_inv]; exact norm_sub_le_norm_sub_add_norm_sub .., i⟩
  have N := P.isNorm_supNorm ν (QuotientGroup.forall_mk.2 fun z a b =>
    (QuotientGroup.eq_one_iff z).2 ⟨a, Subtype.ext (sub_eq_zero.1 (norm_eq_zero.1 b))⟩)
    (fun a b => by have := (e a⁻¹ b).trans (e' a⁻¹ b).symm; rwa [inv_inv] at this) (show Continuous fun z => ‖(ρ z).1 - 1‖ by fun_prop)
  refine ⟨N.flow, ⟨d, ρ, h, fun (x y : Z ⧸ S) => ?_⟩,
    ⟨⟨QuotientGroup.mk' S, QuotientGroup.continuous_mk⟩, QuotientGroup.mk_surjective, fun _ => rfl, fun _ => rfl⟩, fun z => QuotientGroup.eq_one_iff (N := S) z⟩
  change max |P.pos (x⁻¹ * y)| ‖(ρ (P.real _ * (x⁻¹ * y))).1 - 1‖ = max |P.pos x - P.pos y| √(∑ i, ∑ j, ‖((ρ x).1 - (ρ y).1) i j‖ ^ 2)
  rw [map_mul, show ρ (P.real _) = 1 from h _, one_mul, e, norm_eq_sqrt, P.pos_mul, P.pos_inv, neg_add_eq_sub, abs_sub_comm]

theorem dist_eq_norm [l : Linear Z] (x y : Z) : dist x y = max |Z.pos x - Z.pos y| ‖(l.π x).1 - (l.π y).1‖ := by rw [l.dist_eq, norm_eq_sqrt]; rfl

theorem dist_le_of_pow [l : Linear Z] {z : Z} {t δ : ℝ} (p : 0 < δ) (n : 0 ≤ t) (le : t ≤ δ) (h : ∀ k : ℕ, k * t ≤ δ → dist (z ^ k) 1 ≤ 2⁻¹) :
    dist z 1 ≤ 2 / δ * t := by
  simp only [dist_eq_norm, max_le_iff, Z.pos_one, sub_zero, map_one, OneMemClass.coe_one, map_pow, SubmonoidClass.coe_pow, Z.pos_pow, abs_mul, Nat.abs_cast] at h ⊢
  exact ⟨le_of_forall_nat p n le fun k m => (h k m).1.trans (by norm_num), norm_le_of_pow p n le fun k m => (h k m).2⟩

end
end Cells
open Cells

theorem exists_linear (π : Z →ₜ* Matrix.unitaryGroup n ℂ) (h : ∀ t, π (Z.real t) = 1) :
    ∃ (Z' : Flow) (_ : Linear Z') (f : Z.Hom Z'), ∀ z, f z = 1 ↔ Z.pos z = 0 ∧ π z = 1 := by
  let e := Matrix.reindexAlgEquiv ℂ ℂ (Fintype.equivFin n)
  have s (M) : star (e M) = e (star M) := rfl
  obtain ⟨Z', l, f, k⟩ := exists_linear_fin (Z := Z) ⟨.mk' (fun z => ⟨e (π z).1, Matrix.mem_unitaryGroup_iff.2 (by rw [s, ← map_mul, (π z).2.2, map_one])⟩)
    fun _ _ => Subtype.ext (by simp), ((continuous_subtype_val.comp π.continuous).matrix_reindex _ _).subtype_mk _⟩
    fun t => Subtype.ext (show e _ = 1 by simp [h])
  exact ⟨Z', l, f, fun z => (k z).trans (and_congr_right' (Subtype.ext_iff.trans (show e (π z).1 = 1 ↔ _ by simp)))⟩

theorem exists_linear_of_lie (lie : Z.Lie) : ∃ (Z' : Flow) (_ : Linear Z') (f : Z.Hom Z'), Function.Injective f := by
  obtain ⟨V, v, small⟩ := lie
  obtain ⟨n, ρ, c, un, ker⟩ := Galois.exists_rep (G := Z.ker) (continuous_subtype_val.continuousAt.preimage_mem_nhds (x := (1 : Z.ker)) v)
  obtain ⟨Z', l, f, k⟩ := exists_linear (Z := Z) (n := Fin n) ⟨(ρ.comp (Zeros.toKer Z)).codRestrict _ fun z =>
    Matrix.mem_unitaryGroup_iff.2 (by simp [un, ← map_mul]), (c.comp (Zeros.continuous_toKer Z)).subtype_mk _⟩ fun t => Subtype.ext (show ρ _ = 1 by simp)
  refine ⟨Z', l, f, (injective_iff_map_eq_one f).2 fun z e => ?_⟩
  obtain ⟨p, q⟩ := (k z).1 e
  have : ρ ⟨z, p⟩ = 1 := by rw [← Zeros.toKer_coe Z ⟨z, p⟩]; exact congrArg Subtype.val q
  exact (small (ρ.ker.map Z.ker.subtype) (image_subset_iff.2 ker)).le ⟨_, this, rfl⟩

namespace Linear

theorem lipschitz_on {H : Subgroup Z} (o : IsOpen (H : Set Z)) (σ : H →* A) (c : Continuous σ) : ∃ C ≥ 1,
    (∀ x, ‖σ x‖ ≤ C * Real.exp (C * |Z.pos x|)) ∧
      ∀ b (x y : H), |Z.pos x| ≤ b → |Z.pos y| ≤ b → ‖σ x - σ y‖ ≤ C * Real.exp (C * b) * dist x.1 y.1 := by
  obtain ⟨M, m, B⟩ : ∃ M ≥ 1, ∀ x : H, |Z.pos x| ≤ 1 → ‖σ x‖ ≤ M := by
    obtain ⟨M, h⟩ := ((H.isClosed_of_isOpen o).isClosedEmbedding_subtypeVal.isCompact_preimage (Z.isCompact_setOf_pos_mem_Icc (-1) 1)).exists_bound_of_continuousOn c.continuousOn
    exact ⟨max M 1, le_max_right .., fun x l => le_max_of_le_left (h x (abs_le.1 l))⟩
  have P (n : ℕ) (x : H) (l : |Z.pos x| ≤ n + 1) : ‖σ x‖ ≤ M * M ^ n := by
    induction n generalizing x with
    | zero => simpa using B x (by simpa using l)
    | succ n h =>
      obtain ⟨t, a, b⟩ : ∃ t : ℝ, |t| ≤ 1 ∧ |-t + Z.pos x| ≤ n + 1 := by
        have := n.cast_nonneg (α := ℝ)
        push_cast at l; rw [abs_le] at l
        obtain k | k := le_total 0 (Z.pos x)
        exacts [⟨1, by simp, abs_le.2 ⟨by linarith, by linarith⟩⟩, ⟨-1, by simp, abs_le.2 ⟨by linarith, by linarith⟩⟩]
      let y : H := ⟨_, real_mem o t⟩
      rw [← mul_inv_cancel_left y x, map_mul, pow_succ']
      exact norm_mul_le_of_le (B y (by simpa [y])) (h _ (by simpa [y]))
  have G (x : H) : ‖σ x‖ ≤ M * Real.exp (M * |Z.pos x|) := by
    refine (P _ x (Nat.lt_floor_add_one _).le).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    calc _ ≤ Real.exp M ^ ⌊|Z.pos x|⌋₊ := by gcongr; linarith [Real.add_one_le_exp M]
      _ ≤ _ := by rw [← Real.exp_nat_mul, mul_comm]; gcongr; exact Nat.floor_le (abs_nonneg _)
  obtain ⟨δ, p, N⟩ := (Metric.nhds_basis_closedBall.tendsto_iff Metric.nhds_basis_closedBall).1 (c.tendsto 1) 2⁻¹ (by norm_num)
  refine lipschitz_of_near (i := Subtype.val) (K := M * (2 / δ)) m (by positivity) p G fun b x y _ l near => ?_
  have := norm_le_of_pow (a := σ (y⁻¹ * x)) p dist_nonneg near fun k l => by
    rw [← map_pow, ← dist_eq_norm_sub, ← map_one σ]
    exact N _ ((dist_pow_le (y.1⁻¹ * x.1) k).trans (by rwa [dist_inv_mul]))
  calc _ = ‖σ y * (σ (y⁻¹ * x) - 1)‖ := by rw [mul_sub, ← map_mul]; simp
    _ ≤ M * Real.exp (M * b) * (2 / δ * dist x.1 y.1) := norm_mul_le_of_le ((G y).trans (by gcongr)) this
    _ = _ := by ring

theorem lipschitz (σ : Z →* A) (c : Continuous σ) : ∃ C ≥ 1, (∀ x, ‖σ x‖ ≤ C * Real.exp (C * |Z.pos x|)) ∧
    ∀ b x y, |Z.pos x| ≤ b → |Z.pos y| ≤ b → ‖σ x - σ y‖ ≤ C * Real.exp (C * b) * dist x y :=
  have ⟨C, p, a, b⟩ := lipschitz_on (H := ⊤) isOpen_univ (σ.comp (Subgroup.subtype _)) (c.comp continuous_subtype_val)
  ⟨C, p, fun x => a ⟨x, trivial⟩, fun t x y => b t ⟨x, trivial⟩ ⟨y, trivial⟩⟩

section
open scoped Matrix.Norms.Frobenius

theorem lipschitz_entries {𝕜 : Type} [RCLike 𝕜] (σ : Z →* Matrix n n 𝕜) (c : Continuous σ) : ∃ C ≥ 1,
    (∀ x i j, ‖σ x i j‖ ≤ C * Real.exp (C * |Z.pos x|)) ∧
      ∀ b x y, |Z.pos x| ≤ b → |Z.pos y| ≤ b → ∀ i j, ‖σ x i j - σ y i j‖ ≤ C * Real.exp (C * b) * dist x y :=
  have ⟨C, p, a, b⟩ := lipschitz σ c
  ⟨C, p, fun x i j => (norm_entry_le _ i j).trans (a x), fun t x y u v i j => (norm_entry_le (σ x - σ y) i j).trans (b t x y u v)⟩

theorem lipschitz_tr (R : Rep Z) : ∃ C ≥ 1, (∀ x, ‖R.tr x‖ ≤ C * Real.exp (C * |Z.pos x|)) ∧
    ∀ b x y, |Z.pos x| ≤ b → |Z.pos y| ≤ b → ‖R.tr x - R.tr y‖ ≤ C * Real.exp (C * b) * dist x y := by
  let σ : R.H.toSubgroup →* Matrix (Fin R.d) (Fin R.d) ℂ := ⟨⟨fun z : R.H => (Real.exp (R.a * Z.pos z / 2) : ℂ) • (R.ρ z).1, by
    change (Real.exp (R.a * Z.pos 1 / 2) : ℂ) • (R.ρ 1).1 = 1; simp⟩, fun x y : R.H => by
    change (Real.exp (R.a * Z.pos (x * y) / 2) : ℂ) • (R.ρ (x * y)).1 = _
    simp [mul_add, add_div, Complex.exp_add, smul_smul, mul_comm]⟩
  obtain ⟨C, p, a, b⟩ := lipschitz_on R.H.isOpen σ (show Continuous fun z : R.H => (Real.exp (R.a * Z.pos z / 2) : ℂ) • (R.ρ z).1 by fun_prop)
  have e {z} (m : z ∈ R.H) : R.tr z = (σ ⟨z, m⟩).trace := by rw [Rep.tr, Rep.Θ, dite_eq_left m]; rfl
  have z {z} (m : z ∉ R.H) : R.tr z = 0 := by simp [Rep.tr, Rep.Θ, m]
  have t (M : Matrix (Fin R.d) (Fin R.d) ℂ) : ‖M.trace‖ ≤ R.d * ‖M‖ := (norm_sum_le_of_le _ fun i _ => norm_entry_le M i i).trans (by simp)
  obtain ⟨δ, q, N⟩ := Metric.nhds_basis_closedBall.mem_iff.1 R.H.mem_nhds_one
  obtain ⟨M, m₁, m₂⟩ := exists_ge_ge C (R.d * C)
  have m := p.trans m₁
  refine lipschitz_of_near (i := id) (K := M) m (by linarith) q (fun x => ?_) fun s x y u v l => ?_
  · by_cases h : x ∈ R.H
    · grw [e h, t, a, ← mul_assoc]; dsimp only [id]; gcongr
    · rw [z h, norm_zero]; positivity
  · have k : y⁻¹ * x ∈ R.H := N (by rwa [Metric.mem_closedBall, dist_inv_mul])
    have := (abs_nonneg _).trans u
    by_cases h : y ∈ R.H
    · have h' : x ∈ R.H := by simpa using mul_mem h k
      grw [e h, e h', ← Matrix.trace_sub, t, b s ⟨x, h'⟩ ⟨y, h⟩ u v, ← mul_assoc, ← mul_assoc]; dsimp only [id]; gcongr
    · rw [z h, z fun h' => h (by simpa using mul_mem h' (inv_mem k)), sub_self, norm_zero]; positivity

theorem dist_eq_max [l : Linear Z] (x y : Z) : dist x y = max |Z.pos x - Z.pos y| (dist (Z.phase x) (Z.phase y)) := by
  simp [Cells.dist_eq_norm, Z.phase_apply, l.π_real]

theorem norm_sub_le [l : Linear Z] (x y : Z) (i j) : ‖(l.π x).1 i j - (l.π y).1 i j‖ ≤ dist x y :=
  (norm_entry_le ((l.π x).1 - (l.π y).1) i j).trans (Cells.dist_eq_norm x y ▸ le_max_right ..)

end

theorem dist_phase_le [Linear Z] (x y : Z) : dist (Z.phase x) (Z.phase y) ≤ dist x y := dist_eq_max x y ▸ le_max_right ..

variable (Z) in
theorem lie [Linear Z] : Z.Lie := ⟨_, Metric.closedBall_mem_nhds 1 (show (0 : ℝ) < 2⁻¹ by norm_num), fun S s => eq_bot_iff.2 fun z m => by
  simpa using dist_le_of_pow one_pos le_rfl zero_le_one fun k _ => s (pow_mem m k)⟩

theorem lipschitz_hom [Linear Z'] (f : Z →ₜ* Z') : ∃ C ≥ 1, ∀ x y, dist (f x) (f y) ≤ C * dist x y := by
  obtain ⟨δ, p, N⟩ := (Metric.nhds_basis_closedBall.tendsto_iff Metric.nhds_basis_closedBall).1 ((map_continuous f).tendsto 1) 2⁻¹ (by norm_num)
  have near (z) (l : dist z 1 ≤ δ) : dist (f z) 1 ≤ 2 / δ * dist z 1 :=
    dist_le_of_pow p dist_nonneg l fun k l => by simpa using N _ ((dist_pow_le z k).trans l)
  have line (t) : dist (f (Z.real t)) 1 ≤ 2 / δ * |t| := by
    obtain ⟨n, l⟩ := exists_nat_gt (|t| / δ)
    have n0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) l
    have e : dist (Z.real (t / n)) 1 = |t| / n := by simp [abs_div]
    calc _ = dist (f (Z.real (t / n)) ^ n) 1 := by rw [← map_pow, ← Z.real_nat_mul, mul_div_cancel₀ _ n0.ne']
      _ ≤ n * (2 / δ * (|t| / n)) := by grw [dist_pow_le, near _ (e.trans_le ((div_le_comm₀ n0 p).2 l.le)), e]
      _ = _ := by field_simp
  obtain ⟨M, m, B⟩ := (Z.isCompact_ker.image (map_continuous f)).isBounded.subset_closedBall_lt 0 1
  refine ⟨2 / δ + M / δ + 1, by simp; positivity, fun x y => ?_⟩
  rw [← dist_inv_mul, ← map_inv, ← map_mul, ← dist_inv_mul x]
  generalize y⁻¹ * x = z
  have d := dist_nonneg (x := z) (y := 1)
  obtain l | l := le_total (dist z 1) δ
  · nlinarith [near z l, div_pos m p]
  · have h := Z'.dist_mul_mul_le (f (Z.real (Z.pos z))) (f (Z.phase z)) 1 1
    have b : dist (f (Z.phase z)) 1 ≤ M / δ * dist z 1 := (B ⟨_, Z.pos_phase z, rfl⟩).trans (by grw [← l]; field_simp; rfl)
    have : |Z.pos z| ≤ dist z 1 := by simpa using Z.abs_pos_sub_le z 1
    grw [← map_mul, Z.real_mul_phase, mul_one, line, this] at h
    linarith

theorem lipschitz_units [Linear Z] (ι : ℂˣ →ₜ* Z) : ∃ C ≥ 1, ∀ u, ‖u.1 - 1‖ ≤ 2⁻¹ → dist (ι u) 1 ≤ C * ‖u.1 - 1‖ := by
  let e (s : ℂ) : ℂˣ := .mk0 s.exp s.exp_ne_zero
  have c : Continuous e := Units.isEmbedding_val₀.continuous_iff.2 Complex.continuous_exp
  have pow (s) (k : ℕ) : ι (e s) ^ k = ι (e (k * s)) := by rw [← map_pow]; congr 1; ext; simp [e, Complex.exp_nat_mul]
  obtain ⟨δ, p, N⟩ := (Metric.nhds_basis_closedBall.tendsto_iff Metric.nhds_basis_closedBall).1
    (((map_continuous ι).comp c).tendsto' 0 1 (by simp [e])) 2⁻¹ (by norm_num)
  have all (s) : dist (ι (e s)) 1 ≤ 2 / δ * ‖s‖ := by
    obtain ⟨n, l⟩ := exists_nat_gt (‖s‖ / δ)
    have n0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) l
    have := dist_le_of_pow (z := ι (e (s / n))) (t := ‖s‖ / n) p (by positivity) ((div_le_comm₀ n0 p).2 l.le) fun k l =>
      pow _ k ▸ N _ (by simpa using l)
    calc _ = dist (ι (e (s / n)) ^ n) 1 := by rw [pow, mul_div_cancel₀ _ (by exact_mod_cast n0.ne')]
      _ ≤ n * (2 / δ * (‖s‖ / n)) := by grw [dist_pow_le, this]
      _ = _ := by field_simp
  refine ⟨3 / δ + 1, by simp; positivity, fun u l => ?_⟩
  have h := all (Complex.log (1 + (u.1 - 1)))
  grw [Complex.norm_log_one_add_half_le_self (by simpa using l), show e _ = u by ext; simp [e, Complex.exp_log]] at h
  linear_combination h + norm_nonneg (u.1 - 1)

end Linear
end FiniteCoverTheory
