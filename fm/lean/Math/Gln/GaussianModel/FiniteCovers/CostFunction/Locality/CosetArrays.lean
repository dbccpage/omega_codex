import Gln.GaussianModel.FiniteCovers.CostFunction.Defs
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
namespace FiniteCoverTheory.Cost.Locality
open GaussianFoundations Set Filter
open scoped ComplexConjugate

variable {a : ℕ}

theorem eq_zero_of_monom {A : Idx a → ℂ} (h : ∀ ζ : ℂ, ‖ζ‖ ∈ Icc 1 2 → ∑ k, monom ζ k * A k = 0) : A = 0 := by
  have key : ∑ k : Idx a, (.X true + .X false * .C .I) ^ k.1.1 * (.X true - .X false * .C .I) ^ k.2.1 * .C (A k) = (0 : MvPolynomial Bool ℂ) := by
    refine MvPolynomial.funext_set (fun _ => Complex.ofReal '' Icc 1 (5 / 4))
      (fun _ => (Icc_infinite (by norm_num)).image Complex.ofReal_injective.injOn) fun v m => ?_
    obtain ⟨x, p, e⟩ := m true trivial
    obtain ⟨y, q, e'⟩ := m false trivial
    simpa [← e, ← e', monom, sub_eq_add_neg] using h (x + y * .I) (by
      rw [Complex.norm_add_mul_I]
      exact ⟨Real.one_le_sqrt.2 (by nlinarith [p.1, q.1]), Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith [p.1, p.2, q.1, q.2]⟩⟩)
  have all (p q : ℂ) : ∑ k : Idx a, p ^ k.1.1 * q ^ k.2.1 * A k = 0 := by
    simpa [show (p + q) / 2 + (p - q) / 2 = p by ring, show (p + q) / 2 - (p - q) / 2 = q by ring, -Complex.div_I] using
      congrArg (MvPolynomial.eval fun b => bif b then (p + q) / 2 else (p - q) / 2 / .I) key
  have one {B : Fin (a + 1) → ℂ} (h : ∀ p : ℂ, ∑ i : Fin (a + 1), p ^ i.1 * B i = 0) (i) : B i = 0 :=
    congrFun (Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero (f := fun j => (j.1 : ℂ)) (Nat.cast_injective.comp Fin.val_injective) fun _ => h _) i
  exact funext fun ⟨r, s⟩ => one (B := fun s => A (r, s)) (fun q => one (B := fun r => ∑ s : Fin (a + 1), q ^ s.1 * A (r, s))
    (fun p => by simpa only [Fintype.sum_prod_type, Finset.mul_sum, mul_assoc] using all p q) r) s

variable (a) in
theorem exists_bound : ∃ C ≥ 0, ∀ (A : Idx a → ℂ) (N : ℝ), 0 ≤ N → (∀ ζ : ℂ, ‖ζ‖ ∈ Icc 1 2 → ‖∑ k, monom ζ k * A k‖ ≤ N) → ∀ k, ‖A k‖ ≤ C * N := by
  have span : Submodule.span ℂ ((monom · : ℂ → Idx a → ℂ) '' {ζ | ‖ζ‖ ∈ Icc 1 2}) = ⊤ := by_contra fun n => by
    obtain ⟨f, ne, k⟩ := Submodule.exists_le_ker_of_lt_top _ (Ne.lt_top n)
    have := eq_zero_of_monom fun ζ m => (f.pi_apply_eq_sum_univ (monom ζ)).symm.trans (k (Submodule.subset_span ⟨ζ, m, rfl⟩))
    exact ne (LinearMap.ext fun x => by rw [f.pi_apply_eq_sum_univ]; simp [funext_iff.1 this])
  have key (v : Idx a → ℂ) : ∃ C ≥ 0, ∀ (A : Idx a → ℂ) (N : ℝ), (∀ ζ : ℂ, ‖ζ‖ ∈ Icc 1 2 → ‖monom ζ ⬝ᵥ A‖ ≤ N) → ‖v ⬝ᵥ A‖ ≤ C * N := by
    induction span.ge (Submodule.mem_top (x := v)) using Submodule.span_induction with
    | mem v m => obtain ⟨ζ, m, rfl⟩ := m; exact ⟨1, zero_le_one, fun A N h => by simpa using h ζ m⟩
    | zero => exact ⟨0, le_rfl, by simp⟩
    | add v w _ _ x y =>
      obtain ⟨C, p, x⟩ := x; obtain ⟨D, q, y⟩ := y
      exact ⟨C + D, by positivity, fun A N h => by grw [add_dotProduct, norm_add_le, x A N h, y A N h, add_mul]⟩
    | smul c v _ x =>
      obtain ⟨C, p, x⟩ := x
      exact ⟨‖c‖ * C, by positivity, fun A N h => by grw [smul_dotProduct, norm_smul, x A N h, mul_assoc]⟩
  choose C p h using fun k => key (Pi.single k 1)
  exact ⟨∑ k, C k, Finset.sum_nonneg fun k _ => p k, fun A N n l k => by
    grw [← Finset.single_le_sum (fun k _ => p k) (Finset.mem_univ k)]; simpa using h k A N l⟩

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} [Linear Z] {P : Plane L Z} (T : Target P) (a)

theorem exists_array : ∃ C ≥ 1, ∀ N φ, T.IsPolynomial a N φ → ∀ g ∈ T.H, ∀ y ∈ T.H, ∃ A : Idx a → ℂ, (∀ k, ‖A k‖ ≤ C * N) ∧
    ∀ z ∈ T.H, |Z.pos z| ≤ 1 → ∀ u, ∀ r ≤ 1, dist z (y * (g * P.ι u * g⁻¹)) ≤ r → ‖∑ k, monom (T.χ z)⁻¹ k * A k - φ z‖ ≤ C * N * r := by
  obtain ⟨C, p, bound⟩ := exists_bound a
  have one : T.χ 1 = 1 := by simpa using T.real 0
  have ne {z} : z ∈ T.H ↔ T.χ z ≠ 0 := ⟨fun m e => (Z.exp_pos z).ne (by simpa [e] using T.norm m), fun n => not_not.1 (mt T.zero n)⟩
  have mul (ζ ζ' : ℂ) (k : Idx a) : monom (ζ * ζ') k = monom ζ k * monom ζ' k := by simp only [monom, map_mul]; ring
  obtain ⟨D, q, -, lip⟩ := Linear.lipschitz_on (H := T.H.toSubgroup) (A := Idx a → ℂ) T.H.isOpen
    ⟨⟨fun z => monom (T.χ z.1)⁻¹, by ext; simp [one, monom]⟩, fun x y => funext fun k => by simp [T.mul y.1 x.2, mul, mul_comm]⟩
    (continuous_pi fun k => have c := (T.continuous.comp continuous_subtype_val).inv₀ fun z : T.H => ne.1 z.2
      (c.pow _).mul ((Complex.continuous_conj.comp c).pow _))
  refine ⟨C + (1 + Fintype.card (Idx a) * (D * Real.exp (D * 2) * C)), le_add_of_nonneg_of_le p (le_add_of_nonneg_right (by positivity)),
    fun N φ h g m y m' => ?_⟩
  have n : 0 ≤ N := (abs_nonneg _).trans (h.bound 1 (by simp))
  obtain ⟨A₀, e⟩ := h.coset y m' g m
  have value (u) : T.χ (y * (g * P.ι u * g⁻¹)) = T.χ y * u := by
    rw [T.mul _ m', mul_assoc g, T.mul _ m, T.mul _ (ne.2 (by simp [T.infinity])), mul_left_comm (T.χ g), ← T.mul _ m]; simp [one, T.infinity]
  obtain ⟨A, e⟩ : ∃ A : Idx a → ℂ, ∀ u, φ (y * (g * P.ι u * g⁻¹)) = ∑ k, monom (T.χ (y * (g * P.ι u * g⁻¹)))⁻¹ k * A k :=
    ⟨fun k => monom (T.χ y) k * A₀ k, fun u => by simp only [e, value, ← mul_assoc (monom _ _), ← mul, mul_inv_rev, inv_mul_cancel_right₀ (ne.1 m')]⟩
  have mem (u) : y * (g * P.ι u * g⁻¹) ∈ T.H := ne.2 (by simp [value, ne.1 m'])
  have small := bound A N n fun ζ i => by
    have nz : ζ ≠ 0 := norm_pos_iff.1 (one_pos.trans_le i.1)
    obtain ⟨u, v⟩ : ∃ u, T.χ (y * (g * P.ι u * g⁻¹)) = ζ⁻¹ := ⟨.mk0 ((T.χ y)⁻¹ * ζ⁻¹) (by simp [nz, ne.1 m']), by rw [value]; simp [ne.1 m']⟩
    rw [← inv_inv ζ, ← v, ← e, Complex.norm_real]
    have := congrArg Real.log (T.norm (mem u))
    rw [v, Flow.exp, Real.log_exp, Real.log_pow, norm_inv, Real.log_inv] at this
    refine h.bound _ (abs_le.2 ⟨?_, ?_⟩) <;> push_cast at this <;> linarith [Real.log_nonneg i.1, Real.log_le_sub_one_of_pos (norm_pos_iff.2 nz), i.2]
  refine ⟨A, fun k => (small k).trans (by gcongr; exact le_add_of_nonneg_right (by positivity)), fun z i b u r l d => ?_⟩
  have b' : |Z.pos (y * (g * P.ι u * g⁻¹))| ≤ 2 := by have := Z.abs_pos_sub_le z (y * (g * P.ι u * g⁻¹)); grind
  have z0 := dist_nonneg.trans d
  have k (k : Idx a) : ‖(monom (T.χ z)⁻¹ k - monom (T.χ (y * (g * P.ι u * g⁻¹)))⁻¹ k) * A k‖ ≤ D * Real.exp (D * 2) * r * (C * N) :=
    norm_mul_le_of_le ((norm_le_pi_norm _ k).trans ((lip 2 ⟨z, i⟩ ⟨_, mem u⟩ (b.trans one_le_two) b').trans (by gcongr))) (small k)
  grw [norm_sub_le_norm_sub_add_norm_sub _ (φ (y * (g * P.ι u * g⁻¹)) : ℂ), ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
    h.lipschitz _ _ (by linarith) (by linarith), d, e, ← Finset.sum_sub_distrib, norm_sum_le_of_le _ fun j _ => (sub_mul _ _ (A j)) ▸ k j]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith [show 0 ≤ C * N * r by positivity]

end FiniteCoverTheory.Cost.Locality
