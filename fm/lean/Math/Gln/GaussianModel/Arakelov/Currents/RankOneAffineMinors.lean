import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.RingTheory.Nilpotent.Exp

namespace Arakelov.Current
open Finset Matrix Complex Filter Topology ComplexConjugate
variable {σ κ R : Type} [Fintype σ] [Fintype κ] [CommRing R] [Algebra ℂ R]

theorem polarise {F : (σ → ℂ) → (σ → ℂ) → ℂ} (d : Differentiable ℂ ↿F) (z : ∀ ξ, F ξ (star ξ) = 0) (ξ η) : F ξ η = 0 := by
  let p := (2⁻¹ : ℂ) • (ξ + star η)
  let q := (-I / 2) • (ξ - star η)
  have an : AnalyticOnNhd ℂ (fun t : ℂ => F (p + t • q) (star p + t • star q)) .univ :=
    analyticOnNhd_univ_iff_differentiable.2 (d.comp (f := fun t : ℂ => (p + t • q, star p + t • star q)) (by fun_prop))
  have := an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (z₀ := ((0 : ℝ) : ℂ)) trivial
    ((continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin (s := {0}ᶜ) (by simp [Set.MapsTo])).frequently (.of_forall fun t => by simpa using z (p + (t : ℂ) • q))) (x := I) trivial
  convert this using 2 <;> ext s <;> apply Complex.ext <;> simp [p, q, map_ofNat] <;> ring

theorem prod_perm {x : σ → σ → R} (h : ∀ j l j' l', x j l' * x j' l = -(x j l * x j' l')) {n} (J L : Fin n → σ) (π : Equiv.Perm (Fin n)) :
    ∏ k, x (J k) (L (π k)) = π.sign • ∏ k, x (J k) (L k) := by
  induction π using Equiv.Perm.swap_induction_on' with
  | one => simp
  | mul_swap π a b n ih =>
    rw [map_mul, Equiv.Perm.sign_swap n, mul_neg_one, Units.neg_smul, ← ih]
    simp only [← prod_mul_prod_compl {a, b}, prod_pair n, ← neg_mul _ (∏ _ ∈ _, _), ← h]
    exact congrArg₂ _ (by simp) (prod_congr rfl (by simp +contextual [Equiv.swap_apply_of_ne_of_ne]))

theorem pow_eq_minors {x : σ → σ → R} (h : ∀ j l j' l', x j l' * x j' l = -(x j l * x j' l')) (H : Matrix σ σ ℂ) (n) :
    (n.factorial : ℂ) • (∑ j, ∑ l, H j l • x j l) ^ n = ∑ J : Fin n → σ, ∑ L, (H.submatrix J L).det • ∏ k, x (J k) (L k) := by
  rw [Fintype.sum_pow, smul_sum]
  refine sum_congr rfl fun J _ => ?_
  simp only [Fintype.prod_sum, Finset.prod_smul, fun L => (det_transpose (H.submatrix J L)).symm.trans (det_apply _), sum_smul]
  rw [sum_comm, sum_eq_card_nsmul (s := (univ : Finset (Equiv.Perm _))) fun π _ => ?_, card_univ, Fintype.card_perm, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  refine Fintype.sum_bijective (· ∘ π) π.bijective.comp_right _ _ fun L => ?_
  simp only [Function.comp, prod_perm h, smul_assoc, smul_comm π.sign]; rfl

theorem sum_eq_zero_of_minors (T : AddChar (Matrix σ σ ℂ) R) (one : ∀ ξ, ∃ y, ∀ t : ℝ, T ((t : ℂ) • vecMulVec ξ (star ξ)) = 1 + (t : ℂ) • y) {c : κ → ℂ}
    {H : κ → Matrix σ σ ℂ} (herm : ∀ k, (H k).IsHermitian) (z : ∀ n (B : Matrix (Fin n) σ ℂ), ∑ k, c k * (B * H k * Bᴴ).det = 0) : ∑ k, c k • T (H k) = 0 := by
  classical
  let := Module.compHom R (algebraMap ℚ ℂ)
  choose y hy using one
  have sq ξ : y ξ ^ 2 = 0 := by
    have := congr($(hy ξ 1) * $(hy ξ (-1)))
    simp [← T.map_add_eq_mul] at this; linear_combination this
  let u := ![1, -1, I, -I]
  let ξ (a : σ × σ × Fin 4) : σ → ℂ := Pi.single a.1 1 + u a.2.2 • Pi.single a.2.1 1
  let t (H : Matrix σ σ ℂ) (a : σ × σ × Fin 4) := (u a.2.2 * H a.1 a.2.1 + conj (u a.2.2) * H a.2.1 a.1) / 8
  let θ : Matrix σ σ ℂ →ₗ[ℂ] R := ⟨⟨fun H => ∑ a, t H a • y (ξ a), fun _ _ => by simp only [← sum_add_distrib, ← add_smul, t, Matrix.add_apply]; congr! 2; ring⟩,
    fun _ _ => by simp only [smul_sum, smul_smul, t, Matrix.smul_apply]; congr! 2; simp; ring⟩
  have nil (s : Finset _) H : IsNilpotent (∑ a ∈ s, t H a • y (ξ a)) := isNilpotent_sum fun _ _ => .smul ⟨2, sq _⟩ _
  have exp {H} (h : H.IsHermitian) : T H = IsNilpotent.exp (θ H) := by
    have e : H = ∑ a, t H a • vecMulVec (ξ a) (star (ξ a)) := by
      have this j l : ∑ k, t H (j, l, k) • vecMulVec (ξ (j, l, k)) (star (ξ (j, l, k))) = (2⁻¹ : ℂ) • (H j l • single j l 1 + H l j • single l j 1) := by
        simp only [ξ, star_add, star_smul, Pi.star_single, star_one, single_eq_single_vecMulVec_single]
        generalize (Pi.single j 1 : σ → ℂ) = p; generalize (Pi.single l 1 : σ → ℂ) = q
        ext; simp [Fin.sum_univ_four, t, u, vecMulVec_apply]; ring_nf; simp; ring
      simp only [Fintype.sum_prod_type, this, ← smul_sum, sum_add_distrib, smul_single, smul_eq_mul, mul_one]
      rw [sum_comm (f := fun j l => single l j _), ← matrix_eq_sum_single]; module
    refine (congrArg T e).trans (show _ = IsNilpotent.exp (∑ a, _) from ?_)
    induction (univ : Finset (σ × σ × Fin 4)) using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
      obtain ⟨r, e⟩ := conj_eq_iff_real.1 (show conj (t H a) = _ by simp [t, map_ofNat, ← h.apply a.1 a.2.1, add_comm])
      rw [sum_cons, sum_cons, T.map_add_eq_mul, IsNilpotent.exp_add_of_commute (.all ..) (.smul ⟨2, sq _⟩ _) (nil ..), ih, e, hy,
        IsNilpotent.exp_eq_sum (a := (r : ℂ) • _) (k := 2) (by rw [_root_.smul_pow, sq, smul_zero])]
      simp [sum_range_succ]
  have eq H : θ H = ∑ j, ∑ l, H j l • θ (single j l 1) := by nth_rw 1 [matrix_eq_sum_single H]; simp [← map_smul]
  have zero ξ η : θ (vecMulVec ξ η) ^ 2 = 0 := (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => by
    refine polarise (F := fun ξ η => φ (θ (vecMulVec ξ η) ^ 2)) ?_ (fun ξ => ?_) ξ η
    · simp only [eq (vecMulVec _ _), pow_two, sum_mul, mul_sum, smul_mul_smul_comm, map_sum, map_smul, vecMulVec_apply]; fun_prop
    have e := (exp (H := vecMulVec ξ (star ξ)) (by ext; simp [vecMulVec_apply, mul_comm])).symm.trans (by simpa using hy ξ 1)
    have n : IsNilpotent (θ (vecMulVec ξ (star ξ))) := nil ..
    generalize θ _ = a at e n
    obtain ⟨b, k⟩ : a ^ 2 ∣ y ξ - a := by
      obtain ⟨n, k⟩ := n
      rw [IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (n.le_add_left 2) k), sum_range_add] at e
      rw [show y ξ - a = _ from sub_eq_of_eq_add' (by simpa [sum_range_succ, add_assoc] using e.symm)]
      exact dvd_sum fun _ _ => ⟨_, by rw [pow_add, ← mul_smul_comm]⟩
    rw [(((Commute.all a b).isNilpotent_mul_right n).isUnit_one_add.pow 2).mul_left_eq_zero.1 (show a ^ 2 * _ = 0 by rw [← sq ξ, eq_add_of_sub_eq k]; ring), map_zero]
  have swap j l j' l' : θ (single j l' 1) * θ (single j' l 1) = -(θ (single j l 1) * θ (single j' l' 1)) := by
    simp only [single_eq_single_vecMulVec_single]
    generalize (Pi.single j 1 : σ → ℂ) = a, (Pi.single j' 1 : σ → ℂ) = a', (Pi.single l 1 : σ → ℂ) = b, (Pi.single l' 1 : σ → ℂ) = b'
    refine smul_right_injective R (two_ne_zero' ℂ) ?_
    linear_combination (norm := (simp only [add_vecMulVec, vecMulVec_add, map_add, two_smul]; ring1))
      zero (a + a') (b + b') - zero a (b + b') - zero a' (b + b') - zero (a + a') b - zero (a + a') b' + zero a b + zero a b' + zero a' b + zero a' b'
  obtain ⟨N, hN⟩ := (eventually_all.2 fun k => (nil univ (H k)).elim fun n e => (eventually_ge_atTop n).mono fun m l => show θ (H k) ^ m = 0 from pow_eq_zero_of_le l e).exists
  simp only [exp (herm _), IsNilpotent.exp_eq_sum (hN _), smul_sum]
  refine sum_comm.trans (sum_eq_zero fun n _ => ?_)
  suffices (n.factorial : ℂ) • ∑ k, c k • θ (H k) ^ n = 0 by
    simp only [smul_comm (c _) (_ : ℚ), ← smul_sum, (smul_eq_zero_iff_right (mod_cast n.factorial_ne_zero)).1 this, smul_zero]
  simp only [smul_sum, smul_comm _ (c _), eq (H _), pow_eq_minors swap]
  simp only [sum_comm (s := (univ : Finset κ)), smul_smul, ← sum_smul]
  refine sum_eq_zero fun J _ => sum_eq_zero fun L _ => smul_eq_zero_of_left ?_ _
  convert polarise (F := fun B B' : Fin n × σ → ℂ => ∑ k, c k * (of B.curry * H k * (of B'.curry)ᵀ).det)
    (by simp only [det_apply', Matrix.mul_apply, transpose_apply, of_apply, Function.curry]; fun_prop) (fun B => z n _)
    (fun p => if p.2 = J p.1 then 1 else 0) fun p => if p.2 = L p.1 then 1 else 0 using 4
  ext; simp [Matrix.mul_apply]

end Arakelov.Current
