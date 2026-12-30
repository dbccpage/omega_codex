import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.RelatorNormalForm.Defs

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section add
variable {V : Type} [Group V] {M : Type} [AddCommGroup M] (f : V → M)
  (hf : ∀ a b, f (a * b) = f a + f b)
include hf

theorem a3_add_one : f 1 = 0 := by
  have := hf 1 1
  rw [mul_one] at this
  exact left_eq_add.1 this

theorem a3_add_inv (a : V) : f a⁻¹ = - f a := by
  have := hf a a⁻¹
  rw [mul_inv_cancel, a3_add_one f hf] at this
  exact eq_neg_of_add_eq_zero_right this.symm

theorem a3_add_prod : ∀ {n : ℕ} (z : Fin n → V), f (List.ofFn z).prod = ∑ e, f (z e)
  | 0, z => by simp [a3_add_one f hf]
  | n + 1, z => by
    rw [List.ofFn_succ, List.prod_cons, hf, a3_add_prod (fun i => z i.succ), Fin.sum_univ_succ]

theorem a3_add_comm (a b : V) : f (a * b * a⁻¹ * b⁻¹) = 0 := by
  rw [hf, hf, hf, a3_add_inv f hf, a3_add_inv f hf]
  abel

theorem a3_add_conj (s y : V) : f (s * y * s⁻¹) = f y := by
  rw [hf, hf, a3_add_inv f hf]
  abel

theorem a3_add_rel {g n : ℕ} (a b : Fin g → V) (z : Fin n → V) :
    f (rel a b z) = ∑ e, f (z e) := by
  rw [rel, hf, a3_add_prod f hf, a3_add_prod f hf]
  simp only [a3_add_comm f hf, Finset.sum_const_zero, zero_add]

theorem a3_add_pow (a : V) (n : ℕ) : f (a ^ n) = n • f a := by
  induction n with
  | zero => simp [a3_add_one f hf]
  | succ n ih => rw [pow_succ, hf, ih, succ_nsmul]
end add

section heis
variable {p}
variable {V : Type} [Group V] (l l' T : V → ZMod p)
  (hl : ∀ a b, l (a * b) = l a + l b) (hl' : ∀ a b, l' (a * b) = l' a + l' b)
  (hT : ∀ a b, T (a * b) = T a + T b + l a * l' b)
include hl hl' hT

theorem a3_T_one : T 1 = 0 := by
  have := hT 1 1
  rw [mul_one, a3_add_one l hl, zero_mul, add_zero] at this
  exact left_eq_add.1 this

theorem a3_T_inv (a : V) : T a⁻¹ = - T a + l a * l' a := by
  have := hT a a⁻¹
  rw [mul_inv_cancel, a3_T_one l l' T hl hl' hT, a3_add_inv l' hl'] at this
  linear_combination - this

theorem a3_T_comm (a b : V) : T (a * b * a⁻¹ * b⁻¹) = l a * l' b - l b * l' a := by
  simp only [hT, hl, a3_T_inv l l' T hl hl' hT, a3_add_inv l hl, a3_add_inv l' hl']
  ring

theorem a3_T_conj (s y : V) : T (s * y * s⁻¹) = T y + (l s * l' y - l y * l' s) := by
  rw [hT, hT, a3_T_inv l l' T hl hl' hT, hl, a3_add_inv l' hl']
  ring

theorem map_prod_commutator_eq_sum : ∀ {g : ℕ} (a b : Fin g → V),
    T (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod =
      ∑ k, (l (a k) * l' (b k) - l (b k) * l' (a k))
  | 0, a, b => by simp [a3_T_one l l' T hl hl' hT]
  | g + 1, a, b => by
    rw [List.ofFn_succ, List.prod_cons, hT, a3_T_comm l l' T hl hl' hT, a3_add_comm l hl, zero_mul,
      add_zero, map_prod_commutator_eq_sum (fun i => a i.succ) (fun i => b i.succ), Fin.sum_univ_succ]

theorem a3_T_diff : ∀ {n : ℕ} (z z' : Fin n → V), (∀ e, l (z e) = l (z' e)) →
    (∀ e, l' (z e) = l' (z' e)) →
    T (List.ofFn z).prod = T (List.ofFn z').prod + ∑ e, (T (z e) - T (z' e))
  | 0, z, z', _, _ => by simp
  | n + 1, z, z', h, h' => by
    rw [List.ofFn_succ, List.prod_cons, hT, List.ofFn_succ, List.prod_cons, hT,
      a3_T_diff (fun i => z i.succ) (fun i => z' i.succ) (fun e => h _) (fun e => h' _),
      Fin.sum_univ_succ, a3_add_prod l' hl', a3_add_prod l' hl', h 0]
    simp only [h']
    ring

theorem a3_T_rel {g n : ℕ} (a b : Fin g → V) (s y : Fin n → V) :
    T (rel a b fun e => s e * y e * (s e)⁻¹) =
      ∑ k, (l (a k) * l' (b k) - l (b k) * l' (a k)) + T (List.ofFn y).prod +
        ∑ e, (l (s e) * l' (y e) - l (y e) * l' (s e)) := by
  rw [rel, hT, map_prod_commutator_eq_sum l l' T hl hl' hT, a3_add_prod l hl,
    a3_T_diff l l' T hl hl' hT (fun e => s e * y e * (s e)⁻¹) y (fun e => a3_add_conj l hl _ _)
      (fun e => a3_add_conj l' hl' _ _)]
  simp only [a3_add_comm l hl, Finset.sum_const_zero, zero_mul, add_zero,
    a3_T_conj l l' T hl hl' hT, add_sub_cancel_left]
  ring
end heis

end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm
