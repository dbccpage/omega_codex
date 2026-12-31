import Gln.GaussianModel.Arakelov.Transfer.EtaleFibre
import Gln.GaussianModel.Arakelov.Digits.AdmissibleForms

noncomputable section
namespace Arakelov.Transfer
open MvPowerSeries Filter Topology
open Fintype (card)
open scoped ENNReal
variable {A σ I : Type} [CommRing A] [Fintype σ] [DecidableEq σ] {S T : Set A} {ρ ρ' r s : ℝ≥0∞} {f g : MvPowerSeries σ A}

def Majorant (S : Set A) (ρ : ℝ≥0∞) (f : MvPowerSeries σ A) (r : ℝ≥0∞) : Prop :=
  ∃ c : (σ →₀ ℕ) → ℕ, (∀ m, HasGeneratedWeightLeCost S (f.coeff m) (c m)) ∧ ∑' m, c m * ρ ^ m.degree ≤ r

namespace Majorant
theorem mono (h : Majorant S ρ f r) (a : S ⊆ T) (b : ρ' ≤ ρ) (l : r ≤ s) : Majorant T ρ' f s := h.imp fun _ h => ⟨fun m => (h.1 m).mono a, by grw [b, h.2, l]⟩
theorem le (h : Majorant S ρ f r) (l : r ≤ s) : Majorant S ρ f s := h.mono le_rfl le_rfl l
theorem monomial {a n} (h : HasGeneratedWeightLeCost S a n) (m : σ →₀ ℕ) : Majorant S ρ (monomial m a) (n * ρ ^ m.degree) :=
  ⟨(if · = m then n else 0), fun _ => by dsimp only; rw [coeff_monomial]; split_ifs; exacts [h, .zero], by simp⟩
theorem zero : Majorant S ρ (0 : MvPowerSeries σ A) 0 := by simpa using monomial (S := S) (ρ := ρ) .zero (0 : σ →₀ ℕ)
theorem one : Majorant S ρ (1 : MvPowerSeries σ A) 1 := by simpa using monomial (S := S) (ρ := ρ) .one (0 : σ →₀ ℕ)
theorem neg (h : Majorant S ρ f r) : Majorant S ρ (-f) r := h.imp fun _ h => ⟨(h.1 · |>.neg), h.2⟩
theorem add : Majorant S ρ f r → Majorant S ρ g s → Majorant S ρ (f + g) (r + s)
  | ⟨_, a, x⟩, ⟨_, b, y⟩ => ⟨_, fun m => (a m).add (b m), by simpa [add_mul, ENNReal.tsum_add] using add_le_add x y⟩
theorem mul : Majorant S ρ f r → Majorant S ρ g s → Majorant S ρ (f * g) (r * s)
  | ⟨c, a, x⟩, ⟨d, b, y⟩ => ⟨fun m => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, c p.1 * d p.2, fun m => coeff_mul m f g ▸ HasGeneratedWeightLeCost.sum fun p _ => (a p.1).mul (b p.2), by
    grw [← x, ← y, ← ENNReal.tsum_mul_right]
    simp only [← ENNReal.tsum_mul_left]
    rw [← ENNReal.tsum_prod, ← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq, ENNReal.tsum_sigma']
    refine ENNReal.tsum_le_tsum fun m => ?_
    rw [tsum_fintype, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_coe_sort]
    refine Finset.sum_le_sum fun ⟨p, e⟩ _ => ?_
    obtain rfl := Finset.HasAntidiagonal.mem_antidiagonal.1 e
    simp [pow_add, mul_mul_mul_comm]⟩
theorem pow (h : Majorant S ρ f r) : ∀ n : ℕ, Majorant S ρ (f ^ n) (r ^ n)
  | 0 => by simpa using one
  | n + 1 => by simpa only [pow_succ] using (h.pow n).mul h
theorem sum {t : Finset I} {f : I → MvPowerSeries σ A} {r : I → ℝ≥0∞} (h : ∀ i ∈ t, Majorant S ρ (f i) (r i)) : Majorant S ρ (∑ i ∈ t, f i) (∑ i ∈ t, r i) := by
  induction t using Finset.cons_induction with
  | empty => exact zero
  | cons a t _ ih => simpa only [Finset.sum_cons] using (h a (by simp)).add (ih fun i m => h i (by simp [m]))
theorem cost {C n : ℕ} (h : Majorant S (C : ℝ≥0∞)⁻¹ f n) (pos : 0 < C) (m) : HasGeneratedWeightLeCost S (f.coeff m) (n * C ^ m.degree) := h.elim fun c ⟨h, l⟩ => (h m).le <| by
  have := (ENNReal.le_tsum m).trans l
  rw [← ENNReal.inv_pow, ENNReal.mul_inv_le_iff (by positivity) (by simp)] at this; exact mod_cast this
end Majorant

local instance instNeBotProdFinsetNatAtTop : (atTop : Filter (Finset A × ℕ)).NeBot := prod_atTop_atTop_eq (α := Finset A) (β := ℕ) ▸ inferInstance

def IsTame (f : MvPowerSeries σ A) : Prop := ∃ n : ℕ, ∀ᶠ p : Finset A × ℕ in atTop, Majorant p.1 (p.2 : ℝ≥0∞)⁻¹ f n

theorem Majorant.isTame {S : Finset A} {C : ℕ} (h : Majorant S (C : ℝ≥0∞)⁻¹ f r) (fin : r ≠ ⊤) : IsTame f :=
  (ENNReal.exists_nat_gt fin).imp fun _ l => (eventually_ge_atTop (S, C)).mono fun _ e => h.mono e.1 (by simpa using e.2) l.le

theorem isTame_monomial (m : σ →₀ ℕ) (a : A) : IsTame (monomial m a) := Majorant.isTame (S := {a}) (C := 1) (.monomial (.mem (by simp)) m) (by simp)

variable (A σ) in
def tame : Subring (MvPowerSeries σ A) where
  carrier := {f | IsTame f}
  zero_mem' := by simpa using isTame_monomial (0 : σ →₀ ℕ) (0 : A)
  one_mem' := isTame_monomial 0 1
  neg_mem' h := h.imp fun _ h => h.mono fun _ => .neg
  add_mem' | ⟨m, h⟩, ⟨n, k⟩ => ⟨m + n, (h.and k).mono fun _ h => mod_cast h.1.add h.2⟩
  mul_mem' | ⟨m, h⟩, ⟨n, k⟩ => ⟨m * n, (h.and k).mono fun _ h => mod_cast h.1.mul h.2⟩

theorem coe_mem_tame (G : MvPolynomial σ A) : ↑G ∈ tame A σ := by
  induction G using MvPolynomial.induction_on' with
  | monomial m a => exact MvPolynomial.coe_monomial m a ▸ isTame_monomial ..
  | add _ _ x y => exact add_mem x y

theorem IsTame.small (h : IsTame f) (z : f.constantCoeff = 0) (pos : 0 < r) : ∀ᶠ p : Finset A × ℕ in atTop, Majorant p.1 (p.2 : ℝ≥0∞)⁻¹ f r := by
  obtain ⟨n, h⟩ := h
  obtain ⟨⟨S, C⟩, c, h, l⟩ := h.exists
  obtain ⟨K, p, hK⟩ := ENNReal.exists_nat_pos_inv_mul_lt (ENNReal.natCast_ne_top n) pos.ne'
  refine (eventually_ge_atTop (S, K * C)).mono fun _ e => .mono (S := S) (ρ := (K : ℝ≥0∞)⁻¹ * (C : ℝ≥0∞)⁻¹) ⟨fun m => if m = 0 then 0 else c m, fun m => ?_, ?_⟩ e.1 ?_ hK.le
  · by_cases e : m = 0 <;> simp [e, z, HasGeneratedWeightLeCost.zero, h]
  · grw [← l, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun m => ?_
    by_cases e : m = 0 <;> simp only [e, ite_true, ite_false, Nat.cast_zero, zero_mul, zero_le]
    grw [mul_pow, pow_le_of_le_one zero_le (by simpa) (by simpa [Finsupp.degree_eq_zero_iff]), mul_left_comm]
  · rw [← ENNReal.mul_inv (by simp) (by simp), ENNReal.inv_le_inv]; exact mod_cast e.2

theorem tsum_degree : ∑' m : σ →₀ ℕ, (2⁻¹ : ℝ≥0∞) ^ m.degree ≤ 2 ^ card σ := ENNReal.summable.tsum_le_of_sum_le fun s => calc
  _ = ∑ m ∈ s.image (⇑), ∏ j, (2⁻¹ : ℝ≥0∞) ^ m j := by rw [Finset.sum_image DFunLike.coe_injective.injOn]; simp [Finsupp.degree_eq_sum, Finset.prod_pow_eq_pow_sum]
  _ ≤ ∏ j, ∑ n ∈ s.image (· j), (2⁻¹ : ℝ≥0∞) ^ n := by
    rw [Finset.prod_univ_sum]; exact Finset.sum_le_sum_of_subset (Finset.image_subset_iff.2 fun _ m => Fintype.mem_piFinset.2 fun _ => Finset.mem_image_of_mem _ m)
  _ ≤ _ := Finset.prod_le_pow_card _ _ _ fun _ _ => (ENNReal.sum_le_tsum _).trans (by simp)

theorem tame_of_root (P : Polynomial (tame A σ)) (root : P.aeval f = 0) (simple : IsUnit (P.derivative.aeval f)) : f ∈ tame A σ := by
  let c (a : A) : tame A σ := ⟨C a, isTame_monomial 0 a⟩
  obtain ⟨v, hv⟩ := (simple.map constantCoeff).exists_left_inv
  obtain ⟨z, hz⟩ : ∃ z, z + C f.constantCoeff = f := ⟨_, sub_add_cancel ..⟩
  have z₀ : z.constantCoeff = 0 := by simpa using congr(constantCoeff $hz)
  have const (Q : Polynomial (tame A σ)) : (Q.coeff 0).1.constantCoeff = (Q.aeval z).constantCoeff := by rw [Polynomial.aeval_def, Polynomial.hom_eval₂, z₀, Polynomial.eval₂_at_zero]; rfl
  obtain ⟨Q, fix, q₀, q₁⟩ : ∃ Q : Polynomial (tame A σ), Q.aeval z = z ∧ (Q.coeff 0).1.constantCoeff = 0 ∧ (Q.derivative.coeff 0).1.constantCoeff = 0 := by
    refine ⟨.X - .C (c v) * P.comp (.X + .C (c f.constantCoeff)), ?_⟩
    simp [↓const, Polynomial.derivative_comp, Polynomial.aeval_comp, show ∀ a, algebraMap _ (MvPowerSeries σ A) (c a) = C a from fun _ => rfl, hz, root, z₀, hv]
  replace q₁ : (Q.coeff 1).1.constantCoeff = 0 := by simpa [Polynomial.coeff_derivative] using q₁
  rw [← hz]; refine add_mem ?_ (c _).2
  let F (x : MvPowerSeries σ A) := ∑ j : Fin Q.natDegree, (Q.coeff (j + 2)).1 * x ^ (j + 2 : ℕ) + Q.coeff 1 * x + Q.coeff 0
  replace fix : F z = z := .trans (by
    rw [Polynomial.aeval_eq_sum_range' (n := Q.natDegree + 2) (by simp), Finset.sum_range_succ', Finset.sum_range_succ']; simp [F, Finset.sum_range, Subring.smul_def]) fix
  have near (n : ℕ) : n + 1 ≤ (F^[n] 0 - z).order := by
    have pos {x : MvPowerSeries σ A} := one_le_order_iff_constCoeff_eq_zero (f := x)
    induction n with
    | zero => simpa [pos]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← fix]; generalize F^[n] 0 = x at *
      have x₀ : x.constantCoeff = 0 := by simpa [z₀] using pos.1 (le_add_self.trans ih)
      rw [show F x - F z = (∑ j : Fin Q.natDegree, (Q.coeff (j + 2)).1 * ∑ i ∈ .range (j + 2), x ^ i * z ^ (j + 2 - 1 - i : ℕ) + Q.coeff 1) * (x - z) by
        simp only [add_mul, Finset.sum_mul _ (fun _ : Fin _ => _), mul_assoc, geom_sum₂_mul]; simp only [F, mul_sub, Finset.sum_sub_distrib]; ring, mul_comm]
      refine (add_le_add ih (pos.2 ?_)).trans le_order_mul
      simp [x₀, z₀, q₁, Finset.sum_range_succ']
  choose n hn using fun j : Fin Q.natDegree => (Q.coeff (j + 2)).2
  obtain ⟨θ, pos, one, small⟩ : ∃ θ : NNReal, 0 < θ ∧ θ ≤ 1 ∧ (∑ j, (n j : NNReal)) * θ ≤ 3⁻¹ :=
    (exists_pos_mul_lt (a := (3⁻¹ : NNReal)) (by simp) (∑ j, (n j : NNReal))).elim fun θ h => ⟨min θ 1, by simp [h.1], by simp, by grw [min_le_left, h.2]⟩
  obtain ⟨⟨S, K⟩, ⟨hn, -, (hK : 0 < K)⟩, a, b⟩ := (((eventually_all.2 hn).and (eventually_ge_atTop (∅, 1))).and
    ((IsTame.small (r := (3⁻¹ * θ : NNReal)) (Q.coeff 0).2 q₀ (by positivity)).and (IsTame.small (r := (3⁻¹ : NNReal)) (Q.coeff 1).2 q₁ (by simp)))).exists
  have bound (i : ℕ) : Majorant S (K : ℝ≥0∞)⁻¹ (F^[i] 0) θ := by
    induction i with
    | zero => exact .le .zero zero_le
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      refine (((Majorant.sum fun j _ => (hn j).mul (ih.pow (j + 2))).add (b.mul ih)).add a).le ?_
      norm_cast
      grw [Finset.sum_le_sum (g := fun j => n j * θ * θ) fun j _ => by grw [pow_add, pow_le_one' one]; simp [sq, mul_assoc], ← Finset.sum_mul, ← Finset.sum_mul, small]
      apply le_of_eq; ring
  refine Majorant.isTame (S := S) (C := K * 2) ⟨fun m => 1 * K ^ m.degree, fun m => ?_, (ENNReal.tsum_le_tsum fun m => ?_).trans tsum_degree⟩ (by simp)
  · rw [← sub_eq_zero.1 ((map_sub ..).symm.trans (coeff_of_lt_order (d := m) ((near m.degree).trans_lt' (mod_cast Nat.lt_succ_self _))))]
    exact ((bound _).le (mod_cast one)).cost hK m
  · simp [← mul_pow, ENNReal.mul_inv, ← mul_assoc, ENNReal.mul_inv_cancel, hK.ne']

theorem _root_.Arakelov.Digits.series {u : I → ℕ} {f : I → tame A σ} {m : I → σ →₀ ℕ} (h : Digits u f) (l : Short u (m · |>.degree)) : Digits u fun i => (f i).1.coeff (m i) := by
  obtain ⟨T, n, fin, few, h⟩ := h.cost
  choose b hb using fun t : tame A σ => t.2
  obtain ⟨⟨S, K⟩, hb, -, pos⟩ := ((fin.eventually_all.2 fun t _ => hb t).and (eventually_ge_atTop (∅, 1))).exists
  obtain ⟨e, he⟩ := (fin.eventually_all.2 fun t _ => eventually_ge_atTop (b t)).exists
  refine .cost_digits_of_hasFewDigits S.finite_toSet ((few.pow (e + 1)).mul (l.pow K)) fun i => Majorant.cost ?_ pos _
  specialize h i; generalize f i = g, n i = c at h
  induction h with
  | zero => exact .le .zero zero_le
  | one => simpa using .one
  | mem m => exact (hb _ m).le (Nat.cast_le.2 ((he _ m).trans (e.le_succ.trans Nat.lt_two_pow_self.le)))
  | neg _ h => exact h.neg
  | add _ _ x y => exact (x.add y).le (mod_cast pow_add_pow_le (by simp) (by simp) (by simp))
  | mul _ _ x y => simpa [mul_pow] using x.mul y
  | le _ l h => exact h.le (by gcongr)

theorem Fibre.tame {k ν : Type} [Field k] [Fintype ν] (Φ : Fibre k σ ν) {g} (m : g ∈ Φ.regular) : g ∈ tame (ν → k) σ := by
  classical
  obtain ⟨p, e⟩ := Φ.integral
  let P : Polynomial (MvPolynomial σ k) := .X ^ card ν - ∑ j, .C (p j) * .X ^ j.1
  have lt := Polynomial.degree_sum_fin_lt p
  have root : P.eval₂ plain.toRingHom Φ.y = 0 := by simp [P, Polynomial.eval₂_finsetSum, e]
  let ι : MvPolynomial σ k →+* Transfer.tame (ν → k) σ := plain.toRingHom.codRestrict _ fun G => coe_mem_tame (G.map (algebraMap k (ν → k)))
  have ev (P : Polynomial _) : (P.map ι).aeval Φ.y = P.eval₂ plain.toRingHom Φ.y := Polynomial.eval₂_map ..
  have const (P : Polynomial _) (v) : (P.eval₂ plain.toRingHom Φ.y).constantCoeff v = (P.map MvPolynomial.constantCoeff).eval (Φ.y.constantCoeff v) := by
    rw [Polynomial.eval_map]
    exact (P.hom_eval₂ _ ((Pi.evalRingHom (fun _ => k) v).comp constantCoeff) _).trans (congrArg (P.eval₂ · _) (RingHom.ext fun G => coeff_plain G 0 v))
  have y := tame_of_root (P.map ι) ((ev P).trans root) <| isUnit_iff_constantCoeff.2 <| Pi.isUnit_iff.2 fun v => by
    have : P.map MvPolynomial.constantCoeff = ∏ v, (.X - .C (Φ.y.constantCoeff v)) :=
      Polynomial.eq_of_monic_of_dvd_of_natDegree_le (Polynomial.monic_prod_X_sub_C ..) ((Polynomial.monic_X_pow_sub lt).map _)
        (Fintype.prod_dvd_of_coprime (Polynomial.pairwise_coprime_X_sub_C Φ.distinct) fun v => Polynomial.dvd_iff_isRoot.2 (by rw [Polynomial.IsRoot, ← const, root]; rfl))
        (by grw [Polynomial.natDegree_map_le, Polynomial.natDegree_sub_le, Polynomial.natDegree_le_of_degree_le lt.le]; simp)
    rw [Polynomial.derivative_map, ev, const, ← Polynomial.derivative_map]
    exact ((this ▸ Polynomial.separable_prod_X_sub_C_iff.2 Φ.distinct).aeval_derivative_ne_zero ((const P v).symm.trans (by rw [root]; rfl))).isUnit
  have order {f} : f ∈ Φ.order → f ∈ Transfer.tame (ν → k) σ := fun ⟨p, e⟩ => e ▸ Φ.frame_apply p ▸ sum_mem fun _ _ => mul_mem (ι _).2 (_root_.pow_mem y _)
  obtain ⟨h, a, u, b⟩ := m
  exact tame_of_root (.C ⟨h, order a⟩ * .X - .C ⟨_, order b⟩) (by simp; exact sub_self _) (by simpa)

end Arakelov.Transfer
