import Gln.AbelianVarieties.PadicPeriodBound.JetGap.Gap.Statement
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.MonomialMatrices.MonomialCounts
import Gln.AbcConjecture.Foundations.HarderNarasimhan.IntegerSteps.IntegerFiltrations
import Gln.AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.InjectiveImageLength
import Mathlib.Data.Nat.Choose.Vandermonde

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundJetGap.Gap.Crv
open AbcFoundations HCone HeightLimitLattices PeriodBoundGradedLattices
open HeightLimitLattices.Gr FiniteLengthSystem Tower Tower.Sight Classical

set_option backward.isDefEq.respectTransparency false
variable {V : Type} [Fintype V] {T : ℕ}

open MvPolynomial in
theorem shift_apply (b : V → ℚ) (d e : Mon V T) :
    shift T b d e = ∏ v, ((e.1 v).choose (d.1 v) : ℚ) * b v ^ (e.1 v - d.1 v) := by
  have : (e.1.prod fun v k => (X v + C (b v)) ^ k : MvPolynomial V ℚ) = ∑ f ∈ piFinset fun v => Finset.range (e.1 v + 1),
      monomial (Finsupp.equivFunOnFinite.symm f) (∏ v, ((e.1 v).choose (f v) : ℚ) * b v ^ (e.1 v - f v)) := by
    rw [Finsupp.prod_fintype _ _ (by simp)]
    simp only [add_pow]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    simp only [map_mul, map_pow, map_natCast, Finsupp.equivFunOnFinite_symm_apply_apply]
    ring
  rw [shift, this, coeff_sum, Finset.sum_eq_single (fun v => d.1 v)]
  · rw [coeff_monomial, if_pos (by ext; simp)]
  · exact fun f _ n => by rw [coeff_monomial, if_neg fun a => n (by rw [← a]; rfl)]
  · intro h
    obtain ⟨v, h⟩ := not_forall.1 (mt mem_piFinset.2 h)
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (by
      rw [Nat.choose_eq_zero_of_lt (by simpa using h), Nat.cast_zero, zero_mul]), monomial_zero]
    rfl
theorem shift_le {b : V → ℚ} {d e : Mon V T} (h : shift T b d e ≠ 0) : d.1 ≤ e.1 := fun v => by
  rw [shift_apply] at h
  by_contra! k
  exact h (Finset.prod_eq_zero (Finset.mem_univ v) (by rw [Nat.choose_eq_zero_of_lt k, Nat.cast_zero, zero_mul]))
theorem deg_le {d e : V →₀ ℕ} (h : d ≤ e) : d.degree ≤ e.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
  exact Finset.sum_le_sum fun v _ => h v
def mk (c : V →₀ ℕ) (h : c.degree ≤ T) : Mon V T := ⟨c, h⟩
def der (α : V →₀ ℕ) : Matrix (Mon V T) (Mon V T) ℚ := fun d e => if e.1 = d.1 + α then ∏ v, ((e.1 v).choose (α v) : ℚ) else 0
theorem der_comm (α : V →₀ ℕ) (b : V → ℚ) : shift T b * der α = der α * shift T b := by
  ext d e
  rw [Matrix.mul_apply, Matrix.mul_apply]
  by_cases h : d.1 + α ≤ e.1
  · have a : α ≤ e.1 := le_add_self.trans h
    rw [Finset.sum_eq_single (mk (e.1 - α) ((deg_le tsub_le_self).trans e.2)) (fun f _ n => mul_eq_zero_of_right _
        (if_neg fun k => n (Subtype.ext (by simp [mk, k])))) (by simp),
      Finset.sum_eq_single (mk (d.1 + α) ((deg_le h).trans e.2)) (fun f _ n => mul_eq_zero_of_left
        (if_neg fun k => n (Subtype.ext k)) _) (by simp), der, der, if_pos (by exact (tsub_add_cancel_of_le a).symm), if_pos (by rfl),
      shift_apply, shift_apply, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    have := congrArg (Nat.cast (R := ℚ)) (Nat.choose_mul (n := e.1 v) (k := d.1 v + α v) (s := α v) le_add_self)
    rw [Nat.add_sub_cancel] at this
    push_cast at this
    change ((e.1 v - α v).choose _ : ℚ) * _ ^ (e.1 v - α v - _) * _ =
      (d.1 v + α v).choose _ * ((e.1 v).choose (d.1 v + α v) * _ ^ (e.1 v - (d.1 v + α v)))
    rw [Nat.sub_sub, add_comm (α v)]
    linear_combination -(b v ^ (e.1 v - (d.1 v + α v))) * this
  · rw [Finset.sum_eq_zero fun f _ => ?_, Finset.sum_eq_zero fun f _ => ?_]
    · by_contra k
      have := shift_le (right_ne_zero_of_mul k)
      exact left_ne_zero_of_mul k (if_neg fun a => h (by rwa [← a]))
    · by_contra k
      have := shift_le (left_ne_zero_of_mul k)
      exact right_ne_zero_of_mul k (if_neg fun a => h (by rw [a]; gcongr))
theorem shift_up (v₀ : V) (u : ℚ) (c : V →₀ ℕ) (d : Mon V T) : ∃ z : ℕ × ℕ → ℚ, ∀ (r : ℕ) (e : Mon V T),
    e.1 = c + Finsupp.single v₀ r → shift T (Pi.single v₀ u) d e =
      ∑ i ∈ Finset.HasAntidiagonal.antidiagonal (d.1 v₀), z i * ((r.choose i.2 : ℚ) * u ^ (r - i.2)) := by
  refine ⟨fun i => (∏ v ∈ Finset.univ.erase v₀, ((c v).choose (d.1 v) : ℚ) * 0 ^ (c v - d.1 v)) *
    ((c v₀).choose i.1 * u ^ (c v₀ - i.1)), fun r e h => ?_⟩
  rw [shift_apply, ← Finset.prod_erase_mul _ _ (Finset.mem_univ v₀), h]
  simp only [mul_assoc, ← Finset.mul_sum]
  congr 1
  · exact Finset.prod_congr rfl fun v a => by
      have := Finset.ne_of_mem_erase a
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne this, Pi.single_eq_of_ne this, add_zero]
  rw [Finsupp.add_apply, Finsupp.single_eq_same, Pi.single_eq_same, Nat.add_choose_eq, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i a => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at a
  rcases lt_or_ge (c v₀) i.1 with k | k
  · simp [Nat.choose_eq_zero_of_lt k]
  rcases lt_or_ge r i.2 with l | l
  · simp [Nat.choose_eq_zero_of_lt l]
  rw [show c v₀ + r - d.1 v₀ = c v₀ - i.1 + (r - i.2) by omega, pow_add]
  push_cast; ring

def Gd (n e : ℕ) (c : Mon V T) : Prop := c.1.degree + n ≤ T ∧ c.1.degree % n + e ≤ n
theorem count (v₀ : V) {k n e q : ℕ} {η : ℝ} (n0 : 0 < n) (h₁ : (1 + card V * (1 / (k + 1 : ℝ))) ^ n ≤ 1 + η) (h₂ : q * e ≤ n)
    (h₃ : 1 ≤ q * η) : (1 - 2 * η) * card (Mon V (k + n)) ≤ (Finset.univ.filter (Gd (V := V) (T := k + n) n e)).card := by
  let p : Mon V k → Prop := fun c => c.1.degree % n + e ≤ n
  have a := Ta.card_grow (V := V) (k := k) le_rfl n
  have b : (Finset.univ.filter p).card ≤ (Finset.univ.filter (Gd (V := V) (T := k + n) n e)).card :=
    Finset.card_le_card_of_injOn (fun c => ⟨c.1, c.2.trans le_self_add⟩) (fun c a => by
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at a ⊢
      exact ⟨Nat.add_le_add_right c.2 _, a⟩) fun _ _ _ _ a => Subtype.ext (congrArg Subtype.val a :)
  have ie : ∀ i : Fin q, i * e + e ≤ n := fun i => le_trans (by have := i.2; nlinarith) h₂
  have key : ∀ (x y i j : ℕ), ¬x % n + e ≤ n → ¬y % n + e ≤ n → j * e + e ≤ n → x + i * e = y + j * e → ¬i < j := fun x y i j a b c d l => by
    have : i * e + e ≤ j * e := by nlinarith
    have := Nat.div_add_mod x n
    have := Nat.div_add_mod y n
    have := Nat.mod_lt x n0
    have := Nat.mod_lt y n0
    rcases le_or_gt (x / n) (y / n) with g | g
    · have := Nat.mul_le_mul_left n g; omega
    · have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt g)
      rw [Nat.mul_succ] at this; omega
  have c := Fintype.card_le_of_injective (fun x : {c // ¬p c} × Fin q => mk (T := k + n) (x.1.1.1 + Finsupp.single v₀ (x.2 * e)) (by
      have := x.1.1.2
      have := ie x.2
      rw [map_add, Finsupp.degree_single]; omega)) fun x y a => by
    have a : x.1.1.1 + Finsupp.single v₀ (x.2 * e) = y.1.1.1 + Finsupp.single v₀ (y.2 * e) := congrArg Subtype.val a
    have b := congrArg Finsupp.degree a
    simp only [map_add, Finsupp.degree_single] at b
    have c : x.2 = y.2 := Fin.ext (le_antisymm (not_lt.1 (key _ _ _ _ y.1.2 x.1.2 (ie _) b.symm))
      (not_lt.1 (key _ _ _ _ x.1.2 y.1.2 (ie _) b)))
    rw [c] at a
    exact Prod.ext (Subtype.ext (Subtype.ext (add_right_cancel a))) c
  have d := Finset.card_filter_add_card_filter_not (s := Finset.univ) p
  rw [card_prod, card_fin, card_subtype] at c
  rw [Finset.card_univ] at d
  have η0 : 0 ≤ η := by
    by_contra! l
    nlinarith [Nat.cast_nonneg (α := ℝ) q]
  replace a := a.trans (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg _))
  rw [← d] at a
  generalize (Finset.univ.filter p).card = x at *
  generalize (Finset.univ.filter fun c => ¬p c).card = y at *
  generalize card (Mon V (k + n)) = N at *
  have b' : (x : ℝ) ≤ _ := Nat.cast_le.2 b
  have c' : (y : ℝ) * q ≤ N := by exact_mod_cast c
  have y0 : (0 : ℝ) ≤ y := Nat.cast_nonneg _
  have N0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have y1 : (y : ℝ) ≤ η * N := by nlinarith
  push_cast at a
  refine le_trans (le_of_mul_le_mul_left ?_ (show 0 < 1 + η by linarith)) b'
  nlinarith [mul_nonneg η0 N0, mul_nonneg η0 (mul_nonneg η0 N0)]

variable {A : Arith} {ι : Type} [Fintype ι]
def el (S : A.M.Sub Unit) : Submodule ℚ A.M.W := S.1.comap (LinearMap.pi fun _ => LinearMap.id)
theorem tri (U : A.M.Sub ι) (d : ι → ℕ) (Z : ι → A.M.Sub Unit) (s : Finset ι)
    (h : ∀ c ∈ s, ∀ u ∈ el (Z c), ∃ f ∈ U.1, f c = u ∧ ∀ x ≠ c, d x ≤ d c → f x = 0) : ∑ c ∈ s, lg (Z c) ≤ lg U := by
  let K : Finset ι → A.M.Sub ι := fun s => U ⊓ s.inf fun c => PP.Sub.comap (sel ℚ fun _ : Unit => c) ⊥
  suffices ∑ c ∈ s, lg (Z c) + lg (K s) ≤ lg U by linarith [length_nonneg₃ (K s)]
  induction s using Finset.induction_on_max_value d with
  | empty => simp [K]
  | insert c s n m ih =>
    have a := ih fun x b => h x (Finset.mem_insert_of_mem b)
    have b := length_eq_map_add_ker (sel ℚ fun _ : Unit => c) (K s)
    have e : K (insert c s) = K s ⊓ PP.Sub.comap (sel ℚ fun _ : Unit => c) ⊥ := by
      simp only [K, Finset.inf_insert]; ac_rfl
    have g : Z c ≤ (K s).map (sel ℚ fun _ : Unit => c) := fun u k => by
      obtain ⟨f, x, y, z⟩ := h c (Finset.mem_insert_self _ _) (u ()) k
      exact PP.Sub.mem_map_selection_iff.2 ⟨f, ⟨x, PP.Sub.mem_finset_inf.2 fun j l => PP.Sub.mem_comap_selection_iff.2
        (funext fun _ => z j (fun o => n (o ▸ l)) (m j l))⟩, funext fun _ => y⟩
    rw [Finset.sum_insert n, e]
    linarith [length_mono₂ g]
open PeriodBoundGradedLattices.Gr in
theorem mem_cuts {d : ι → ℕ} {b : ℕ} {f} (h : ∀ x, d x ≠ b → f x = 0) (k) (S : A.M.Sub ι) : f ∈ S.1 → f ∈ (cuts (bit d) k S).1 :=
  cuts_ind (p := fun S => f ∈ S.1) (fun i S a => by
    by_cases e : b / 2 ^ i % 2 = 0
    · refine Submodule.mem_sup_right ⟨f, a, (act_prj _ _).trans (funext fun x => ?_)⟩
      unfold pv; split_ifs with o
      exacts [rfl, (h x fun g => o (by rwa [bit, g])).symm]
    · refine Submodule.mem_sup_left ⟨a, (act_prj _ _).trans (funext fun x => ?_)⟩
      unfold pv; split_ifs with o
      exacts [h x fun g => e (by rwa [bit, g] at o), rfl]) k S
theorem isUnit_blockDiagonal_of_triangular_inverse [DecidableEq ι] {d : ι → ℕ} {t t' : Matrix ι ι ℚ} (h : ∀ a b, d a < d b → t a b = 0) (h' : ∀ a b, d a < d b → t' a b = 0)
    (e : t * t' = 1) : IsUnit (Matrix.of fun a b => if d a = d b then t a b else 0) := by
  refine IsUnit.of_mul_eq_one (Matrix.of fun a b => if d a = d b then t' a b else 0) ?_
  ext a b
  by_cases k : d a = d b
  · rw [← e]
    refine Finset.sum_congr rfl fun c _ => ?_
    rcases lt_trichotomy (d a) (d c) with l | l | l
    · simp [h a c l]
    · simp [← l, k]
    · simp [h' c b (k ▸ l)]
  · rw [Matrix.one_apply_ne fun o => k (congrArg d o)]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases l : d a = d c
    · simp [← l, k]
    · simp [l]

open HarderNarasimhan.IntegerSteps Fil in
theorem innerProduct_eq_double_sum {L : Type} [RkLat L] {x y : Fil L} {R : ℕ} (a : IntStep x) (b : IntStep y) (c : Within x R) (d : Within y R) :
    ip x y = R ^ 2 * mass L + ∑ i ∈ Finset.range (2 * R), ∑ j ∈ Finset.range (2 * R),
      ((val (x.step (R - i)) + val (y.step (R - j))) / 2 - val (x.step (R - i) ⊔ y.step (R - j))) := by
  have e := b.mean_eq d
  have : ∀ i ∈ Finset.range (2 * R), ∑ j ∈ Finset.range (2 * R),
      ((val (x.step (R - i)) + val (y.step (R - j))) / 2 - val (x.step (R - i) ⊔ y.step (R - j))) =
      ip (ind (x.step (R - i))) y - (y.mean + R * mass L) / 2 := fun i _ => by
    have := b.inner_indicator_add_eq_sum_val d (x.step (R - i))
    rw [Finset.sum_congr rfl fun (j : ℕ) _ => eq_sub_of_add_eq' (ValLat.modular (x.step (R - i)) (y.step (R - j)))] at this
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] at this ⊢
    linarith
  rw [Finset.sum_congr rfl this, a.inner_eq_sum_steps c, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring

end PeriodBoundJetGap.Gap.Crv
