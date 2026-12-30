import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.LevelInvertible
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.TaylorSeries.Recursion

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
open Raw

section
variable {q : ℕ}

def derivativeTableAtZero (F : (Fin q → ℂ) → ℂ) (α : Fin q →₀ ℕ) : ℂ := (α.toMultiset.toList.foldr partialDerivAt F) 0

theorem derivativeTableAtZero_zero (F : (Fin q → ℂ) → ℂ) : derivativeTableAtZero F 0 = F 0 := by simp [derivativeTableAtZero]

theorem derivativeTableAtZero_eq_factorial_mul_coeff (F : (Fin q → ℂ) → ℂ) (α : Fin q →₀ ℕ) :
    derivativeTableAtZero F α = (∏ k, ((α k).factorial : ℂ)) * MvPowerSeries.coeff α (tc F) := by
  rw [coeff_taylorSeries_apply, mul_div_assoc', mul_div_cancel_left₀ _ (prod_factorial_cast_ne_zero α)]; rfl

theorem derivativeTableAtZero_add_single {F : (Fin q → ℂ) → ℂ} (hF : AnalyticAt ℂ F 0) (k : Fin q) (α : Fin q →₀ ℕ) :
    derivativeTableAtZero F (α + Finsupp.single k 1) = derivativeTableAtZero (partialDerivAt k F) α := by
  have hv := foldr_partialDeriv_toList_eq (F := F) (d := α + Finsupp.single k 1) (l := α.toMultiset.toList ++ [k])
    (by rw [← Multiset.coe_add, Multiset.coe_toList, Finsupp.toMultiset_add,
      Finsupp.toMultiset_single, one_nsmul, Multiset.coe_singleton]) hF
  unfold derivativeTableAtZero; rw [hv, List.foldr_append]; rfl

theorem derivativeTableAtZero_mul {F G : (Fin q → ℂ) → ℂ} (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0) (α : Fin q →₀ ℕ) :
    derivativeTableAtZero (fun z => F z * G z) α = hm (derivativeTableAtZero F) (derivativeTableAtZero G) α := by
  simp only [derivativeTableAtZero_eq_factorial_mul_coeff, hm, taylorSeries_mul₄ hF hG, MvPowerSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  have key : ∀ k, ((α k).factorial : ℂ) = (((α k).choose (x.1 k) : ℕ) : ℂ) * (x.1 k).factorial * (x.2 k).factorial := by
    intro k
    have e : α k = x.1 k + x.2 k := by rw [← hx']; rfl
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (x.1 k) (x.2 k))
    rw [Nat.add_sub_cancel_left] at this
    rw [e]; exact_mod_cast this.symm
  rw [Finset.prod_congr rfl fun k _ => key k, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  push_cast; ring

theorem derivativeTableAtZero_sub {F G : (Fin q → ℂ) → ℂ} (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0) (α : Fin q →₀ ℕ) :
    derivativeTableAtZero (fun z => F z - G z) α = derivativeTableAtZero F α - derivativeTableAtZero G α :=
  foldr_partialDeriv_sub F G _ (show (0 : Fin q → ℂ) ∈ {z | AnalyticAt ℂ F z} ∩ {z | AnalyticAt ℂ G z} from ⟨hF, hG⟩)

theorem derivativeTableAtZero_sum {J : Type} (s : Finset J) (c : J → ℂ) (H : J → (Fin q → ℂ) → ℂ)
    (h : ∀ j ∈ s, AnalyticAt ℂ (H j) 0) (α : Fin q →₀ ℕ) :
    derivativeTableAtZero (fun z => ∑ j ∈ s, c j * H j z) α = ∑ j ∈ s, c j * derivativeTableAtZero (H j) α :=
  foldr_partialDeriv_sum s c H _ (show (0 : Fin q → ℂ) ∈ {z | ∀ j ∈ s, AnalyticAt ℂ (H j) z} from h)

theorem partialDeriv_mul_of_differentiableAt {F G : (Fin q → ℂ) → ℂ} {z : Fin q → ℂ} (hF : DifferentiableAt ℂ F z)
    (hG : DifferentiableAt ℂ G z) (k : Fin q) :
    partialDerivAt k (fun w => F w * G w) z = partialDerivAt k F z * G z + F z * partialDerivAt k G z := by
  unfold partialDerivAt; rw [fderiv_fun_mul hF hG]; simp; ring

theorem partialDeriv_sub_const_mul₃ {F G : (Fin q → ℂ) → ℂ} {z : Fin q → ℂ} (hF : DifferentiableAt ℂ F z)
    (hG : DifferentiableAt ℂ G z) (c : ℂ) (k : Fin q) :
    partialDerivAt k (fun w => F w - c * G w) z = partialDerivAt k F z - c * partialDerivAt k G z := by
  unfold partialDerivAt; rw [fderiv_fun_sub hF (hG.const_mul c), fderiv_const_mul hG]; simp

theorem partialDeriv_comp_add_self {F : (Fin q → ℂ) → ℂ} {z : Fin q → ℂ} (hF : DifferentiableAt ℂ F (z + z)) (k : Fin q) :
    partialDerivAt k (fun w => F (w + w)) z = 2 * partialDerivAt k F (z + z) := by
  unfold partialDerivAt
  have e : fderiv ℂ (fun w => F (w + w)) z = _ :=
    (HasFDerivAt.comp z (g := F) (f := fun w => w + w) hF.hasFDerivAt
      ((hasFDerivAt_id z).add (hasFDerivAt_id z) : HasFDerivAt (fun w : Fin q → ℂ => w + w) _ z)).fderiv
  rw [e]; simp [two_mul]

theorem partialDeriv_comp_const_add {F : (Fin q → ℂ) → ℂ} (B : Fin q → ℂ) {z : Fin q → ℂ} (hF : DifferentiableAt ℂ F (B + z))
    (k : Fin q) : partialDerivAt k (fun w => F (B + w)) z = partialDerivAt k F (B + z) := by
  unfold partialDerivAt
  have e : fderiv ℂ (fun w => F (B + w)) z = _ :=
    (HasFDerivAt.comp z (g := F) (f := fun w => B + w) hF.hasFDerivAt
      ((hasFDerivAt_id z).const_add B : HasFDerivAt (fun w : Fin q → ℂ => B + w) _ z)).fderiv
  rw [e]; simp

theorem differentiable_sum_mul_coord (a : Fin q → ℂ) : Differentiable ℂ (fun z : Fin q → ℂ => ∑ j, a j * z j) := fun z =>
  (HasFDerivAt.fun_sum fun j _ => (hasFDerivAt_apply j z).const_mul (a j)).differentiableAt

def thetaInFlatCoordinate (A B : Fin q → ℂ) (f : (Fin q → ℂ) → ℂ) (z : Fin q → ℂ) : ℂ :=
  exp (-(A ⬝ᵥ ((1 / 2 : ℂ) • B + z))) * f (B + z)

theorem thetaInFlatCoordinate_eq (A B : Fin q → ℂ) (f : (Fin q → ℂ) → ℂ) : thetaInFlatCoordinate A B f =
    fun w => exp (-(A ⬝ᵥ ((1 / 2 : ℂ) • B))) * (exp (∑ j, (-A) j * w j) * f (B + w)) := by
  funext w
  rw [thetaInFlatCoordinate, ← mul_assoc, ← exp_add]
  congr 2
  simp [dotProduct, mul_add, Finset.sum_add_distrib]; ring

theorem differentiable_thetaInFlatCoordinate {A B : Fin q → ℂ} {f : (Fin q → ℂ) → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (thetaInFlatCoordinate A B f) := by
  rw [thetaInFlatCoordinate_eq]
  exact ((differentiable_sum_mul_coord _).cexp.mul (hf.comp ((differentiable_const B).add differentiable_id))).const_mul _

theorem partialDeriv_thetaInFlatCoordinate {A B : Fin q → ℂ} {f : (Fin q → ℂ) → ℂ} (hf : Differentiable ℂ f) (k : Fin q) :
    partialDerivAt k (thetaInFlatCoordinate A B f) = fun z => thetaInFlatCoordinate A B (partialDerivAt k f) z - A k * thetaInFlatCoordinate A B f z := by
  funext z
  simp only [thetaInFlatCoordinate_eq, partialDeriv_const_mul]
  rw [partialDeriv_mul_of_differentiableAt (F := fun w => exp (∑ j, (-A) j * w j)) (G := fun w => f (B + w))
    ((differentiable_sum_mul_coord _).cexp z) ((hf.comp ((differentiable_const B).add differentiable_id)) z),
    congrFun (partialDeriv_exp_linear_sum (-A) k) z, partialDeriv_comp_const_add B (hf _)]
  simp only [Pi.neg_apply]; ring

theorem thetaInFlatCoordinate_null_pow_four {ι : Type} [Fintype ι] (A B : Fin q → ℂ) (f : (Fin q → ℂ) → ℂ) (F : ι → (Fin q → ℂ) → ℂ)
    (c : ι → ℂ) (hc : ∀ z, f z ^ 4 = ∑ p, c p * F p (z + z)) :
    thetaInFlatCoordinate A B f 0 ^ 4 = ∑ p, c p * thetaInFlatCoordinate (A + A) (B + B) (F p) 0 := by
  simp only [thetaInFlatCoordinate, add_zero, mul_pow, hc B, Finset.mul_sum]
  have e : exp (-(A ⬝ᵥ ((1 / 2 : ℂ) • B))) ^ 4 = exp (-((A + A) ⬝ᵥ ((1 / 2 : ℂ) • (B + B)))) := by
    rw [← exp_nat_mul]; congr 1
    simp [add_dotProduct, dotProduct_add, dotProduct_smul]; ring
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [e]; ring

theorem thetaInFlatCoordinate_addition_formula {ι : Type} [Fintype ι] (A A' B B' : Fin q → ℂ) (fi fj : (Fin q → ℂ) → ℂ)
    (F : ι → (Fin q → ℂ) → ℂ) (c : ι × ι × ι × ι → ℂ)
    (hc : ∀ z w, fi (z + w) * fj (z - w) = ∑ p, c p * (F p.1 z * F p.2.1 z * (F p.2.2.1 w * F p.2.2.2 w)))
    (z : Fin q → ℂ) : thetaInFlatCoordinate (A + A') (B + B') fi (z + z) * thetaInFlatCoordinate (A - A') (B - B') fj 0 =
      ∑ p, c p * (thetaInFlatCoordinate A B (F p.1) z * thetaInFlatCoordinate A B (F p.2.1) z *
        (thetaInFlatCoordinate A' B' (F p.2.2.1) z * thetaInFlatCoordinate A' B' (F p.2.2.2) z)) := by
  simp only [thetaInFlatCoordinate]
  have e1 : B + B' + (z + z) = (B + z) + (B' + z) := by abel
  have e2 : B - B' + 0 = (B + z) - (B' + z) := by abel
  rw [e1, e2]
  set U := exp (-(A ⬝ᵥ ((1 / 2 : ℂ) • B + z)))
  set V := exp (-(A' ⬝ᵥ ((1 / 2 : ℂ) • B' + z)))
  have hX : exp (-((A + A') ⬝ᵥ ((1 / 2 : ℂ) • (B + B') + (z + z)))) *
      exp (-((A - A') ⬝ᵥ ((1 / 2 : ℂ) • (B - B') + 0))) = U * U * (V * V) := by
    simp only [U, V, ← exp_add]; congr 1
    simp only [add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      dotProduct_zero, add_zero]
    ring
  calc _ = exp (-((A + A') ⬝ᵥ ((1 / 2 : ℂ) • (B + B') + (z + z)))) *
        exp (-((A - A') ⬝ᵥ ((1 / 2 : ℂ) • (B - B') + 0))) * (fi ((B + z) + (B' + z)) * fj ((B + z) - (B' + z))) := by ring
    _ = U * U * (V * V) * ∑ p, c p * (F p.1 (B + z) * F p.2.1 (B + z) * (F p.2.2.1 (B' + z) * F p.2.2.2 (B' + z))) := by
        rw [hX, hc]
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring

theorem thetaInFlatCoordinate_wronskian {ι : Type} [Fintype ι] (A B : Fin q → ℂ) (F : ι → (Fin q → ℂ) → ℂ)
    (hF : ∀ p, Differentiable ℂ (F p)) (k : Fin q) (i j : ι) (c : ι × ι → ℂ)
    (hc : ∀ z, partialDerivAt k (F i) z * F j z - F i z * partialDerivAt k (F j) z = ∑ p, c p * (F p.1 z * F p.2 z)) (z : Fin q → ℂ) :
    partialDerivAt k (thetaInFlatCoordinate A B (F i)) z * thetaInFlatCoordinate A B (F j) z - thetaInFlatCoordinate A B (F i) z * partialDerivAt k (thetaInFlatCoordinate A B (F j)) z =
      ∑ p, c p * (thetaInFlatCoordinate A B (F p.1) z * thetaInFlatCoordinate A B (F p.2) z) := by
  rw [partialDeriv_thetaInFlatCoordinate (hF i), partialDeriv_thetaInFlatCoordinate (hF j)]
  simp only [thetaInFlatCoordinate]
  set E := exp (-(A ⬝ᵥ ((1 / 2 : ℂ) • B + z)))
  calc _ = E * E * (partialDerivAt k (F i) (B + z) * F j (B + z) - F i (B + z) * partialDerivAt k (F j) (B + z)) := by ring
    _ = _ := by rw [hc, Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring

theorem thetaInFlatCoordinate_hessian {ι : Type} [Fintype ι] (A B : Fin q → ℂ) (f : (Fin q → ℂ) → ℂ) (hf : ∀ z, AnalyticAt ℂ f z)
    (k k' : Fin q) (F : ι → (Fin q → ℂ) → ℂ) (c : ι × ι → ℂ)
    (hc : ∀ z, f z * partialDerivAt k (partialDerivAt k' f) z - partialDerivAt k f z * partialDerivAt k' f z = ∑ p, c p * (F p.1 z * F p.2 z)) (z : Fin q → ℂ) :
    thetaInFlatCoordinate A B f z * partialDerivAt k (partialDerivAt k' (thetaInFlatCoordinate A B f)) z - partialDerivAt k (thetaInFlatCoordinate A B f) z * partialDerivAt k' (thetaInFlatCoordinate A B f) z =
      ∑ p, c p * (thetaInFlatCoordinate A B (F p.1) z * thetaInFlatCoordinate A B (F p.2) z) := by
  have d0 : Differentiable ℂ f := fun z => (hf z).differentiableAt
  have d1 : Differentiable ℂ (partialDerivAt k' f) := fun z => (partialDeriv_analyticAt (hf z) k').differentiableAt
  have e : partialDerivAt k (partialDerivAt k' (thetaInFlatCoordinate A B f)) z = (thetaInFlatCoordinate A B (partialDerivAt k (partialDerivAt k' f)) z - A k * thetaInFlatCoordinate A B (partialDerivAt k' f) z) -
      A k' * (thetaInFlatCoordinate A B (partialDerivAt k f) z - A k * thetaInFlatCoordinate A B f z) := by
    rw [partialDeriv_thetaInFlatCoordinate d0 k', partialDeriv_sub_const_mul₃ (differentiable_thetaInFlatCoordinate d1 z) (differentiable_thetaInFlatCoordinate d0 z), partialDeriv_thetaInFlatCoordinate d1,
      partialDeriv_thetaInFlatCoordinate d0]
  rw [e, partialDeriv_thetaInFlatCoordinate d0 k, partialDeriv_thetaInFlatCoordinate d0 k']
  simp only [thetaInFlatCoordinate]
  set E := exp (-(A ⬝ᵥ ((1 / 2 : ℂ) • B + z)))
  calc _ = E * E * (f (B + z) * partialDerivAt k (partialDerivAt k' f) (B + z) - partialDerivAt k f (B + z) * partialDerivAt k' f (B + z)) := by ring
    _ = _ := by rw [hc, Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring

theorem thetaInFlatCoordinate_addition_formula_zero {ι : Type} [Fintype ι] (A A' B B' : Fin q → ℂ) (fi fj : (Fin q → ℂ) → ℂ)
    (F : ι → (Fin q → ℂ) → ℂ) (c : ι × ι × ι × ι → ℂ)
    (hc : ∀ z w, fi (z + w) * fj (z - w) = ∑ p, c p * (F p.1 z * F p.2.1 z * (F p.2.2.1 w * F p.2.2.2 w))) :
    thetaInFlatCoordinate (A + A') (B + B') fi 0 * thetaInFlatCoordinate (A - A') (B - B') fj 0 =
      ∑ p, c p * (thetaInFlatCoordinate A B (F p.1) 0 * thetaInFlatCoordinate A B (F p.2.1) 0 *
        (thetaInFlatCoordinate A' B' (F p.2.2.1) 0 * thetaInFlatCoordinate A' B' (F p.2.2.2) 0)) := by
  simpa using thetaInFlatCoordinate_addition_formula A A' B B' fi fj F c hc 0

theorem partialDeriv_addition_formula_at_zero {J : Type} [Fintype J] (G : (Fin q → ℂ) → ℂ) (C : ℂ) (c : J → ℂ) (H1 H2 H3 H4 : J → (Fin q → ℂ) → ℂ)
    (hG : AnalyticAt ℂ G 0) (h1 : ∀ p, AnalyticAt ℂ (H1 p) 0) (h2 : ∀ p, AnalyticAt ℂ (H2 p) 0)
    (h3 : ∀ p, AnalyticAt ℂ (H3 p) 0) (h4 : ∀ p, AnalyticAt ℂ (H4 p) 0)
    (hid : ∀ z, G (z + z) * C = ∑ p, c p * (H1 p z * H2 p z * (H3 p z * H4 p z))) (k : Fin q) :
    2 * partialDerivAt k G 0 * C = ∑ p, c p * ((partialDerivAt k (H1 p) 0 * H2 p 0 + H1 p 0 * partialDerivAt k (H2 p) 0) * (H3 p 0 * H4 p 0) +
      H1 p 0 * H2 p 0 * (partialDerivAt k (H3 p) 0 * H4 p 0 + H3 p 0 * partialDerivAt k (H4 p) 0)) := by
  have hl : partialDerivAt k (fun z => G (z + z) * C) 0 = 2 * partialDerivAt k G 0 * C := by
    rw [show (fun z => G (z + z) * C) = fun z => C * G (z + z) from funext fun z => mul_comm _ _]
    simp only [partialDeriv_const_mul]
    rw [partialDeriv_comp_add_self (by rw [add_zero]; exact hG.differentiableAt), add_zero]; ring
  have hs : partialDerivAt k (fun z => ∑ p, c p * (H1 p z * H2 p z * (H3 p z * H4 p z))) 0 =
      ∑ p, c p * partialDerivAt k (fun z => H1 p z * H2 p z * (H3 p z * H4 p z)) 0 :=
    foldr_partialDeriv_sum Finset.univ c (fun p z => H1 p z * H2 p z * (H3 p z * H4 p z)) [k]
      (show (0 : Fin q → ℂ) ∈ {z | ∀ j ∈ Finset.univ, AnalyticAt ℂ (fun z => H1 j z * H2 j z * (H3 j z * H4 j z)) z}
        from fun p _ => ((h1 p).mul (h2 p)).mul ((h3 p).mul (h4 p)))
  rw [← hl, funext hid, hs]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [partialDeriv_mul_of_differentiableAt (F := fun z => H1 p z * H2 p z) (G := fun z => H3 p z * H4 p z)
    ((h1 p).mul (h2 p)).differentiableAt ((h3 p).mul (h4 p)).differentiableAt,
    partialDeriv_mul_of_differentiableAt (h1 p).differentiableAt (h2 p).differentiableAt,
    partialDeriv_mul_of_differentiableAt (h3 p).differentiableAt (h4 p).differentiableAt]

theorem derivativeTableAtZero_wronskian {ι : Type} [Fintype ι] (F : ι → (Fin q → ℂ) → ℂ) (hF : ∀ p, AnalyticAt ℂ (F p) 0)
    (k : Fin q) (i j : ι) (c : ι × ι → ℂ)
    (hc : ∀ z, partialDerivAt k (F i) z * F j z - F i z * partialDerivAt k (F j) z = ∑ p, c p * (F p.1 z * F p.2 z)) (α : Fin q →₀ ℕ) :
    hm (derivativeTableAtZero (partialDerivAt k (F i))) (derivativeTableAtZero (F j)) α - hm (derivativeTableAtZero (F i)) (derivativeTableAtZero (partialDerivAt k (F j))) α =
      ∑ p, c p * hm (derivativeTableAtZero (F p.1)) (derivativeTableAtZero (F p.2)) α := by
  have a1 := fun p => partialDeriv_analyticAt (hF p) k
  rw [← derivativeTableAtZero_mul (a1 i) (hF j), ← derivativeTableAtZero_mul (hF i) (a1 j),
    ← derivativeTableAtZero_sub (F := fun z => partialDerivAt k (F i) z * F j z) (G := fun z => F i z * partialDerivAt k (F j) z)
      ((a1 i).mul (hF j)) ((hF i).mul (a1 j)), funext hc]
  refine (derivativeTableAtZero_sum Finset.univ c (fun p z => F p.1 z * F p.2 z) (fun p _ => (hF p.1).mul (hF p.2)) α).trans ?_
  exact Finset.sum_congr rfl fun p _ => by rw [derivativeTableAtZero_mul (hF p.1) (hF p.2)]

theorem derivativeTableAtZero_hessian {ι : Type} [Fintype ι] (F : ι → (Fin q → ℂ) → ℂ) (hF : ∀ p, AnalyticAt ℂ (F p) 0)
    (k k' : Fin q) (i : ι) (c : ι × ι → ℂ)
    (hc : ∀ z, F i z * partialDerivAt k (partialDerivAt k' (F i)) z - partialDerivAt k (F i) z * partialDerivAt k' (F i) z = ∑ p, c p * (F p.1 z * F p.2 z))
    (α : Fin q →₀ ℕ) :
    hm (derivativeTableAtZero (F i)) (derivativeTableAtZero (partialDerivAt k (partialDerivAt k' (F i)))) α - hm (derivativeTableAtZero (partialDerivAt k (F i))) (derivativeTableAtZero (partialDerivAt k' (F i))) α =
      ∑ p, c p * hm (derivativeTableAtZero (F p.1)) (derivativeTableAtZero (F p.2)) α := by
  have a1 := partialDeriv_analyticAt (hF i) k
  have a1' := partialDeriv_analyticAt (hF i) k'
  have a2 := partialDeriv_analyticAt a1' k
  rw [← derivativeTableAtZero_mul (hF i) a2, ← derivativeTableAtZero_mul a1 a1', ← derivativeTableAtZero_sub (F := fun z => F i z * partialDerivAt k (partialDerivAt k' (F i)) z) (G := fun z => partialDerivAt k (F i) z * partialDerivAt k' (F i) z)
      ((hF i).mul a2) (a1.mul a1'), funext hc]
  refine (derivativeTableAtZero_sum Finset.univ c (fun p z => F p.1 z * F p.2 z) (fun p _ => (hF p.1).mul (hF p.2)) α).trans ?_
  exact Finset.sum_congr rfl fun p _ => by rw [derivativeTableAtZero_mul (hF p.1) (hF p.2)]

theorem hurwitzMul_pi_apply {X : Type} (f h : (Fin q →₀ ℕ) → X → ℂ) (α : Fin q →₀ ℕ) (τ : X) :
    hm f h α τ = hm (fun β => f β τ) (fun β => h β τ) α := by
  simp [hm, Finset.sum_apply]

theorem torsionPoint_eight_smul_add {N : ℕ} (m m' : Fin q → ℤ) : rq N (8 • (m + m')) = rq N (8 • m) + rq N (8 • m') := by
  funext s; simp [rq]; ring

theorem torsionPoint_eight_smul_sub {N : ℕ} (m m' : Fin q → ℤ) : rq N (8 • (m - m')) = rq N (8 • m) - rq N (8 • m') := by
  funext s; simp [rq]; ring

theorem torsionPoint_eight_smul_zero {N : ℕ} : rq N (8 • (0 : Fin q → ℤ)) = 0 := by
  funext s; simp [rq]

end

variable {K₀ : IntermediateField ℚ ℂ} {n g l N : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

theorem flatTheta_eq_thetaInFlatCoordinate (i : Φ.ι) (x : Fin (g + g) → ℂ) (τ : Fin n → ℂ) :
    Φ.Ψ i x τ = thetaInFlatCoordinate (Φ.η τ *ᵥ x) (Φ.P τ *ᵥ x) (Φ.θ i τ) := rfl

theorem thetaJet_eq_derivativeTableAtZero (m : Fin (g + g) → ℤ) (i : Φ.ι) (α : Fin g →₀ ℕ) (τ : Φ.T) :
    dz Φ N m i α τ = derivativeTableAtZero (Φ.Ψ i (rq N (8 • m)) τ) α := by
  simp only [dz, derivativeTableAtZero_eq_factorial_mul_coeff, Nat.cast_prod]

theorem analyticAt_flatTheta (h : Φ.Fam l) (i : Φ.ι) (x : Fin (g + g) → ℂ) (τ : Φ.T) (z : Fin g → ℂ) :
    AnalyticAt ℂ (Φ.Ψ i x τ) z := analyticOnNhd_flatTheta_univ h i x τ.2 z (Set.mem_univ z)

theorem analyticAt_family_theta₂ (h : Φ.Fam l) (i : Φ.ι) {τ : Fin n → ℂ} (hτ : τ ∈ Φ.T) (z : Fin g → ℂ) :
    AnalyticAt ℂ (Φ.θ i τ) z :=
  (h.an.2.2 i (τ, z) (Set.mk_mem_prod hτ (Set.mem_univ z))).comp (analyticAt_const.prod analyticAt_id)

theorem thetaJet_add_single (h : Φ.Fam l) (m : Fin (g + g) → ℤ) (i : Φ.ι) (β : Fin g →₀ ℕ) (k : Fin g) (τ : Φ.T) :
    dz Φ N m i (β + Finsupp.single k 1) τ = derivativeTableAtZero (partialDerivAt k (Φ.Ψ i (rq N (8 • m)) τ)) β := by
  rw [thetaJet_eq_derivativeTableAtZero, derivativeTableAtZero_add_single (analyticAt_flatTheta h i _ τ 0)]

theorem thetaJet_add_single_add_single (h : Φ.Fam l) (m : Fin (g + g) → ℤ) (i : Φ.ι) (β : Fin g →₀ ℕ) (k k' : Fin g) (τ : Φ.T) :
    dz Φ N m i (β + Finsupp.single k 1 + Finsupp.single k' 1) τ =
      derivativeTableAtZero (partialDerivAt k (partialDerivAt k' (Φ.Ψ i (rq N (8 • m)) τ))) β := by
  rw [thetaJet_add_single h, derivativeTableAtZero_add_single (partialDeriv_analyticAt (analyticAt_flatTheta h i _ τ 0) k')]

theorem exists_thetaJet_relations (h : Std Φ K l) : ∃ c : TowerCoefficients Φ.ι g (BaseFunction Φ), c.All (· ∈ RegK Φ K) ∧ ∀ N ≠ 0, Rel c N (dz Φ N) := by
  obtain ⟨cz, rz, hz⟩ := h.fam.zero
  choose cn hcn using h.fam.null
  choose ca hca using h.fam.add
  choose cw hcw using h.fam.wr
  choose ch hch using h.fam.hs
  refine ⟨⟨fun i τ => (cz i).1 τ, fun i τ => (rz i).1 τ, fun i p τ => (cn i p).1 τ, fun i j p τ => (ca i j p).1 τ,
    fun k i j p τ => (cw k i j p).1 τ, fun k k' i p τ => (ch k k' i p).1 τ⟩, ?_, fun N hN => ?_⟩
  · simp only [TowerCoefficients.All]
    exact ⟨fun i => reg_mem h _, fun i => reg_mem h _, fun i p => reg_mem h _, fun i j p => reg_mem h _,
      fun k i j p => reg_mem h _, fun k k' i p => reg_mem h _⟩
  have an := fun i x τ => analyticAt_flatTheta h.fam (Φ := Φ) i x τ 0
  refine ⟨⟨fun i => ?_, ?_⟩, fun m i => ?_, fun m m' i j => ?_, fun k m m' i j => ?_, fun m k i j α => ?_,
    fun m k k' i α => ?_, thetaJet_level_smul h.fam hN⟩
  · funext τ
    rw [thetaJet_eq_derivativeTableAtZero, derivativeTableAtZero_zero, torsionPoint_eight_smul_zero]
    simpa [Raw.Ψ] using (hz τ τ.2).1 i
  · funext τ
    simpa [Finset.sum_apply] using (hz τ τ.2).2
  · funext τ
    simp only [Pi.pow_apply, Finset.sum_apply, Pi.mul_apply, thetaJet_eq_derivativeTableAtZero, derivativeTableAtZero_zero, torsionPoint_eight_smul_add, flatTheta_eq_thetaInFlatCoordinate,
      mulVec_add]
    exact thetaInFlatCoordinate_null_pow_four _ _ _ _ _ (hcn i τ τ.2)
  · funext τ
    simp only [Finset.sum_apply, Pi.mul_apply, thetaJet_eq_derivativeTableAtZero, derivativeTableAtZero_zero, torsionPoint_eight_smul_add, torsionPoint_eight_smul_sub, flatTheta_eq_thetaInFlatCoordinate,
      mulVec_add, mulVec_sub]
    exact thetaInFlatCoordinate_addition_formula_zero (Φ.η τ *ᵥ rq N (8 • m)) (Φ.η τ *ᵥ rq N (8 • m')) (Φ.P τ *ᵥ rq N (8 • m))
      (Φ.P τ *ᵥ rq N (8 • m')) (Φ.θ i τ) (Φ.θ j τ) (fun p => Φ.θ p τ) (fun p => (ca i j p).1 τ) (hca i j τ τ.2)
  · funext τ
    simp only [Finset.sum_apply, Pi.mul_apply, Pi.add_apply, Pi.ofNat_apply, sh]
    simp only [thetaJet_add_single h.fam]
    simp only [thetaJet_eq_derivativeTableAtZero, derivativeTableAtZero_zero, torsionPoint_eight_smul_add, torsionPoint_eight_smul_sub]
    refine partialDeriv_addition_formula_at_zero (Φ.Ψ i (rq N (8 • m) + rq N (8 • m')) τ) _ (fun p => (ca i j p).1 τ)
      (fun p => Φ.Ψ p.1 (rq N (8 • m)) τ) (fun p => Φ.Ψ p.2.1 (rq N (8 • m)) τ)
      (fun p => Φ.Ψ p.2.2.1 (rq N (8 • m')) τ) (fun p => Φ.Ψ p.2.2.2 (rq N (8 • m')) τ)
      (an _ _ _) (fun p => an _ _ _) (fun p => an _ _ _) (fun p => an _ _ _) (fun p => an _ _ _) (fun z => ?_) k
    simp only [flatTheta_eq_thetaInFlatCoordinate, mulVec_add, mulVec_sub]
    exact thetaInFlatCoordinate_addition_formula (Φ.η τ *ᵥ rq N (8 • m)) (Φ.η τ *ᵥ rq N (8 • m')) (Φ.P τ *ᵥ rq N (8 • m))
      (Φ.P τ *ᵥ rq N (8 • m')) (Φ.θ i τ) (Φ.θ j τ) (fun p => Φ.θ p τ) (fun p => (ca i j p).1 τ) (hca i j τ τ.2) z
  · funext τ
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.mul_apply, hurwitzMul_pi_apply, sh]
    simp only [thetaJet_add_single h.fam]
    simp only [thetaJet_eq_derivativeTableAtZero]
    refine derivativeTableAtZero_wronskian (fun p => Φ.Ψ p (rq N (8 • m)) τ) (fun p => an _ _ _) k i j _ (fun z => ?_) α
    exact thetaInFlatCoordinate_wronskian _ _ (fun p => Φ.θ p τ) (fun p z => (analyticAt_family_theta₂ h.fam p τ.2 z).differentiableAt) k i j _
      (hcw k i j τ τ.2) z
  · funext τ
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.mul_apply, hurwitzMul_pi_apply, sh]
    simp only [thetaJet_add_single_add_single h.fam]
    simp only [thetaJet_add_single h.fam]
    simp only [thetaJet_eq_derivativeTableAtZero]
    refine derivativeTableAtZero_hessian (fun p => Φ.Ψ p (rq N (8 • m)) τ) (fun p => an _ _ _) k k' i _ (fun z => ?_) α
    exact thetaInFlatCoordinate_hessian _ _ (Φ.θ i τ) (analyticAt_family_theta₂ h.fam i τ.2) k k' (fun p => Φ.θ p τ) _ (hch k k' i τ τ.2) z

end MumfordTateTateForms.LG
