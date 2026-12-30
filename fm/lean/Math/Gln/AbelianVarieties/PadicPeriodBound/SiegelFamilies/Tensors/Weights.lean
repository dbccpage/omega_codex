import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Tensors.OrbitDensity
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Conclusion.TensorsAndAdjoint

open Matrix Finset
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
namespace R
variable {L ι σ : Type} [Field L] [Fintype ι] [DecidableEq ι] [Fintype σ]

def Up (c : Finset ι → L) (S : Finset ι) : L := ∑ i ∈ S, c (S.erase i)
def SubsetCoefficientValue (c : Finset ι → L) (S : Finset ι) : L := ∑ j ∈ Sᶜ, c (insert j S)
theorem dn_up (c : Finset ι → L) (S : Finset ι) : SubsetCoefficientValue (Up c) S + #S * c S = Up (SubsetCoefficientValue c) S + #Sᶜ * c S := by
  have a : SubsetCoefficientValue (Up c) S = ∑ j ∈ Sᶜ, (c S + ∑ i ∈ S, c (insert j (S.erase i))) := sum_congr rfl fun j hj => by
    rw [Up, sum_insert (mem_compl.1 hj), erase_insert (mem_compl.1 hj)]
    exact congrArg _ (sum_congr rfl fun i hi => by rw [erase_insert_of_ne fun e : j = i => mem_compl.1 hj (e ▸ hi)])
  have b : Up (SubsetCoefficientValue c) S = ∑ i ∈ S, (c S + ∑ j ∈ Sᶜ, c (insert j (S.erase i))) := sum_congr rfl fun i hi => by
    rw [SubsetCoefficientValue, compl_erase, sum_insert (by simpa using hi), insert_erase hi]
  rw [a, b, sum_add_distrib, sum_add_distrib, sum_comm, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  ring
theorem card_c {n r : ℕ} (h : Fintype.card ι = 2 * n + r) {S : Finset ι} (e : #S = n) : (#Sᶜ : L) = #S + r := by
  rw [card_compl, h, e, show 2 * n + r - n = n + r by omega, Nat.cast_add]
variable [CharZero L]
theorem eq_zero_of_up_down_add_mul_eq_zero (n : ℕ) : ∀ (r μ : ℕ) (c : Finset ι → L), μ ≠ 0 → Fintype.card ι = 2 * n + r → (∀ S, #S = n → Up (SubsetCoefficientValue c) S + μ * c S = 0) →
    ∀ S, #S = n → c S = 0 := by
  induction n with
  | zero =>
    intro r μ c h0 _ h S e
    obtain rfl := card_eq_zero.1 e
    simpa [Up, h0] using h _ e
  | succ n ih =>
    intro r μ c h0 hc h S e
    have hc' : Fintype.card ι = 2 * n + (r + 2) := by omega
    have k := ih (r + 2) (r + 2 + μ) (SubsetCoefficientValue c) (by omega) hc' fun T t => by
      have a : SubsetCoefficientValue (Up (SubsetCoefficientValue c)) T + μ * SubsetCoefficientValue c T = 0 := by
        rw [SubsetCoefficientValue, SubsetCoefficientValue, mul_sum, ← sum_add_distrib]
        exact sum_eq_zero fun j hj => h _ (by rw [card_insert_of_notMem (mem_compl.1 hj), t])
      have b := dn_up (SubsetCoefficientValue c) T
      rw [card_c hc' t] at b
      rw [Nat.cast_add]
      linear_combination a - b
    have := h S e
    rw [Up, sum_eq_zero fun i hi => k _ (by rw [card_erase_of_mem hi, e]; rfl)] at this
    simpa [h0] using this
theorem up_inj {n r : ℕ} {c : Finset ι → L} (r0 : r ≠ 0) (hc : Fintype.card ι = 2 * n + r) (h : ∀ S, #S = n + 1 → Up c S = 0) : ∀ S, #S = n → c S = 0 :=
  eq_zero_of_up_down_add_mul_eq_zero n r r c r0 hc fun T t => by
    have b := dn_up c T
    rw [card_c hc t, SubsetCoefficientValue, sum_eq_zero fun j hj => h _ (by rw [card_insert_of_notMem (mem_compl.1 hj), t])] at b
    linear_combination -b

variable (lam : σ → L) (φ : σ → ι → V L)
def T (S : Finset ι) (x y : V L) : L := ∑ s, lam s * ((∏ i ∈ S, φ s i ⬝ᵥ x) * ∏ i ∈ Sᶜ, φ s i ⬝ᵥ y)
open Polynomial in
theorem T_up {S : Finset ι} (h : ∀ x y, T lam φ S x y = 0) (x y) : Up (fun A => T lam φ A x y) S = 0 := by
  have p : ∑ s, C (lam s * ∏ i ∈ Sᶜ, φ s i ⬝ᵥ y) * ∏ i ∈ S, (C (φ s i ⬝ᵥ x) + C (φ s i ⬝ᵥ y) * X) = 0 := Polynomial.funext fun t => by
    rw [eval_zero, ← h (x + t • y) y, eval_finsetSum]
    refine sum_congr rfl fun s _ => ?_
    simp only [eval_mul, eval_C, eval_prod, eval_add, eval_X, dotProduct_add, dotProduct_smul, smul_eq_mul, mul_comm t]
    ring
  have := congrArg (fun f => (derivative f).eval 0) p
  simp only [derivative_sum, derivative_C_mul, derivative_prod_finset, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_add, eval_X, derivative_add,
    derivative_C, derivative_X, mul_zero, add_zero, zero_add, mul_one, derivative_zero, eval_zero, mul_sum] at this
  rw [← this, sum_comm]
  refine sum_congr rfl fun i hi => sum_congr rfl fun s _ => ?_
  rw [compl_erase, prod_insert (by simpa using hi)]
  ring
theorem T_all {k : ℕ} (hc : Fintype.card ι = 2 * k) (h : ∀ S, #S = k → ∀ x y, T lam φ S x y = 0) (S x y) : T lam φ S x y = 0 := by
  have a : ∀ d n, n + d = k → ∀ S, #S = n → ∀ x y, T lam φ S x y = 0 := fun d => by
    induction d with
    | zero => exact fun n e S s => h S (by omega)
    | succ d ih => exact fun n e S s x y => up_inj (r := 2 * d + 2) (by omega) (by omega) (fun A t => T_up lam φ (ih _ (by omega) A t) x y) S s
  rcases le_total #S k with c | c
  · exact a (k - #S) _ (by omega) S rfl x y
  · rw [← a (k - #Sᶜ) _ (by rw [card_compl]; omega) Sᶜ rfl y x]
    simp only [T, compl_compl, mul_comm]
omit [CharZero L] in
theorem component_bihomogeneous_card_compl (S : Finset ι) : IsBihomogeneousForm₂ #S #Sᶜ (T lam φ S) := by
  classical
  have a : ∀ s (A : Finset ι), IsBihomogeneousForm₂ #A 0 (fun x _ => ∏ i ∈ A, φ s i ⬝ᵥ x) ∧ IsBihomogeneousForm₂ 0 #A fun _ y => ∏ i ∈ A, φ s i ⬝ᵥ y := fun s A => by
    induction A using Finset.induction_on with
    | empty => exact ⟨.cst 1, .cst 1⟩
    | insert i A hi ih => simpa only [prod_insert hi, card_insert_of_notMem hi] using ⟨ih.1.lx _, ih.2.ly _⟩
  unfold T
  induction (univ : Finset σ) using Finset.induction_on with
  | empty => exact .zero _ _
  | insert s A hi ih =>
    simp only [sum_insert hi]
    exact .add ((((a s S).1.mul (a s Sᶜ).2).smul (lam s)).of fun _ _ => rfl) ih

variable {g k : ℕ}
def cf (L : Type) [Field L] (a : Fin g) (j : Fin (g + g)) : V L :=
  ![if finSumFinEquiv.symm j = .inl a then 1 else 0, if finSumFinEquiv.symm j = .inr a then 1 else 0]
omit [CharZero L] in
theorem sum_kronecker_mul_dotProduct (M : M2 L) (a : Fin g) (x : V L) (i) : ∑ j, kr g M i j * (cf L a j ⬝ᵥ x) = cf L a i ⬝ᵥ (M *ᵥ x) := by
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  rw [← finSumFinEquiv.sum_comp]
  simp only [kr, AH.blk, cf, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Fintype.sum_sum_type]
  rcases i with i | i <;> by_cases c : i = a <;> simp [c, diagonal_apply, mulVec, dotProduct, Fin.sum_univ_two]
def pure (a : Fin (2 * k) → Fin g) (S : Finset (Fin (2 * k))) (x y : V L) : TensorCoordinates₂ g k L :=
  fun s => (∏ i ∈ S, cf L (a i) (s i) ⬝ᵥ x) * ∏ i ∈ Sᶜ, cf L (a i) (s i) ⬝ᵥ y
omit [CharZero L] in
theorem pure_eq (a : Fin (2 * k) → Fin g) (S) (x y : V L) (s) : pure a S x y s = ∏ i, cf L (a i) (s i) ⬝ᵥ if i ∈ S then x else y := by
  rw [← prod_mul_prod_compl S]
  exact congrArg₂ _ (prod_congr rfl fun i h => by rw [if_pos h]) (prod_congr rfl fun i h => by rw [if_neg (mem_compl.1 h)])
omit [CharZero L] in
theorem tensorPower_kronecker_pure (M : M2 L) (a : Fin (2 * k) → Fin g) (S) (x y : V L) : slotwiseTensorAction (fun _ => kr g M) (pure a S x y) = pure a S (M *ᵥ x) (M *ᵥ y) := by
  funext s
  simp only [slotwiseTensorAction, pure_eq, ← apply_ite (M *ᵥ ·), ← sum_kronecker_mul_dotProduct, prod_univ_sum, Fintype.piFinset_univ, prod_mul_distrib]
theorem tensorProdAction_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {n r} (M : Mat A n) (v : (Fin r → Fin n) → A) (s) :
    f (slotwiseTensorAction (fun _ => M) v s) = slotwiseTensorAction (fun _ => M.map f) (fun t => f (v t)) s := by
  simp only [slotwiseTensorAction, map_sum, map_mul, map_prod, map_apply]
theorem kroneckerBlock_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (M : M2 A) : (kr g M).map f = kr g (M.map f) := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  simp only [kr, AH.blk, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, map_apply]
  rcases i with i | i <;> rcases j with j | j <;> simp [diagonal_apply, apply_ite f]
theorem smul_one_add_smul_symplectic_eq_kronecker (a b : ℚ) : a • (1 : Mx g ℚ) + b • StandardAlternatingMatrix₂ ℚ g = kr g !![a, b; -b, a] := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  simp only [kr, StandardAlternatingMatrix₂, AH.blk, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq]
  rcases i with i | i <;> rcases j with j | j <;> by_cases c : i = j <;> simp [c, Matrix.one_apply]

theorem split {I : L} (hI : I ^ 2 = -1) (a : Fin (2 * k) → Fin g) {S : Finset (Fin (2 * k))} (hS : #S = k) : ∃ v w : TensorCoordinates₂ g k ℚ, W0 (StandardAlternatingMatrix₂ ℚ g) v ∧ W0 (StandardAlternatingMatrix₂ ℚ g) w ∧
    pure a S ![1, I] ![1, -I] = (fun s => (v s : L)) + I • fun s => (w s : L) := by
  have ex : ∀ s, ∃ v w : ℚ, pure a S ![1, I] ![1, -I] s = v + I * w := fun s => by
    rw [pure_eq]
    refine prod_induction _ (fun z : L => ∃ v w : ℚ, z = v + I * w) ?_ ⟨1, 0, by simp⟩ fun i _ => ?_
    · rintro _ _ ⟨v, w, rfl⟩ ⟨v', w', rfl⟩
      exact ⟨v * v' - w * w', v * w' + w * v', by push_cast; linear_combination (w * w' : L) * hI⟩
    · refine ⟨cf ℚ (a i) (s i) 0, (if i ∈ S then 1 else -1) * cf ℚ (a i) (s i) 1, ?_⟩
      simp only [cf]
      split_ifs <;> simp [dotProduct, Fin.sum_univ_two]
  choose v w e using ex
  have e' : pure a S ![1, I] ![1, -I] = (fun s => (v s : L)) + I • fun s => (w s : L) := funext e
  suffices ∀ x y : ℚ, x ^ 2 + y ^ 2 = 1 → ∀ s, slotwiseTensorAction (fun _ => x • (1 : Mx g ℚ) + y • StandardAlternatingMatrix₂ ℚ g) v s = v s ∧ slotwiseTensorAction (fun _ => x • (1 : Mx g ℚ) + y • StandardAlternatingMatrix₂ ℚ g) w s = w s from
    ⟨v, w, fun x y h => funext fun s => (this x y h s).1, fun x y h => funext fun s => (this x y h s).2, e'⟩
  intro x y h s
  have h' : (x : L) ^ 2 + (y : L) ^ 2 = 1 := by exact_mod_cast h
  have r := congrFun (tensorPower_kronecker_pure (!![x, y; -y, x].map (Rat.castHom L)) a S ![1, I] ![1, -I]) s
  have r1 : ∀ I : L, I ^ 2 = -1 → !![x, y; -y, x].map (Rat.castHom L) *ᵥ ![1, I] = (x + y * I : L) • ![1, I] := fun I hI => by
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (-y : L) * hI
  have r2 : pure a S ((x + y * I : L) • ![1, I]) ((x + y * -I : L) • ![1, -I]) s = pure a S ![1, I] ![1, -I] s := by
    have : (x + y * I : L) ^ k * (x + y * -I) ^ k = 1 := by
      rw [← mul_pow, show (x + y * I : L) * (x + y * -I) = 1 by linear_combination h' - (y : L) ^ 2 * hI, one_pow]
    simp only [pure, dotProduct_smul, smul_eq_mul, prod_mul_distrib, prod_const, card_compl, hS, Fintype.card_fin, show 2 * k - k = k by omega]
    rw [mul_mul_mul_comm, this, one_mul]
  rw [r1 I hI, r1 (-I) (by rw [neg_sq, hI]), r2, e', Z.tensorProdAction_add, Z.tensorProdAction_smul, ← kroneckerBlock_map, ← smul_one_add_smul_symplectic_eq_kronecker] at r
  have m := fun v : TensorCoordinates₂ g k ℚ => tensorProdAction_map (Rat.castHom L) (x • (1 : Mx g ℚ) + y • StandardAlternatingMatrix₂ ℚ g) v s
  simp only [Rat.coe_castHom] at m r
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← m] at r
  generalize slotwiseTensorAction _ v s = p, slotwiseTensorAction _ w s = q at r ⊢
  have : (p - v s) ^ 2 + (q - w s) ^ 2 = 0 := Rat.cast_injective (α := L) (by
    push_cast; linear_combination ((p - v s : L) - I * (q - w s)) * r + (q - w s : L) ^ 2 * hI)
  constructor <;> nlinarith [sq_nonneg (p - v s), sq_nonneg (q - w s)]
end R
open R

theorem wtRow_of : WtRow := by
  intro G L _ _ _ m g k hi hN
  by_contra c
  obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 c)
  let ι := algebraMap L (AlgebraicClosure L)
  obtain ⟨I, hI⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure L) two_pos
  let m' := ι.mapMatrix.toMonoidHom.comp m
  have hE := not_elm (m := m') ((map_injective ι.injective).comp hi) hN
  let lam := fun s => ι (f (Pi.single s 1))
  have z : ∀ u (w : TensorCoordinates₂ g k ℚ), W0 (StandardAlternatingMatrix₂ ℚ g) w → ∑ s, lam s * slotwiseTensorAction (fun _ => kr g (m' u)) (fun s => (w s : AlgebraicClosure L)) s = 0 := fun u w h => by
    have := congrArg ι (LinearMap.mem_ker.1 (hf (Submodule.subset_span ⟨u, w, h, rfl⟩)))
    rw [pi_eq_sum_univ' (slotwiseTensorAction _ _), map_sum, map_sum, map_zero] at this
    rw [← this]
    refine sum_congr rfl fun s _ => ?_
    rw [map_smul, smul_eq_mul, map_mul, tensorProdAction_map, kroneckerBlock_map, mul_comm]
    simp only [map_ratCast]
    rfl
  have t := fun a : Fin (2 * k) → Fin g => T_all lam (fun s i => cf _ (a i) (s i)) (Fintype.card_fin _) fun S hS =>
    dense hE (p := ![1, I]) (q := ![1, -I]) (fun e => by
      have : I = 0 := by simp [dt] at e; linear_combination (-1 / 2) * e
      simp [this] at hI) (component_bihomogeneous_card_compl _ _ S) fun u => by
      obtain ⟨v, w, hv, hw, e⟩ := split hI a hS
      change ∑ s, lam s * R.pure a S _ _ s = 0
      rw [← tensorPower_kronecker_pure, e, Z.tensorProdAction_add, Z.tensorProdAction_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_left_comm _ I, ← mul_sum, z u v hv, z u w hw, mul_zero, add_zero]
  refine f0 ((Pi.basisFun L _).ext fun s => ι.injective ?_)
  have := t (fun i => (finSumFinEquiv.symm (s i)).elim id id) {i | (finSumFinEquiv.symm (s i)).isLeft} ![1, 0] ![0, 1]
  change ∑ s, lam s * R.pure _ _ _ _ s = 0 at this
  have e : ∀ i j : Fin (g + g), (cf (AlgebraicClosure L) ((finSumFinEquiv.symm i).elim id id) j ⬝ᵥ if (finSumFinEquiv.symm i).isLeft then ![1, 0] else ![0, 1]) =
      if j = i then 1 else 0 := fun i j => by
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    simp only [cf, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]
    rcases i with i | i <;> rcases j with j | j <;> by_cases d : j = i <;> simp [d, dotProduct, Fin.sum_univ_two]
  simp only [pure_eq, mem_filter, mem_univ, true_and, e, prod_boole, forall_const, ← funext_iff, mul_boole, sum_ite_eq', if_true] at this
  simpa [lam] using this
end MumfordTateTateForms.LG.LevelRing
