import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.CayleyIdentity.DifferentialOperators
noncomputable section
open MvPolynomial Finset
open scoped Matrix
namespace ArtinSoluble.L.BerkovichSpaces.CayleyIdentity
variable {K R S n ι : Type} [Field K] [CommRing R] [CommRing S] [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
local notation "Pol" => MvPolynomial (n × n) K
local notation "𝕏" => Matrix.mvPolynomialX n n K
local notation "𝔻" => Matrix.det (Matrix.mvPolynomialX n n K)
local notation "𝔸" => Matrix.adjugate (Matrix.mvPolynomialX n n K)

def pm (I : Finset n) (x : Matrix n n R) : R := (x.submatrix ((↑) : I → n) ((↑) : I → n)).det

theorem map_principalMinor_eq (f : R →+* S) (I : Finset n) (x) : f (pm I x) = pm I (x.map f) := by
  rw [pm, RingHom.map_det]; rfl

theorem principalMinor_transpose (I : Finset n) (x : Matrix n n R) : pm I xᵀ = pm I x := by
  rw [pm, ← Matrix.transpose_submatrix, Matrix.det_transpose, pm]

theorem principalMinor_eq_det_ite (I : Finset n) (x : Matrix n n R) : pm I x = (Matrix.of fun i j => if i ∈ I then x i j else (1 : Matrix n n R) i j).det := by
  rw [Matrix.twoBlockTriangular_det _ (· ∈ I) fun i hi j hj => by simp [hi, (ne_of_mem_of_not_mem hj hi).symm], ← mul_one (pm I x)]
  congr 1
  · rw [pm]; convert rfl using 2; ext i j; simp [Matrix.toSquareBlockProp]
  · refine (Matrix.det_one (n := {i // i ∉ I})).symm.trans (congrArg _ ?_)
    ext i j; simp [Matrix.toSquareBlockProp, i.2, Matrix.one_apply, Subtype.ext_iff]

theorem jacobi (I : Finset n) {x y : Matrix n n R} (h : y * x = 1) : pm I y * x.det = pm Iᶜ x := by
  rw [principalMinor_eq_det_ite, principalMinor_eq_det_ite, ← Matrix.det_mul]
  congr 1; ext i j
  by_cases hi : i ∈ I
  · simp [hi, ← h, Matrix.mul_apply]
  · simp [hi, Matrix.mul_apply, Matrix.one_apply]

def ev (x : Matrix n n K) : Pol →+* K := eval fun i => x i.1 i.2

@[simp] theorem ev_X (x : Matrix n n K) (i) : ev x (X i) = x i.1 i.2 := eval_X _
@[simp] theorem ev_C (x : Matrix n n K) (a) : ev x (C a) = a := eval_C _
@[simp] theorem ev_smul (x : Matrix n n K) (a : K) (P : Pol) : ev x (a • P) = a * ev x P := smul_eval _ _ _
@[simp] theorem map_ev (x : Matrix n n K) : Matrix.map 𝕏 (ev x) = x := by ext; simp
@[simp] theorem ev_det (x : Matrix n n K) : ev x 𝔻 = x.det := by simp [RingHom.map_det]
@[simp] theorem eval_principalMinor (x : Matrix n n K) (I) : ev x (pm I 𝕏) = pm I x := by simp [map_principalMinor_eq]

theorem ev_ext [CharZero K] {P Q : Pol} (h : ∀ x : Matrix n n K, x.det ≠ 0 → ev x P = ev x Q) : P = Q :=
  eq_of_eval_eq_on_gl fun g => h g g.det_ne_zero

theorem pderiv_det_eq_zero (a : n × n) (M : Matrix ι ι Pol) (h : ∀ i j, pderiv a (M i j) = 0) : pderiv a M.det = 0 := by
  simp [Matrix.det_apply', pderiv_finset_prod, h]

theorem pderiv_det (a b : n) : pderiv (a, b) 𝔻 = 𝔸 b a := by
  have : ∀ j, pderiv (a, b) (𝔸 j a) = 0 := fun j => by
    rw [Matrix.adjugate_apply]
    refine pderiv_det_eq_zero _ _ fun i l => ?_
    rw [Matrix.updateRow_apply, Pi.single_apply]
    split_ifs with h <;> simp [h]
  rw [Matrix.det_eq_sum_mul_adjugate_row _ a]
  simp [this, Pi.single_apply]

theorem det_mul_pderiv_adjugate (a b c d : n) : 𝔻 * pderiv (a, b) (𝔸 d c) = 𝔸 b a * 𝔸 d c - 𝔸 d a * 𝔸 b c := by
  have h : 𝕏 * Matrix.map 𝔸 (pderiv (a, b)) = Matrix.of fun i j => (if i = j then 𝔸 b a else 0) - if i = a then 𝔸 b j else 0 :=
    Matrix.ext fun i j => by
      have := congrArg (fun M => pderiv (a, b) (M i j)) (Matrix.mul_adjugate 𝕏)
      simpa [Matrix.mul_apply, sum_add_distrib, Pi.single_apply, ite_and, Matrix.one_apply, apply_ite (pderiv (a, b)), pderiv_det,
        eq_sub_iff_add_eq] using this
  have := congrArg (fun M => (𝔸 * M) d c) h
  simp only [← mul_assoc, Matrix.adjugate_mul, smul_mul_assoc, one_mul] at this
  simp [Matrix.mul_apply, mul_sub] at this
  rw [this]; ring

theorem det_mul_pderiv_det_pow (a b : n) (s : ℕ) : 𝔻 * pderiv (a, b) (𝔻 ^ s) = s * 𝔸 b a * 𝔻 ^ s := by
  obtain _ | s := s
  · simp
  · rw [pderiv_pow, pderiv_det, Nat.add_sub_cancel]; ring

theorem cayley_aux (u v : ι → n) (s : ℕ) {F : Pol} (hF : ∀ i j, 𝔻 * pderiv (u i, v j) F = s * 𝔸 (v j) (u i) * F) (I : Finset ι)
    (w : Equiv.Perm ι → Pol →+ Pol) (hw : ∀ σ, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → w (σ * Equiv.swap i j) = -w σ) :
    ∑ σ, w σ (𝔻 ^ #I * op (∏ i ∈ I, X (u (σ i), v i)) F) = s.ascFactorial #I • ∑ σ, w σ (F * ∏ i ∈ I, 𝔸 (v i) (u (σ i))) := by
  induction I using Finset.induction generalizing w with
  | empty => simp
  | insert a I ha ih =>
    have ne : ∀ i ∈ I, a ≠ i := fun i hi => (ne_of_mem_of_not_mem hi ha).symm
    obtain ⟨δ, hδ⟩ : ∃ δ : ι → Pol →+ Pol, ∀ i G, δ i G = 𝔻 * pderiv (u i, v a) G - #I * 𝔸 (v a) (u i) * G :=
      ⟨fun i => .mk' (fun G => 𝔻 * pderiv (u i, v a) G - #I * 𝔸 (v a) (u i) * G) fun _ _ => by simp only [map_add]; ring, fun _ _ => rfl⟩
    obtain ⟨T, hT⟩ : ∃ T : Equiv.Perm ι → Pol, ∀ σ, T σ = F * ∏ i ∈ insert a I, 𝔸 (v i) (u (σ i)) := ⟨_, fun _ => rfl⟩
    have h1 : ∀ i G, δ i (𝔻 ^ #I * G) = 𝔻 ^ (#I + 1) * pderiv (u i, v a) G := fun i G => by
      rw [hδ, pderiv_mul]; linear_combination G * det_mul_pderiv_det_pow (K := K) (u i) (v a) #I
    have h2 : ∀ σ : Equiv.Perm ι, δ (σ a) (F * ∏ i ∈ I, 𝔸 (v i) (u (σ i))) = s • T σ - ∑ i ∈ I, T (σ * Equiv.swap a i) := fun σ => by
      have : F * 𝔻 * pderiv (u (σ a), v a) (∏ i ∈ I, 𝔸 (v i) (u (σ i))) = ∑ i ∈ I, (T σ - T (σ * Equiv.swap a i)) := by
        rw [pderiv_finset_prod, mul_sum]
        refine sum_congr rfl fun i hi => ?_
        have e : ∏ j ∈ I.erase i, 𝔸 (v j) (u (σ (Equiv.swap a i j))) = ∏ j ∈ I.erase i, 𝔸 (v j) (u (σ j)) :=
          prod_congr rfl fun j hj => by rw [Equiv.swap_apply_of_ne_of_ne (ne j (mem_of_mem_erase hj)).symm (ne_of_mem_erase hj)]
        simp only [hT, prod_insert ha, ← mul_prod_erase I _ hi, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, e]
        linear_combination (F * ∏ j ∈ I.erase i, 𝔸 (v j) (u (σ j))) * det_mul_pderiv_adjugate (K := K) (u (σ a)) (v a) (u (σ i)) (v i)
      rw [sum_sub_distrib, sum_const] at this
      rw [hT σ, prod_insert ha, nsmul_eq_mul] at this ⊢
      rw [hδ, pderiv_mul]
      linear_combination this + (∏ i ∈ I, 𝔸 (v i) (u (σ i))) * hF (σ a) a
    have h3 : ∀ i ∈ I, ∑ σ, w σ (T (σ * Equiv.swap a i)) = -∑ σ, w σ (T σ) := fun i hi => by
      rw [← sum_neg_distrib]
      refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap a i)) _ _ fun σ => ?_
      simp [hw σ a (mem_insert_self _ _) i (mem_insert_of_mem hi) (ne i hi)]
    have := ih (fun σ => (w σ).comp (δ (σ a))) fun σ i hi j hj hij => by
      simp only [hw σ i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij, Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne (ne i hi) (ne j hj), AddMonoidHom.neg_comp]
    simp only [AddMonoidHom.comp_apply, h1, h2, map_sub, map_nsmul, map_sum, sum_sub_distrib] at this
    simp only [← hT]
    simp only [prod_insert ha, op_mul, op_X, card_insert_of_notMem ha]
    rw [this, sum_comm, sum_congr rfl h3, sum_const, ← smul_sum, Nat.ascFactorial_succ]
    module

theorem cayley (u v : ι → n) (s : ℕ) {F : Pol} (hF : ∀ i j, 𝔻 * pderiv (u i, v j) F = s * 𝔸 (v j) (u i) * F)
    {x : Matrix n n K} (hx : x.det ≠ 0) :
    ev x (op (Matrix.submatrix 𝕏 u v).det F) = s.ascFactorial (Fintype.card ι) * ev x F * (x⁻¹ᵀ.submatrix u v).det := by
  have h := congrArg (ev x) <| cayley_aux u v s hF univ (fun σ => (Equiv.Perm.sign σ : ℤ) • AddMonoidHom.id Pol)
    fun σ i _ j _ h => by simp [h]
  have e : ∀ a b, ev x (𝔸 a b) = x.det * x⁻¹ a b := fun a b => by
    simpa [Matrix.inv_def, hx] using congrFun (congrFun ((ev x).map_adjugate 𝕏) a) b
  refine mul_left_cancel₀ (pow_ne_zero (Fintype.card ι) hx) (Eq.trans ?_ (h.trans ?_))
  · simp only [Matrix.det_apply (Matrix.submatrix 𝕏 u v), Units.smul_def, map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply, mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    simp; ring
  · simp only [Matrix.det_apply' (x⁻¹ᵀ.submatrix u v), smul_sum, map_sum, mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    simp [e, prod_mul_distrib]; ring

def gam (r s : ℕ) : ℕ := ∏ i ∈ range r, (s + i).factorial

theorem gam_ne (r s : ℕ) : gam r s ≠ 0 := prod_ne_zero_iff.2 fun _ _ => Nat.factorial_ne_zero _

theorem gam_succ (r s : ℕ) : gam r (s + 1) = (s + 1).ascFactorial r * gam r s := by
  rw [gam, gam, Nat.ascFactorial_eq_prod_range, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by rw [add_right_comm, Nat.factorial_succ]

variable (K n) in
def dp (r s : ℕ) : Pol := (gam r s : K)⁻¹ • 𝔻 ^ s

theorem det_mul_pderiv_dp (a b : n) (r s : ℕ) : 𝔻 * pderiv (a, b) (dp K n r s) = s * 𝔸 b a * dp K n r s := by
  simp only [dp, Derivation.map_smul, mul_smul_comm, det_mul_pderiv_det_pow]

theorem pderiv_principalMinor_eq_zero {I : Finset n} {a : n} (h : a ∉ I) (b : n) : pderiv (a, b) (pm I 𝕏) = 0 :=
  pderiv_det_eq_zero _ _ fun i j => by simp [ne_of_mem_of_not_mem i.2 h]

variable [CharZero K]

theorem ev_dp_succ (x : Matrix n n K) (r s : ℕ) : (s + 1).ascFactorial r * ev x (dp K n r (s + 1)) = x.det * ev x (dp K n r s) := by
  have : ((s + 1).ascFactorial r : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ascFactorial_pos _ _).ne'
  simp only [dp, ev_smul, map_pow, ev_det, gam_succ, Nat.cast_mul]
  field_simp; ring

theorem dp_succ (r s : ℕ) : ((s + r).factorial : K) • dp K n (r + 1) s = dp K n r s := by
  have : ((s + r).factorial : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [dp, dp, smul_smul, gam, prod_range_succ, Nat.cast_mul, mul_inv_rev, mul_inv_cancel_left₀ this, gam]

theorem op_principalMinor (I : Finset n) (s : ℕ) {G : Pol} (hG : ∀ a ∈ I, ∀ b, pderiv (a, b) G = 0) :
    op (pm I 𝕏) (dp K n #I (s + 1) * G) = dp K n #I s * (G * pm Iᶜ 𝕏) := by
  refine ev_ext fun x hx => ?_
  rw [pm, cayley _ _ (s + 1) (fun i j => ?_) hx, ← pm, principalMinor_transpose, Fintype.card_coe]
  · simp only [map_mul, eval_principalMinor, ← jacobi I (Matrix.nonsing_inv_mul x hx.isUnit)]
    linear_combination ev x G * pm I x⁻¹ * ev_dp_succ x #I s
  · rw [pderiv_mul, hG _ i.2]; linear_combination G * det_mul_pderiv_dp (K := K) i.1 j.1 #I (s + 1)

theorem op_principalMinor_pow (I : Finset n) (s m : ℕ) {G : Pol} (hG : ∀ a ∈ I, ∀ b, pderiv (a, b) G = 0) :
    op (pm I 𝕏 ^ m) (dp K n #I (s + m) * G) = dp K n #I s * (G * pm Iᶜ 𝕏 ^ m) := by
  induction m generalizing G with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, op_mul, ← add_assoc, op_principalMinor I _ hG, ih fun a ha b => by simp [hG a ha, pderiv_principalMinor_eq_zero (notMem_compl.2 ha)]]
    ring

def tr (g h : Matrix n n K) : Pol →ₐ[K] Pol := aeval fun i => ∑ j : n × n, (g i.1 j.1 * h j.2 i.2) • X j

theorem ev_tr (g h x : Matrix n n K) (P : Pol) : ev x (tr g h P) = ev (g * x * h) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q h1 h2 => simp [h1, h2]
  | mul_X P j ih =>
    simp only [map_mul, ih]
    congr 1
    simp only [tr, aeval_X, map_sum, ev_smul, ev_X, Matrix.mul_apply, sum_mul, Fintype.sum_prod_type_right]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem op_tr (g h : Matrix n n K) (P F : Pol) : op P (tr gᵀ hᵀ F) = tr gᵀ hᵀ (op (tr g h P) F) :=
  op_subst P F (fun i j => g j.1 i.1 * h i.2 j.2) _ _ (fun _ => aeval_X _ _) fun _ => aeval_X _ _

variable (n) in
def eig (r s : ℕ) (c : K) : Submodule K Pol where
  carrier := {P | ∀ x : Matrix n n K, x.det ≠ 0 → c * ev x (op P (dp K n r s)) = x.det ^ s * ev xᵀ⁻¹ P}
  zero_mem' := by simp
  add_mem' h1 h2 x hx := by simp only [map_add, LinearMap.add_apply, mul_add, h1 x hx, h2 x hx]
  smul_mem' a P h x hx := by simp only [map_smul, LinearMap.smul_apply, ev_smul]; linear_combination a * h x hx

theorem tr_mem_eig {r s : ℕ} {c : K} {P : Pol} (hP : P ∈ eig n r s c) {g h : Matrix n n K} (hg : g.det ≠ 0) (hh : h.det ≠ 0) :
    tr g h P ∈ eig n r s c := by
  intro y hy
  obtain ⟨x, rfl⟩ : ∃ x, gᵀ * x * hᵀ = y := ⟨gᵀ⁻¹ * (y * hᵀ⁻¹), by
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ (by simpa), Matrix.nonsing_inv_mul_cancel_right _ _ (by simpa)]⟩
  have e1 : tr gᵀ hᵀ (dp K n r s) = (g.det * h.det) ^ s • dp K n r s := ev_ext fun x _ => by
    rw [ev_tr]; simp [dp]; ring
  have e2 : g * (gᵀ * x * hᵀ)ᵀ⁻¹ * h = xᵀ⁻¹ := by simp [Matrix.mul_inv_rev, mul_assoc, hg, hh]
  rw [← ev_tr, ← op_tr, e1, ev_tr, e2, map_smul, ev_smul, mul_left_comm, hP x fun h0 => hy (by simp [h0])]
  simp; ring

end ArtinSoluble.L.BerkovichSpaces.CayleyIdentity
