import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.CayleyIdentity.Minors
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.HighestWeightCoefficient
noncomputable section
open MvPolynomial Finset
open scoped Matrix
namespace ArtinSoluble.L.BerkovichSpaces.CayleyIdentity
open Loc Loc.Highest
variable {K : Type} [Field K] [CharZero K] {N : ℕ}
local notation "Pol" => MvPolynomial (Fin N × Fin N) K
local notation "𝕏" => Matrix.mvPolynomialX (Fin N) (Fin N) K

variable (N) in
def upTo (j : ℕ) : Finset (Fin N) := {i | i.1 ≤ j}

theorem upTo_eq (j : Fin N) : upTo N j = Iic j := by ext; simp [upTo]

theorem op_prod_principalMinor_pow (k : ℕ) (w : ℕ → ℕ) (hw : ∀ i, w (i + 1) ≤ w i) (j : ℕ) (hj : j ≤ N) :
    (∏ i ∈ range j, ((k + w i + (N - (i + 1))).factorial : K)) •
      op (∏ i ∈ range j, pm (upTo N i)ᶜ 𝕏 ^ (w i - w (i + 1))) (dp K _ N (k + w 0)) =
    dp K _ (N - j) (k + w j) * ∏ i ∈ range j, pm (upTo N i) 𝕏 ^ (w i - w (i + 1)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hc : #(upTo N j)ᶜ = N - (j + 1) := by rw [card_compl, upTo_eq ⟨j, hj⟩]; simp
    rw [prod_range_succ_comm, prod_range_succ_comm, op_mul, mul_smul, ← LinearMap.map_smul, ih (by omega), ← LinearMap.map_smul,
      ← smul_mul_assoc, show N - j = N - (j + 1) + 1 by omega, dp_succ, ← hc,
      show k + w j = k + w (j + 1) + (w j - w (j + 1)) by have := hw j; omega, op_principalMinor_pow, compl_compl, prod_range_succ]
    intro a ha b
    rw [pderiv_finset_prod]
    refine sum_eq_zero fun i hi => ?_
    rw [pderiv_pow, pderiv_principalMinor_eq_zero, mul_zero, zero_mul]
    simp [upTo] at ha hi ⊢; omega

variable (𝒱 : Weight N)

include 𝒱 in
theorem pos : 0 < N := 𝒱.isLeast.1.choose.pos

theorem sup_highestWeight : univ.sup 𝒱.hw = 𝒱.hw ⟨0, pos 𝒱⟩ :=
  le_antisymm (Finset.sup_le fun i _ => highestWeight_antitone 𝒱 (Nat.zero_le i.1)) (le_sup (mem_univ _))

variable (K) in
def coTop : Pol := ∏ i, pm (Iic i)ᶜ 𝕏 ^ diffs 𝒱 i

theorem ev_coTop {x : Matrix (Fin N) (Fin N) K} (hx : x.det ≠ 0) : ev x (coTop K 𝒱) = top (diffs 𝒱) x⁻¹ * x.det ^ univ.sup 𝒱.hw := by
  rw [sup_highestWeight, ← sum_diffs, eq_univ_of_forall (s := Ici _) fun i : Fin N => mem_Ici.2 (show ⟨0, pos 𝒱⟩ ≤ i from Nat.zero_le i.1)]
  simp only [coTop, map_prod, map_pow, eval_principalMinor, ← jacobi _ (Matrix.nonsing_inv_mul x hx.isUnit), mul_pow, prod_mul_distrib,
    prod_pow_eq_pow_sum]
  rfl

theorem coTop_mem (k : ℕ) : coTop K 𝒱 ∈ eig (Fin N) N (k + univ.sup 𝒱.hw) (𝒱.fact (k + 1 - 𝒱.low) : K) := by
  have h := op_prod_principalMinor_pow (K := K) k (fun i => if h : i < N then 𝒱.hw ⟨i, h⟩ else 0) (fun i => by
    split_ifs
    · exact highestWeight_antitone 𝒱 (Nat.le_succ i)
    all_goals omega) N le_rfl
  simp only [prod_range, Fin.is_lt, dif_pos, pos 𝒱, upTo_eq, ← sup_highestWeight, lt_irrefl, dite_false, Nat.sub_self, add_zero, Fin.eta] at h
  have e : 𝒱.fact (k + 1 - 𝒱.low) = ∏ i, (k + 𝒱.hw i + (N - (i + 1))).factorial :=
    prod_congr rfl fun i _ => congrArg _ (by have := 𝒱.highestWeightEq i; omega)
  rw [← Nat.cast_prod, ← e] at h
  change _ • op (coTop K 𝒱) _ = _ * top (diffs 𝒱) 𝕏 at h
  intro x hx
  have ht : top (diffs 𝒱) xᵀ = top (diffs 𝒱) x := by simp only [top, minor, ← Matrix.transpose_submatrix, Matrix.det_transpose]
  rw [← ev_smul, h, ev_coTop 𝒱 (by simpa), Matrix.nonsing_inv_nonsing_inv _ (by simpa), map_mul, Highest.map_top, ht]
  simp [dp, gam, pow_add]; field_simp

theorem exists_mem (W : Submodule K Pol) (h0 : coTop K 𝒱 ∈ W)
    (hW : ∀ P ∈ W, ∀ g h : Matrix (Fin N) (Fin N) K, g.det ≠ 0 → h.det ≠ 0 → CayleyIdentity.tr g h P ∈ W) (u v : 𝒱.d) :
    ∃ P ∈ W, ∀ x : Matrix (Fin N) (Fin N) K, x.det ≠ 0 → ev x P = 𝒱.ρ x⁻¹ u v * x.det ^ univ.sup 𝒱.hw := by
  let U : Submodule K (Matrix 𝒱.d 𝒱.d K → K) :=
    { carrier := {φ | ∃ P ∈ W, ∀ x : Matrix (Fin N) (Fin N) K, x.det ≠ 0 → ev x P = φ (𝒱.ρ x⁻¹) * x.det ^ univ.sup 𝒱.hw}
      zero_mem' := ⟨0, zero_mem _, by simp⟩
      add_mem' := fun ⟨P, hP, h⟩ ⟨Q, hQ, h'⟩ => ⟨P + Q, add_mem hP hQ, fun x hx => by simp [h x hx, h' x hx, add_mul]⟩
      smul_mem' := fun a _ ⟨P, hP, h⟩ => ⟨a • P, W.smul_mem a hP, fun x hx => by simp [h x hx, mul_assoc]⟩ }
  obtain ⟨c, hc, e⟩ := Highest.exists_covec 𝒱
  have sp : ∀ A, A ∈ Submodule.span K (Set.range fun g : GL (Fin N) K => 𝒱.ρ g.1) :=
    Submodule.eq_top_iff'.1 (span_eq_top_of fun a h => indep_ρ 𝒱 a fun g => h _ ⟨g, rfl⟩)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Matrix 𝒱.d 𝒱.d K →ₗ[K] K, ∀ M, ℓ M = (fun i => (c i : K)) ⬝ᵥ M *ᵥ fun i => (𝒱.vec i : K) :=
    ⟨⟨⟨fun M => (fun i => (c i : K)) ⬝ᵥ M *ᵥ fun i => (𝒱.vec i : K), by simp [Matrix.add_mulVec]⟩, by simp [Matrix.smul_mulVec]⟩, fun _ => rfl⟩
  have key : ∀ A B, (fun M : Matrix 𝒱.d 𝒱.d K => ℓ (A * M * B)) ∈ U := fun A B => by
    induction sp A, sp B using Submodule.span_induction₂ with
    | mem_mem A B hA hB =>
      obtain ⟨g, rfl⟩ := hA
      obtain ⟨h, rfl⟩ := hB
      have hg := g.det_ne_zero
      have hh := h.det_ne_zero
      refine ⟨_, W.smul_mem ((c ⬝ᵥ 𝒱.vec : ℤ) * (g.1.det * h.1.det) ^ univ.sup 𝒱.hw) (hW _ h0 h.1⁻¹ g.1⁻¹ (by simpa) (by simpa)), fun x hx => ?_⟩
      simp only [← map_mul, hℓ, e, ev_smul, ev_tr]
      rw [ev_coTop 𝒱 (by simp [hg, hh, hx])]
      simp [Matrix.mul_inv_rev, hg, hh, mul_assoc, mul_pow]; field_simp; simp
    | zero_left => convert U.zero_mem using 1; ext; simp
    | zero_right => convert U.zero_mem using 1; ext; simp
    | add_left _ _ _ _ _ _ h h' => convert U.add_mem h h' using 1; ext; simp [add_mul]
    | add_right _ _ _ _ _ _ h h' => convert U.add_mem h h' using 1; ext; simp [mul_add]
    | smul_left a _ _ _ _ h => convert U.smul_mem a h using 1; ext; simp
    | smul_right a _ _ _ _ h => convert U.smul_mem a h using 1; ext; simp
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero hc
  change (fun M : Matrix 𝒱.d 𝒱.d K => M u v) ∈ U
  rw [← U.smul_mem_iff (Int.cast_ne_zero (α := K).2 hi)]
  convert key (.single i u 1) (.single v i 1) using 1
  ext M
  simp [hℓ, Matrix.single_mulVec_eq]; ring

variable (K) in
theorem exists_coPoly (u v : 𝒱.d) (k : ℕ) : ∃ P : Pol,
    (∀ g : GL (Fin N) K, eval (fun i => g i.1 i.2) P = 𝒱.ρ (g⁻¹).1 u v * g.1.det ^ univ.sup 𝒱.hw) ∧
    (𝒱.fact (k + 1 - 𝒱.low) : K) • op P (dp K _ N (k + univ.sup 𝒱.hw)) =
      rename Prod.swap ((𝒱.poly u v).map (Int.castRingHom K) * Matrix.det 𝕏 ^ k) := by
  obtain ⟨P, hP, h⟩ := exists_mem 𝒱 _ (coTop_mem (K := K) 𝒱 k) (fun P hP _ _ => tr_mem_eig hP) u v
  refine ⟨P, fun g => (h g g.det_ne_zero).trans (by simp), ev_ext fun x hx => ?_⟩
  have e1 : ∀ Q : Pol, ev x (rename Prod.swap Q) = ev xᵀ Q := fun Q => eval_rename _ _ _
  have e2 : ev xᵀ ((𝒱.poly u v).map (Int.castRingHom K)) = 𝒱.ρ xᵀ u v := eval_map _ _ _
  rw [ev_smul, hP x hx, h _ (by simpa), Matrix.nonsing_inv_nonsing_inv _ (by simpa), e1, map_mul, e2]
  simp [pow_add]; field_simp

variable (K N) in
def ker (m : ℕ) : Pol := if N ≤ m then dp K _ N (m - N) else 0

theorem det_mul_pderiv_ker (a b : Fin N) (m : ℕ) : Matrix.det 𝕏 * pderiv (a, b) (ker K N m) = (m - N : ℕ) * Matrix.adjugate 𝕏 b a * ker K N m := by
  rw [ker]; split_ifs
  · exact det_mul_pderiv_dp _ _ _ _
  · simp

theorem ev_ker_succ (hN : 0 < N) (x : Matrix (Fin N) (Fin N) K) (m : ℕ) :
    (m + 1 - N).ascFactorial N * ev x (ker K N (m + 1)) = x.det * ev x (ker K N m) := by
  by_cases h : N ≤ m
  · rw [ker, ker, if_pos h, if_pos (by omega), show m + 1 - N = m - N + 1 by omega, ev_dp_succ]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 hN
    rw [show m + 1 - (n + 1) = 0 by omega, Nat.zero_ascFactorial, ker, ker, if_neg h]; simp

theorem op_det_ker (hN : 0 < N) (m : ℕ) : op (Matrix.det 𝕏) (ker K N (m + 1)) = ker K N m := ev_ext fun x hx => by
  refine (cayley id id _ (fun i j => det_mul_pderiv_ker i j (m + 1)) hx).trans ?_
  rw [Fintype.card_fin, ev_ker_succ hN]; simp; field_simp

theorem op_det_pow_ker (hN : 0 < N) (m l : ℕ) : op (Matrix.det 𝕏 ^ l) (ker K N (m + l)) = ker K N m := by
  induction l with
  | zero => simp
  | succ l ih => rw [pow_succ, op_mul, ← add_assoc, op_det_ker hN, ih]

theorem smul_op_pderiv_det_ker (i : Fin N × Fin N) (m : ℕ) : (m : K) • op (pderiv i (Matrix.det 𝕏)) (ker K N (m + 1)) = X i * ker K N m := by
  obtain ⟨a, b⟩ := i
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 a.pos
  obtain h | h := lt_or_ge m n
  · rw [ker, ker, if_neg (by omega), if_neg (by omega)]; simp
  refine ev_ext fun x hx => ?_
  have e1 := ev_ker_succ n.succ_pos x m
  rw [Nat.ascFactorial_succ, show m + 1 - (n + 1) + n = m by omega, Nat.cast_mul] at e1
  have e2 : x.det * x⁻¹ᵀ.adjugate b a = x a b := by
    have := congrFun (congrFun (x.nonsing_inv_nonsing_inv hx.isUnit) a) b
    rw [Matrix.inv_def] at this
    simpa [← Matrix.adjugate_transpose] using this
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix] at e2
  rw [pderiv_det, Matrix.adjugate_fin_succ_eq_det_submatrix, show (-1 : MvPolynomial (Fin (n + 1) × Fin (n + 1)) K) ^ (a + b : ℕ) = C ((-1) ^ (a + b : ℕ)) by simp, op_mul, op_C,
    ev_smul, ev_smul, cayley _ _ _ (fun i j => det_mul_pderiv_ker _ _ (m + 1)) hx, Fintype.card_fin, map_mul, ev_X, ← e2]
  linear_combination (-1) ^ (a + b : ℕ) * (x⁻¹ᵀ.submatrix a.succAbove b.succAbove).det * e1

end ArtinSoluble.L.BerkovichSpaces.CayleyIdentity
