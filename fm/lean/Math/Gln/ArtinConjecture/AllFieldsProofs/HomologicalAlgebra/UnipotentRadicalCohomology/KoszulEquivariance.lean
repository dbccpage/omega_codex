import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.UnipotentRadicalCohomology.KoszulEquivarianceStatements
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Matrix
open ArtinAllFieldsProofs.P3_11
open scoped Kronecker
namespace ArtinAllFieldsLemmas.KoszulEquivariance

variable {κ δ : Type} [Fintype κ] [LinearOrder κ] [Fintype δ] [DecidableEq δ]

theorem diff_eval (P : MvPolynomial κ ℂ) :
    Differentiable ℝ (fun y : κ → ℝ => MvPolynomial.eval (fun i => (y i : ℂ)) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (Complex.ofRealCLM.differentiable.comp (differentiable_apply i))

theorem deriv_line (U : (κ → ℝ) → Matrix δ δ ℂ) (r c : δ)
    (h : Differentiable ℝ (fun y => U y r c)) (v : κ → ℝ) :
    HasDerivAt (fun s : ℝ => U (s • v) r c) (∑ l, (v l : ℂ) * KosQ.CoordinateDerivativeAtZero U l r c) 0 := by
  have key : ∀ w : κ → ℝ, HasDerivAt (fun s : ℝ => U (s • w) r c)
      (fderiv ℝ (fun y => U y r c) 0 w) 0 := by
    intro w
    have hl : HasDerivAt (fun s : ℝ => s • w) w 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
    exact (h 0).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (zero_smul ℝ w).symm
  have hD : ∀ l, KosQ.CoordinateDerivativeAtZero U l r c = fderiv ℝ (fun y => U y r c) 0 (Pi.single l 1) := by
    intro l
    have e : (fun s : ℝ => U (Pi.single l s) r c) = fun s : ℝ => U (s • Pi.single l (1 : ℝ)) r c := by
      funext s; rw [← Pi.single_smul, smul_eq_mul, mul_one]
    simp only [KosQ.CoordinateDerivativeAtZero, Matrix.of_apply]
    rw [e]; exact (key _).deriv
  have e : fderiv ℝ (fun y => U y r c) 0 v = ∑ l, (v l : ℂ) * KosQ.CoordinateDerivativeAtZero U l r c := by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp [map_sum, hD, Complex.real_smul]
  exact e ▸ key v

theorem hasDerivAt_entry_single (U : (κ → ℝ) → Matrix δ δ ℂ) (r c : δ)
    (h : Differentiable ℝ (fun y => U y r c)) (j : κ) :
    HasDerivAt (fun s : ℝ => U (Pi.single j s) r c) (KosQ.CoordinateDerivativeAtZero U j r c) 0 := by
  have e : ∀ s : ℝ, s • Pi.single j (1 : ℝ) = Pi.single j s := by
    intro s; rw [← Pi.single_smul, smul_eq_mul, mul_one]
  have := deriv_line U r c h (Pi.single j 1)
  simpa [e, Pi.single_apply, apply_ite Complex.ofReal, ite_mul, Finset.sum_ite_eq'] using this

theorem intertwine (U : (κ → ℝ) → Matrix δ δ ℂ) (Wm : Matrix δ δ ℂ) (a : Matrix κ κ ℝ)
    (hd : ∀ r c, Differentiable ℝ (fun y => U y r c)) (h : ∀ y, Wm * U y = U (a.mulVec y) * Wm) (j : κ) :
    Wm * KosQ.CoordinateDerivativeAtZero U j = ∑ l, (a l j : ℂ) • (KosQ.CoordinateDerivativeAtZero U l * Wm) := by
  ext r c
  have hL : HasDerivAt (fun s : ℝ => (Wm * U (Pi.single j s)) r c) ((Wm * KosQ.CoordinateDerivativeAtZero U j) r c) 0 := by
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun x _ => (hasDerivAt_entry_single U x c (hd x c) j).const_mul (Wm r x)
  have ev : ∀ s : ℝ, a.mulVec (Pi.single j s) = s • fun l => a l j := by
    intro s; funext i; simp [Matrix.mulVec_single, mul_comm]
  have hR : HasDerivAt (fun s : ℝ => (Wm * U (Pi.single j s)) r c)
      (∑ x, (∑ l, (a l j : ℂ) * KosQ.CoordinateDerivativeAtZero U l r x) * Wm x c) 0 := by
    have e : (fun s : ℝ => (Wm * U (Pi.single j s)) r c) =
        fun s : ℝ => ∑ x, U (s • fun l => a l j) r x * Wm x c := by
      funext s; rw [h, ev, Matrix.mul_apply]
    rw [e]
    exact HasDerivAt.fun_sum fun x _ => (deriv_line U r x (hd r x) fun l => a l j).mul_const (Wm x c)
  rw [hL.unique hR]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem koszulDifferentialMatrix_eq_sum (U : (κ → ℝ) → Matrix δ δ ℂ) :
    KosQ.koszulDifferentialMatrix U = ∑ j, UnitaryBaseChange.eps ℂ j ⊗ₖ KosQ.CoordinateDerivativeAtZero U j := by
  ext ⟨S, r⟩ ⟨T, c⟩
  simp only [KosQ.koszulDifferentialMatrix, Matrix.of_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, UnitaryBaseChange.eps]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j ∈ S), Finset.filter_univ_mem]
  have z : ∀ j ∈ Finset.univ.filter (fun j => ¬ j ∈ S),
      (if j ∉ T ∧ S = insert j T then (-1 : ℂ) ^ (T.filter (· < j)).card else 0) * KosQ.CoordinateDerivativeAtZero U j r c = 0 := by
    intro j hj
    rw [if_neg, zero_mul]
    rintro ⟨-, hS⟩
    exact (Finset.mem_filter.1 hj).2 (hS ▸ Finset.mem_insert_self j T)
  rw [Finset.sum_eq_zero z, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  by_cases hT : T = S.erase j
  · have hf : T.filter (· < j) = S.filter (· < j) := by
      subst hT; ext x; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun hx => ⟨hx.1.2, hx.2⟩, fun hx => ⟨⟨ne_of_lt hx.2, hx.1⟩, hx.2⟩⟩
    rw [if_pos hT, if_pos, KosQ.koszulIndexSign, hf]
    subst hT
    exact ⟨Finset.notMem_erase j S, (Finset.insert_erase hj).symm⟩
  · rw [if_neg hT, if_neg, zero_mul]
    rintro ⟨hn, rfl⟩
    exact hT (Finset.erase_insert hn).symm

theorem contract (A B : Matrix κ κ ℂ) (h : A * Bᵀ = 1) (X Y : κ → ℂ) :
    ∑ j, (∑ k, A k j * X k) * (∑ l, B l j * Y l) = ∑ k, X k * Y k := by
  calc ∑ j, (∑ k, A k j * X k) * (∑ l, B l j * Y l)
      = ∑ j, ∑ k, ∑ l, (A k j * B l j) * (X k * Y l) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ k, ∑ l, (∑ j, A k j * B l j) * (X k * Y l) := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ k, X k * Y k := by
        have e : ∀ k l, (∑ j, A k j * B l j) = (1 : Matrix κ κ ℂ) k l := by
          intro k l; rw [← h]; rfl
        simp [e, Matrix.one_apply]

theorem comm_kos (U : (κ → ℝ) → Matrix δ δ ℂ) (Wm : Matrix δ δ ℂ) (a b : Matrix κ κ ℝ) (hab : a * b = 1)
    (h : ∀ j, Wm * KosQ.CoordinateDerivativeAtZero U j = ∑ l, (a l j : ℂ) • (KosQ.CoordinateDerivativeAtZero U l * Wm)) :
    (LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam b.transpose)) ⊗ₖ Wm * KosQ.koszulDifferentialMatrix U =
      KosQ.koszulDifferentialMatrix U * (LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam b.transpose)) ⊗ₖ Wm := by
  have hc : LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam b.transpose) = UnitaryBaseChange.Lam (b.transpose.map Complex.ofRealHom) :=
    UnitaryBaseChange.Lam_map Complex.ofRealHom _
  rw [koszulDifferentialMatrix_eq_sum, Finset.mul_sum, Finset.sum_mul, hc]
  simp only [← Matrix.mul_kronecker_mul, UnitaryBaseChange.Lam_eps, h, Finset.sum_mul, Matrix.smul_mul]
  ext ⟨S, r⟩ ⟨T, c⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
  refine contract (b.transpose.map Complex.ofRealHom) (a.map Complex.ofRealHom) ?_ _ _
  rw [Matrix.transpose_map, ← Matrix.transpose_mul, ← Matrix.map_mul, hab]
  simp

end ArtinAllFieldsLemmas.KoszulEquivariance

theorem ArtinAllFieldsProofs.P3_11.kosEqv_holds : ArtinAllFieldsProofs.P3_11.KosEqv := by
  unfold ArtinAllFieldsProofs.P3_11.KosEqv
  intro Q M 𝒬 ℳ κ δ _ _ _ _ _ _ _ _ ι ι' π σ p K W ad u U W' hA hW'
  have hd : ∀ r c, Differentiable ℝ (fun y => U y r c) := by
    intro r c
    obtain ⟨P, hP⟩ := hA.pol r c
    simp only [hP]
    exact ArtinAllFieldsLemmas.KoszulEquivariance.diff_eval P
  refine ⟨fun j r c => ArtinAllFieldsLemmas.KoszulEquivariance.hasDerivAt_entry_single U r c (hd r c) j, fun m => ?_⟩
  rw [hW' m]
  exact ArtinAllFieldsLemmas.KoszulEquivariance.comm_kos U (W (σ m)) (ad m) (ad m⁻¹) (by rw [← map_mul, mul_inv_cancel, map_one])
    (ArtinAllFieldsLemmas.KoszulEquivariance.intertwine U (W (σ m)) (ad m) hd (hA.eqv m))
