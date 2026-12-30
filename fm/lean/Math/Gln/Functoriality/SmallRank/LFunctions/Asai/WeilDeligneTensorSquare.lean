import Gln.Functoriality.SmallRank.LFunctions.Asai.ContragredientTraces
import Gln.Functoriality.SmallRank.Statements.Functoriality.ArtinAutomorphy
section
open Module Finset
open scoped Classical Matrix Kronecker
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.A.SymmSquareLocalExactness
open WeilDeligneTheory WeilDeligneTheory.P CharactersWithLocalConditions SymmetricPowerDeduction.Loc
abbrev I3 : Type := Fin 3 × Fin 3
def sx : Fin 3 → Fin 3 → Fin 6 := ![![0, 3, 4], ![3, 1, 5], ![4, 5, 2]]
def pa : Fin 6 → Fin 3 := ![0, 1, 2, 0, 0, 1]
def pb : Fin 6 → Fin 3 := ![0, 1, 2, 1, 2, 2]
def qa : Fin 3 → Fin 3 := ![1, 2, 0]
def qb : Fin 3 → Fin 3 := ![2, 0, 1]
def e0 : Fin 3 → Fin 3 → Fin 3 → ℤ :=
  ![![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]], ![![0, 0, -1], ![0, 0, 0], ![1, 0, 0]], ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]]
theorem symIndex_comm : ∀ i j, sx i j = sx j i := by decide
theorem sx_pa_pb : ∀ c, sx (pa c) (pb c) = c := by decide
theorem pa_pb_symIndex : ∀ i j, (pa (sx i j) = i ∧ pb (sx i j) = j) ∨ (pa (sx i j) = j ∧ pb (sx i j) = i) := by decide
theorem e0_anti : ∀ i j c, e0 j i c = -e0 i j c := by decide
theorem e0_q : ∀ c d, e0 (qa c) (qb c) d = if c = d then 1 else 0 := by decide
def SymSquareInclusion : Matrix I3 (Fin 6) ℂ := Matrix.of fun p c => if c = sx p.1 p.2 then 1 else 0
def R6 : Matrix (Fin 6) I3 ℂ := Matrix.of fun c p => if p = (pa c, pb c) then 1 else 0
def ExtSquareInclusion : Matrix I3 (Fin 3) ℂ := Matrix.of fun p c => (e0 p.1 p.2 c : ℂ)
def R3 : Matrix (Fin 3) I3 ℂ := Matrix.of fun c p => if p = (qa c, qb c) then 1 else 0
section
variable {d : ℕ}
theorem R6_mul_apply (M : Matrix I3 (Fin d) ℂ) (c e) : (R6 * M) c e = M (pa c, pb c) e := by
  simp [Matrix.mul_apply, R6]
theorem R3_mul_apply (M : Matrix I3 (Fin d) ℂ) (c e) : (R3 * M) c e = M (qa c, qb c) e := by
  simp [Matrix.mul_apply, R3]
theorem symSquareInclusion_mul_apply (Y : Matrix (Fin 6) (Fin d) ℂ) (p e) : (SymSquareInclusion * Y) p e = Y (sx p.1 p.2) e := by
  simp [Matrix.mul_apply, SymSquareInclusion]
theorem R6_mul_symSquareInclusion : R6 * SymSquareInclusion = 1 := by
  ext c e
  rw [R6_mul_apply]
  simp only [SymSquareInclusion, Matrix.of_apply, sx_pa_pb, Matrix.one_apply]
  exact if_congr eq_comm rfl rfl
theorem R3_mul_extSquareInclusion : R3 * ExtSquareInclusion = 1 := by
  ext c e
  rw [R3_mul_apply]
  simp only [ExtSquareInclusion, Matrix.of_apply, e0_q, Matrix.one_apply]
  split_ifs <;> simp
def IsSymmetricRows (M : Matrix I3 (Fin d) ℂ) : Prop := ∀ i j e, M (j, i) e = M (i, j) e
def IsAntisymmetricRows (M : Matrix I3 (Fin d) ℂ) : Prop := ∀ i j e, M (j, i) e = -M (i, j) e
theorem Pm_mul_R6_mul_of_symmetric {M : Matrix I3 (Fin d) ℂ} (h : IsSymmetricRows M) : SymSquareInclusion * (R6 * M) = M := by
  ext ⟨i, j⟩ e
  rw [symSquareInclusion_mul_apply, R6_mul_apply]
  rcases pa_pb_symIndex i j with ⟨a, b⟩ | ⟨a, b⟩
  · simp only [a, b]
  · simp only [a, b]; exact h _ _ _
theorem Qm_mul_R3_mul_of_antisymmetric {M : Matrix I3 (Fin d) ℂ} (h : IsAntisymmetricRows M) : ExtSquareInclusion * (R3 * M) = M := by
  have h00 : ∀ i e, M (i, i) e = 0 := fun i e => self_eq_neg.1 (h i i e)
  ext ⟨i, j⟩ e
  have h10 := h 0 1 e
  have h21 := h 1 2 e
  have h02 := h 2 0 e
  rw [Matrix.mul_apply, Fin.sum_univ_three, R3_mul_apply, R3_mul_apply, R3_mul_apply]
  fin_cases i <;> fin_cases j <;> simp [ExtSquareInclusion, e0, qa, qb, h00, h10, h21, h02]
theorem pow_sub {A : Matrix I3 I3 ℂ} {I : Matrix I3 (Fin d) ℂ} {Y : Matrix (Fin d) (Fin d) ℂ} (h : A * I = I * Y) (k : ℕ) :
    A ^ k * I = I * Y ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, h, Matrix.mul_assoc, ← pow_succ']
def Sw (T : Matrix I3 I3 ℂ) : Prop := ∀ i j k l, T (j, i) (l, k) = T (i, j) (k, l)
theorem symmetricRows_mul_of_commutesWithSwap {T : Matrix I3 I3 ℂ} {M : Matrix I3 (Fin d) ℂ} (hT : Sw T) (h : IsSymmetricRows M) : IsSymmetricRows (T * M) := fun i j e => by
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (Equiv.prodComm (Fin 3) (Fin 3))]
  refine sum_congr rfl fun p _ => ?_
  obtain ⟨k, l⟩ := p
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
  rw [hT, h]
theorem isAntisymmetricRows_mul_of_commutesWithSwap {T : Matrix I3 I3 ℂ} {M : Matrix I3 (Fin d) ℂ} (hT : Sw T) (h : IsAntisymmetricRows M) : IsAntisymmetricRows (T * M) := fun i j e => by
  rw [Matrix.mul_apply, Matrix.mul_apply, ← sum_neg_distrib, ← Equiv.sum_comp (Equiv.prodComm (Fin 3) (Fin 3))]
  refine sum_congr rfl fun p _ => ?_
  obtain ⟨k, l⟩ := p
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
  rw [hT, h, mul_neg]
end
theorem commutesWithSwap_kronecker_self (g : Mat 3 ℂ) : Sw (g ⊗ₖ g) := fun i j k l => by
  simp only [Matrix.kroneckerMap_apply]; ring
theorem commutesWithSwap_kronecker_sum (N : Mat 3 ℂ) : Sw (N ⊗ₖ (1 : Mat 3 ℂ) + (1 : Mat 3 ℂ) ⊗ₖ N) := fun i j k l => by
  simp only [Matrix.add_apply, Matrix.kroneckerMap_apply]; ring
theorem symmetric_Pm : IsSymmetricRows SymSquareInclusion := fun i j e => by
  show (if e = sx j i then (1 : ℂ) else 0) = if e = sx i j then 1 else 0
  rw [symIndex_comm j i]
theorem antisymmetric_Qm : IsAntisymmetricRows ExtSquareInclusion := fun i j e => by
  show ((e0 j i e : ℤ) : ℂ) = -((e0 i j e : ℤ) : ℂ)
  rw [e0_anti]; push_cast; rfl
variable {x : Pt}
def G2 (V : WeilDeligneRep₂ x.k x.P ℂ 3) (w : x.W) : Matrix I3 I3 ℂ := V.ρ w ⊗ₖ V.ρ w
def N2 (V : WeilDeligneRep₂ x.k x.P ℂ 3) : Matrix I3 I3 ℂ := V.N ⊗ₖ (1 : Mat 3 ℂ) + (1 : Mat 3 ℂ) ⊗ₖ V.N
theorem G2_mul (V : WeilDeligneRep₂ x.k x.P ℂ 3) (a b : x.W) : G2 V (a * b) = G2 V a * G2 V b := by
  simp [G2, ← Matrix.mul_kronecker_mul]
theorem G2_eq_one (V : WeilDeligneRep₂ x.k x.P ℂ 3) {a : x.W} (h : V.ρ a = 1) : G2 V a = 1 := by
  simp [G2, h]
theorem N2_rel (V : WeilDeligneRep₂ x.k x.P ℂ 3) (w : x.W) :
    G2 V w * N2 V = ((GaloisComparison.qq x.k x.P : ℂ) ^ deg x.k x.P w) • (N2 V * G2 V w) := by
  simp [G2, N2, mul_add, add_mul, ← Matrix.mul_kronecker_mul, V.rel, Matrix.smul_kronecker, Matrix.kronecker_smul]
theorem N2_nil (V : WeilDeligneRep₂ x.k x.P ℂ 3) : IsNilpotent (N2 V) := by
  have pw : ∀ (A B : Mat 3 ℂ) k, (A ⊗ₖ B) ^ k = (A ^ k) ⊗ₖ (B ^ k) := fun A B k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, ← Matrix.mul_kronecker_mul, pow_succ, pow_succ]
  exact Commute.isNilpotent_add (by simp [Commute, SemiconjBy, ← Matrix.mul_kronecker_mul])
    (V.nil.imp fun k hk => by rw [pw, hk]; simp) (V.nil.imp fun k hk => by rw [pw, hk]; simp)
def subW (V : WeilDeligneRep₂ x.k x.P ℂ 3) {d : ℕ} (I : Matrix I3 (Fin d) ℂ) (R : Matrix (Fin d) I3 ℂ) (h1 : R * I = 1)
    (hG : ∀ w, G2 V w * I = I * (R * (G2 V w * I))) (hN : N2 V * I = I * (R * (N2 V * I))) : WeilDeligneRep₂ x.k x.P ℂ d where
  ρ := { toFun := fun w => R * (G2 V w * I)
         map_one' := by rw [G2_eq_one V (map_one V.ρ), Matrix.one_mul, h1]
         map_mul' := fun a b => by
           rw [G2_mul]
           calc R * (G2 V a * G2 V b * I) = R * (G2 V a * (G2 V b * I)) := by rw [Matrix.mul_assoc]
             _ = R * (G2 V a * (I * (R * (G2 V b * I)))) := by rw [← hG b]
             _ = R * (G2 V a * I) * (R * (G2 V b * I)) := by simp only [Matrix.mul_assoc] }
  N := R * (N2 V * I)
  smooth := V.smooth.imp fun _ h => ⟨h.1, fun g a b => by
    show R * (G2 V g * I) = 1
    rw [G2_eq_one V (h.2 g a b), Matrix.one_mul, h1]⟩
  nil := by
    obtain ⟨k, hk⟩ := N2_nil V
    refine ⟨k, ?_⟩
    have := congrArg (R * ·) (pow_sub hN k)
    simp only [hk, Matrix.zero_mul, Matrix.mul_zero, ← Matrix.mul_assoc, h1, Matrix.one_mul] at this
    simpa [Matrix.mul_assoc] using this.symm
  rel w := by
    have a : R * (G2 V w * I) * (R * (N2 V * I)) = R * (G2 V w * N2 V * I) := by
      calc R * (G2 V w * I) * (R * (N2 V * I)) = R * (G2 V w * (I * (R * (N2 V * I)))) := by simp only [Matrix.mul_assoc]
        _ = R * (G2 V w * N2 V * I) := by rw [← hN, Matrix.mul_assoc]
    have b : R * (N2 V * I) * (R * (G2 V w * I)) = R * (N2 V * G2 V w * I) := by
      calc R * (N2 V * I) * (R * (G2 V w * I)) = R * (N2 V * (I * (R * (G2 V w * I)))) := by simp only [Matrix.mul_assoc]
        _ = R * (N2 V * G2 V w * I) := by rw [← hG w, Matrix.mul_assoc]
    show R * (G2 V w * I) * (R * (N2 V * I)) = _ • (R * (N2 V * I) * (R * (G2 V w * I)))
    rw [a, b, N2_rel, Matrix.smul_mul, Matrix.mul_smul]
def weilDeligneSymSquare (V : WeilDeligneRep₂ x.k x.P ℂ 3) : WeilDeligneRep₂ x.k x.P ℂ 6 := subW V SymSquareInclusion R6 R6_mul_symSquareInclusion
  (fun w => (Pm_mul_R6_mul_of_symmetric (symmetricRows_mul_of_commutesWithSwap (commutesWithSwap_kronecker_self _) symmetric_Pm)).symm) (Pm_mul_R6_mul_of_symmetric (symmetricRows_mul_of_commutesWithSwap (commutesWithSwap_kronecker_sum _) symmetric_Pm)).symm
def weilDeligneExtSquare (V : WeilDeligneRep₂ x.k x.P ℂ 3) : WeilDeligneRep₂ x.k x.P ℂ 3 := subW V ExtSquareInclusion R3 R3_mul_extSquareInclusion
  (fun w => (Qm_mul_R3_mul_of_antisymmetric (isAntisymmetricRows_mul_of_commutesWithSwap (commutesWithSwap_kronecker_self _) antisymmetric_Qm)).symm) (Qm_mul_R3_mul_of_antisymmetric (isAntisymmetricRows_mul_of_commutesWithSwap (commutesWithSwap_kronecker_sum _) antisymmetric_Qm)).symm
theorem sym_G (V : WeilDeligneRep₂ x.k x.P ℂ 3) (w : x.W) : G2 V w * SymSquareInclusion = SymSquareInclusion * (weilDeligneSymSquare V).ρ w := (Pm_mul_R6_mul_of_symmetric (symmetricRows_mul_of_commutesWithSwap (commutesWithSwap_kronecker_self _) symmetric_Pm)).symm
theorem sym_N (V : WeilDeligneRep₂ x.k x.P ℂ 3) : N2 V * SymSquareInclusion = SymSquareInclusion * (weilDeligneSymSquare V).N := (Pm_mul_R6_mul_of_symmetric (symmetricRows_mul_of_commutesWithSwap (commutesWithSwap_kronecker_sum _) symmetric_Pm)).symm
theorem lam_G (V : WeilDeligneRep₂ x.k x.P ℂ 3) (w : x.W) : G2 V w * ExtSquareInclusion = ExtSquareInclusion * (weilDeligneExtSquare V).ρ w := (Qm_mul_R3_mul_of_antisymmetric (isAntisymmetricRows_mul_of_commutesWithSwap (commutesWithSwap_kronecker_self _) antisymmetric_Qm)).symm
theorem lam_N (V : WeilDeligneRep₂ x.k x.P ℂ 3) : N2 V * ExtSquareInclusion = ExtSquareInclusion * (weilDeligneExtSquare V).N := (Qm_mul_R3_mul_of_antisymmetric (isAntisymmetricRows_mul_of_commutesWithSwap (commutesWithSwap_kronecker_sum _) antisymmetric_Qm)).symm
end CyclicBaseChange.A.SymmSquareLocalExactness
end
end
section
open Module Finset
open scoped Classical Matrix Kronecker
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.A.SymmSquareLocalExactness
open WeilDeligneTheory WeilDeligneTheory.P CharactersWithLocalConditions SymmetricPowerDeduction.Loc
theorem kronecker_mul_extSquareInclusion (g : Mat 3 ℂ) : (g ⊗ₖ g) * ExtSquareInclusion = ExtSquareInclusion * g.adjugateᵀ := by
  ext ⟨i, j⟩ c
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three, Matrix.kroneckerMap_apply, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> fin_cases c <;> simp [ExtSquareInclusion, e0, Matrix.adjugate_fin_three] <;> ring
theorem kronecker_sum_mul_extSquareInclusion (N : Mat 3 ℂ) (h : N 0 0 + N 1 1 + N 2 2 = 0) :
    (N ⊗ₖ (1 : Mat 3 ℂ) + (1 : Mat 3 ℂ) ⊗ₖ N) * ExtSquareInclusion = ExtSquareInclusion * (-Nᵀ) := by
  ext ⟨i, j⟩ c
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three, Matrix.add_apply, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply, Matrix.neg_apply]
  fin_cases i <;> fin_cases j <;> fin_cases c <;> simp [ExtSquareInclusion, e0, Matrix.one_apply] <;>
    first | ring1 | linear_combination h | linear_combination -h
theorem primitiveTrace_smul₂ {E V : Type} [Field E] [AddCommGroup V] [Module E V] [FiniteDimensional E V] {A N : End E V} {ν : E}
    (h : A * N = ν • (N * A)) (hν : ν ≠ 0) (c : E) (j : ℕ) : pr (c • A) N j = c * pr A N j := by
  rw [pr, pr, traceOn_smul (stable_kerInfRangePow h hν j), traceOn_smul (stable_kerInfRangePow h hν (j + 1)), mul_sub]
theorem dual_rel {n : ℕ} {A B N : Mat n ℂ} {ν : ℂ} (hν : ν ≠ 0) (h1 : A * B = 1) (h2 : B * A = 1)
    (h : L A * L N = ν • (L N * L A)) : L Bᵀ * L (-Nᵀ) = ν • (L (-Nᵀ) * L Bᵀ) := by
  have a1 : L A * L B = 1 := by rw [← P.L_mul, h1, L_one]
  have a2 : L B * L A = 1 := by rw [← P.L_mul, h2, L_one]
  have hb := inv_rel a1 a2 h hν
  have e2 : L N * L B = ν • (L B * L N) := by rw [hb, smul_smul, mul_inv_cancel₀ hν, one_smul]
  have e3 := congrArg tp e2
  rw [endTranspose_mul, endTranspose_smul, endTranspose_mul, tp_L_eq_L_transpose, tp_L_eq_L_transpose] at e3
  rw [L_neg]
  exact g_rel e3
variable {x : Pt}
theorem tr0 (V : WeilDeligneRep₂ x.k x.P ℂ 3) : V.N 0 0 + V.N 1 1 + V.N 2 2 = 0 := by
  have := Matrix.isNilpotent_trace_of_isNilpotent V.nil
  have e := this.eq_zero
  simpa [Matrix.trace_fin_three] using e
theorem lam_rho (V : WeilDeligneRep₂ x.k x.P ℂ 3) (w : x.W) : (weilDeligneExtSquare V).ρ w = (V.ρ w).adjugateᵀ := by
  show R3 * (G2 V w * ExtSquareInclusion) = _
  rw [G2, kronecker_mul_extSquareInclusion, ← Matrix.mul_assoc, R3_mul_extSquareInclusion, Matrix.one_mul]
theorem lam_Neq (V : WeilDeligneRep₂ x.k x.P ℂ 3) : (weilDeligneExtSquare V).N = -V.Nᵀ := by
  show R3 * (N2 V * ExtSquareInclusion) = _
  rw [N2, kronecker_sum_mul_extSquareInclusion _ (tr0 V), ← Matrix.mul_assoc, R3_mul_extSquareInclusion, Matrix.one_mul]
theorem nrm_inv (j : ℕ) (w : x.W) : nrm x.k x.P (-((j : ℂ) / 2)) ((w⁻¹ : x.W) : G) =
    ((GaloisComparison.qq x.k x.P : ℂ) ^ deg x.k x.P w) ^ j * nrm x.k x.P (-((j : ℂ) / 2)) w := by
  have n1 : nrm x.k x.P (-((j : ℂ) / 2)) ((w⁻¹ : x.W) : G) * nrm x.k x.P (-((j : ℂ) / 2)) w = 1 :=
    ((weilNormHom weil x (-((j : ℂ) / 2))).map_mul w⁻¹ w).symm.trans (by simp)
  have n2 : nrm x.k x.P (-((j : ℂ) / 2)) w * nrm x.k x.P (-((j : ℂ) / 2)) w = ((GaloisComparison.qq x.k x.P : ℂ) ^ deg x.k x.P w)⁻¹ ^ j := by
    rw [← Pi.mul_apply (nrm _ _ _), ← nrm_add weil, show -((j : ℂ) / 2) + -((j : ℂ) / 2) = -(j : ℂ) by ring]
    exact nrm_neg x j w
  have ν0 := nu_ne ℂ x (deg x.k x.P w)
  calc nrm x.k x.P (-((j : ℂ) / 2)) ((w⁻¹ : x.W) : G)
      = nrm x.k x.P (-((j : ℂ) / 2)) ((w⁻¹ : x.W) : G) * (nrm x.k x.P (-((j : ℂ) / 2)) w * nrm x.k x.P (-((j : ℂ) / 2)) w *
          ((GaloisComparison.qq x.k x.P : ℂ) ^ deg x.k x.P w) ^ j) := by
        rw [n2, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ ν0), mul_one]
    _ = (nrm x.k x.P (-((j : ℂ) / 2)) ((w⁻¹ : x.W) : G) * nrm x.k x.P (-((j : ℂ) / 2)) w) * nrm x.k x.P (-((j : ℂ) / 2)) w *
          ((GaloisComparison.qq x.k x.P : ℂ) ^ deg x.k x.P w) ^ j := by ring
    _ = _ := by rw [n1]; ring
theorem Z_lam (V : WeilDeligneRep₂ x.k x.P ℂ 3) (t) (w : x.W) :
    Z x (weilDeligneExtSquare V).par t w = (V.ρ w).det * Z x V.par t ((w⁻¹ : x.W) : G) := by
  rw [Z_par _ le_rfl, Z_par V le_rfl, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j < 3 := mem_range.1 hj
  have ν0 := nu_ne ℂ x (deg x.k x.P w)
  have m1 : V.ρ w * V.ρ w⁻¹ = 1 := by rw [← map_mul]; simp
  have m2 : V.ρ w⁻¹ * V.ρ w = 1 := by rw [← map_mul]; simp
  have ad : (V.ρ w).adjugate = (V.ρ w).det • V.ρ w⁻¹ := by
    calc (V.ρ w).adjugate = (V.ρ w).adjugate * (V.ρ w * V.ρ w⁻¹) := by rw [m1, mul_one]
      _ = _ := by rw [← mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have dr := dual_rel ν0 m1 m2 (rel V w)
  rw [prim_eq, prim_eq, lam_rho, lam_Neq, ad, Matrix.transpose_smul, L_smul, primitiveTrace_smul₂ dr ν0,
    primitiveTrace_contragredient ν0 m1 m2 (N_pow V) (rel V w) hj', nrm_inv]
  ring
theorem primitiveTrace_symSquare_add_extSquare (V : WeilDeligneRep₂ x.k x.P ℂ 3) (g : x.W) (j : ℕ) :
    pr (L ((weilDeligneSymSquare V).ρ g)) (L (weilDeligneSymSquare V).N) j + pr (L ((weilDeligneExtSquare V).ρ g)) (L (weilDeligneExtSquare V).N) j =
      pr (L ((V.tensor₃ V).ρ g)) (L (V.tensor₃ V).N) j := by
  let f : ((Fin 6 → ℂ) × (Fin 3 → ℂ)) →ₗ[ℂ] (I3 → ℂ) := SymSquareInclusion.mulVecLin.coprod ExtSquareInclusion.mulVecLin
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 ?_
    rintro ⟨u, a⟩ h0
    have h0' : SymSquareInclusion *ᵥ u + ExtSquareInclusion *ᵥ a = 0 := h0
    have sy : ∀ i j, (SymSquareInclusion *ᵥ u) (j, i) = (SymSquareInclusion *ᵥ u) (i, j) := fun i j => by
      simp only [Matrix.mulVec, dotProduct]
      exact sum_congr rfl fun c _ => by rw [symmetric_Pm i j c]
    have an : ∀ i j, (ExtSquareInclusion *ᵥ a) (j, i) = -(ExtSquareInclusion *ᵥ a) (i, j) := fun i j => by
      simp only [Matrix.mulVec, dotProduct]
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun c _ => by rw [antisymmetric_Qm i j c, neg_mul]
    have b1 : ∀ i j, (SymSquareInclusion *ᵥ u) (i, j) + (ExtSquareInclusion *ᵥ a) (i, j) = 0 := fun i j => congrFun h0' (i, j)
    have y0 : SymSquareInclusion *ᵥ u = 0 := funext fun ⟨i, j⟩ => by
      have c1 := b1 i j
      have c2 := b1 j i
      rw [sy, an] at c2
      show (SymSquareInclusion *ᵥ u) (i, j) = 0
      linear_combination (c1 + c2) / 2
    have z0 : ExtSquareInclusion *ᵥ a = 0 := by simpa [y0] using h0'
    have u0 : u = 0 := by
      have := congrArg (R6 *ᵥ ·) y0
      simpa [Matrix.mulVec_mulVec, R6_mul_symSquareInclusion] using this
    have a0 : a = 0 := by
      have := congrArg (R3 *ᵥ ·) z0
      simpa [Matrix.mulVec_mulVec, R3_mul_extSquareInclusion] using this
    rw [u0, a0]; rfl
  let e1 := LinearMap.linearEquivOfInjective f hf (by simp [Module.finrank_prod])
  let e := e1.trans (LinearEquiv.funCongrLeft ℂ ℂ (finProdFinEquiv (m := 3) (n := 3)).symm)
  have he : ∀ v, e v = (SymSquareInclusion *ᵥ v.1 + ExtSquareInclusion *ᵥ v.2) ∘ finProdFinEquiv.symm := fun v => rfl
  have hT : ∀ (T : Matrix I3 I3 ℂ) (Y6 : Mat 6 ℂ) (Y3 : Mat 3 ℂ), T * SymSquareInclusion = SymSquareInclusion * Y6 → T * ExtSquareInclusion = ExtSquareInclusion * Y3 →
      ∀ v, e ((L Y6).prodMap (L Y3) v) = L (Matrix.reindex finProdFinEquiv finProdFinEquiv T) (e v) := fun T Y6 Y3 a b v => by
    rw [he, he]
    obtain ⟨u, c⟩ := v
    show (SymSquareInclusion *ᵥ (Y6 *ᵥ u) + ExtSquareInclusion *ᵥ (Y3 *ᵥ c)) ∘ finProdFinEquiv.symm =
      (Matrix.reindex finProdFinEquiv finProdFinEquiv T) *ᵥ ((SymSquareInclusion *ᵥ u + ExtSquareInclusion *ᵥ c) ∘ finProdFinEquiv.symm)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← a, ← b, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_add, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
    refine congrArg (· ∘ finProdFinEquiv.symm) (congrArg (T *ᵥ ·) ?_)
    funext p
    simp [Function.comp_def]
  have r := (primitiveTrace_prodMap (nu_ne ℂ x _) (rel (weilDeligneSymSquare V) g) (rel (weilDeligneExtSquare V) g) j).symm
  rw [r]
  refine primitiveTrace_eq_of_equiv e (ν := _) ?_ (nu_ne ℂ x (deg x.k x.P g)) (hT _ _ _ (sym_G V g) (lam_G V g)) (hT _ _ _ (sym_N V) (lam_N V)) j
  change (L ((weilDeligneSymSquare V).ρ g) * L (weilDeligneSymSquare V).N).prodMap (L ((weilDeligneExtSquare V).ρ g) * L (weilDeligneExtSquare V).N) = _
  rw [rel, rel]; rfl
theorem par_split (V : WeilDeligneRep₂ x.k x.P ℂ 3) : (weilDeligneSymSquare V).par + (weilDeligneExtSquare V).par = tenP (l := locOf x) V.par V.par := by
  rw [← parTen x 3 3 V V (V.tensor₃ V) (fun _ => rfl) rfl]
  refine Z_inj weil x ?_
  funext t g
  rw [map_add, Pi.add_apply, Pi.add_apply, Z_par (V.tensor₃ V) le_rfl, Z_par (weilDeligneSymSquare V) (M := 3 * 3) (by omega),
    Z_par (weilDeligneExtSquare V) (M := 3 * 3) (by omega), ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← add_mul, ← add_mul]
  congr 2
  by_cases hg : g ∈ x.W
  · lift g to x.W using hg
    rw [prim_eq, prim_eq, prim_eq]
    exact primitiveTrace_symSquare_add_extSquare V g j
  · simp [WeilDeligneRep₂.prim, subgroupExtendByZero_of_not_mem _ hg]
theorem sym2 (φ ωp ψ : Par x) (hd : parameterDim φ = 3)
    (d : ∀ σ : x.W →* Mat 3 ℂ, Smooth σ → ch σ = chP x φ → ∀ t (w : x.W), Z x ωp t w = (σ w).det)
    (h : ψ + tenP (dualP φ) ωp = tenP φ φ) :
    ∃ (V : WeilDeligneRep₂ x.k x.P ℂ 3) (U : WeilDeligneRep₂ x.k x.P ℂ 6) (P : Matrix (Fin 3 × Fin 3) (Fin 6) ℂ),
      V.IsFrobeniusSemisimple ∧ V.par = φ ∧ U.par = ψ ∧ Function.Injective P.mulVec ∧ (∀ i j c, P (i, j) c = P (j, i) c) ∧
      (∀ w, (V.ρ w ⊗ₖ V.ρ w) * P = P * U.ρ w) ∧ (V.N ⊗ₖ (1 : Mat 3 ℂ) + (1 : Mat 3 ℂ) ⊗ₖ V.N) * P = P * U.N := by
  obtain ⟨V, f, p⟩ : ∃ V : WeilDeligneRep₂ x.k x.P ℂ 3, V.IsFrobeniusSemisimple ∧ V.par = φ := by
    have := par_surj x φ
    rwa [hd] at this
  have e1 : (weilDeligneExtSquare V).par = tenP (dualP φ) ωp := TotallyRealAndCMFunctoriality.parameter_ext_of_forall_eq fun t w => by
    rw [z_tenP weil, Z_dual weil, Z_lam, d V.ρ V.smooth (p ▸ (character_par V).symm) t w, p, mul_comm]
    rfl
  have e2 := par_split V
  rw [p, e1] at e2
  refine ⟨V, weilDeligneSymSquare V, SymSquareInclusion, f, p, add_right_cancel (e2.trans h.symm), fun u v e => ?_, fun i j c => (symmetric_Pm i j c).symm,
    sym_G V, sym_N V⟩
  have := congrArg (R6 *ᵥ ·) e
  simpa [Matrix.mulVec_mulVec, R6_mul_symSquareInclusion] using this
end CyclicBaseChange.A.SymmSquareLocalExactness
end
end
