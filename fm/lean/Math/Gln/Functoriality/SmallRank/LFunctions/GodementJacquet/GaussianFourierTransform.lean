import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.VanishingMoments
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.MeasureLemmas
section
open Matrix MvPolynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.E1
open LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.Z
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
def rv2 (p : Pos n) : Pos n := (p.1.rev, p.2.rev)
@[simp] theorem reversePosition_reversePosition (p : Pos n) : rv2 (rv2 p) = p := by simp [rv2]
theorem reversePosition_injective : Function.Injective (rv2 : Pos n → _) := Function.Involutive.injective reversePosition_reversePosition
structure FourierOperatorData (ι : Type) where
  σ : ι → ι
  inv : ∀ i, σ (σ i) = i
  c0 : ℂ
  c : ℂ
variable (d : FourierOperatorData ι)
def DF (v : ι × Pos n) : Module.End ℂ (PP ι n) := d.c • DD v.1 (d.σ v.1) d.c0 (rv2 v.2)
theorem DD_mul_comm_of_index_eq (i i' j j' : ι) (c : ℂ) (p q : Pos n) (e : (j' = i) = (i' = j)) :
    DD i i' c p * DD j j' c q = DD j j' c q * DD i i' c p := by
  refine LinearMap.ext fun P => ?_
  simp only [Module.End.mul_apply, DD_apply, map_sub, Derivation.map_smul, Derivation.leibniz, smul_eq_mul,
    pderiv_pderiv_comm₃ (i, p) (j, q), pderiv_X, Pi.single_apply, Prod.mk.injEq, smul_eq_C_mul,
    eq_comm (a := p) (b := q), pderiv_C, e]
  ring
theorem DF_comm (v w : ι × Pos n) : DF d v * DF d w = DF d w * DF d v := by
  obtain ⟨i, p⟩ := v
  obtain ⟨j, q⟩ := w
  have e : (d.σ j = i) = (d.σ i = j) := propext ⟨fun h => by rw [← h, d.inv], fun h => by rw [← h, d.inv]⟩
  rw [DF, DF, smul_mul_smul_comm, smul_mul_smul_comm, DD_mul_comm_of_index_eq _ _ _ _ _ _ _ e]
def FF : PP ι n →ₗ[ℂ] PP ι n :=
  LinearMap.applyₗ (1 : PP ι n) ∘ₗ (ex_phi (DF (n := n) d) (DF_comm d)).choose.toLinearMap
theorem FF_map_C (a : ℂ) : FF d (C a : PP ι n) = C a := by
  simp [FF, ← algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
theorem FF_mul_X (P : PP ι n) (v) : FF d (P * X v) = DF d v (FF d P) := by
  rw [← (ex_phi (DF (n := n) d) (DF_comm d)).choose_spec v]
  simp [FF, mul_comm P]
def Sh (i : ι) (M : (ι → ℕ) → ℂ) (m : ι → ℕ) : ℂ := M (m + Pi.single i 1)
theorem ell_X (M : Pos n → (ι → ℕ) → ℂ) (i p) (P : PP ι n) :
    ell M (P * X (i, p)) = ell (Function.update M p (Sh i (M p))) P := by
  induction P using MvPolynomial.induction_on' with
  | add p q a b => simp only [add_mul, map_add, a, b]
  | monomial m a =>
    rw [X, monomial_mul, mul_one, ell_mon, ell_mon]
    congr 1
    refine Finset.prod_congr rfl fun q _ => ?_
    by_cases e : q = p
    · subst e; rw [Function.update_self, Sh]; congr 1; ext j
      simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
    · rw [Function.update_of_ne e]; congr 1; ext j
      simp [Finsupp.single_apply, Ne.symm e]
theorem ell_smul (M : Pos n → (ι → ℕ) → ℂ) (p) (c : ℂ) (N) (P : PP ι n) :
    ell (Function.update M p (c • N)) P = c * ell (Function.update M p N) P := ell_ext (fun m => by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p), ← Finset.mul_prod_erase _ _ (Finset.mem_univ p), ← mul_assoc]
  congr 1
  · simp
  · exact Finset.prod_congr rfl fun q hq => by simp [Finset.ne_of_mem_erase hq]) P
structure Cl (R : ((ι → ℕ) → ℂ) → ((ι → ℕ) → ℂ) → Prop) : Prop where
  zero : ∀ M M', R M M' → M 0 = M' 0
  step : ∀ M M' i, R M M' → R (Sh i M) (d.c • MomentShiftOperator i (d.σ i) d.c0 M')
theorem ell_polynomialFourierTransform {R} (h : Cl d R) (P : PP ι n) (M M' : Pos n → (ι → ℕ) → ℂ) (hM : ∀ p, R (M p) (M' (rv2 p))) :
    ell M' (FF d P) = ell M P := by
  induction P using MvPolynomial.induction_on generalizing M M' with
  | C a =>
    rw [FF_map_C, C_apply, ell_mon, ell_mon]
    congr 1
    exact (Fintype.prod_equiv (Function.Involutive.toPerm rv2 reversePosition_reversePosition) _ _ fun p => h.zero _ _ (hM p)).symm
  | add p q a b => simp only [map_add, a _ _ hM, b _ _ hM]
  | mul_X P v ih =>
    obtain ⟨i, p⟩ := v
    rw [FF_mul_X, ell_X, DF, LinearMap.smul_apply, map_smul, ell_DD_eq_momentShift, smul_eq_mul, ← ell_smul]
    refine ih _ _ fun q => ?_
    by_cases e : q = p
    · subst e; simpa using h.step _ _ i (hM q)
    · simpa [e, reversePosition_injective.ne e] using hM q
theorem FF_RS_eq_RS_FF (A B A' B' : ι → Matrix (Fin n) (Fin n) ℂ) (h1 : ∀ i, (A' i)ᵀ * A' (d.σ i) = 1)
    (h2 : ∀ i, B' (d.σ i) * (B' i)ᵀ = 1) (h3 : ∀ i, A i * ((A' i).submatrix Fin.rev Fin.rev)ᵀ = 1)
    (h4 : ∀ i, ((B' i).submatrix Fin.rev Fin.rev)ᵀ * B i = 1) (P : PP ι n) :
    FF d (RS A B P) = RS A' B' (FF d P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [← algebraMap_eq, AlgHom.commutes]; rw [algebraMap_eq, FF_map_C, ← algebraMap_eq, AlgHom.commutes]
  | add p q a b => simp only [map_add, a, b]
  | mul_X P v ih =>
    obtain ⟨i, a, b⟩ := v
    have k (c e) := DFunLike.congr_fun (DD_mul_RS A' B' i (d.σ i) d.c0 (h1 i) (h2 i) (Fin.rev c) (Fin.rev e)) (FF d P)
    simp only [Module.End.mul_apply, AlgHom.toLinearMap_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
      map_smul] at k
    have e : RS A B (X (i, a, b)) = ∑ c, ∑ e, (A i a c * B i e b) • X (i, c, e) := by simp [RS]
    rw [map_mul, e, FF_mul_X]
    simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, FF_mul_X, ih, DF, rv2, LinearMap.smul_apply, k,
      Finset.smul_sum, smul_smul]
    have a1 (k) : ∑ c, A i a c * A' i k c.rev = if k = a.rev then 1 else 0 := by
      have := congrFun (congrFun (h3 i) a) k.rev
      rw [one_apply] at this
      rw [← if_congr (show a = k.rev ↔ k = a.rev from ⟨fun h => by simp [h], fun h => by simp [h]⟩) rfl rfl]
      simpa [mul_apply] using this
    have a2 (l) : ∑ e, B i e b * B' i e.rev l = if l = b.rev then 1 else 0 := by
      have := congrFun (congrFun (h4 i) l.rev) b
      simpa [mul_apply, one_apply, mul_comm, Fin.rev_eq_iff] using this
    calc _ = ∑ k, ∑ l, (d.c * ((∑ c, A i a c * A' i k c.rev) * ∑ e, B i e b * B' i e.rev l)) •
          RS A' B' (DD i (d.σ i) d.c0 (k, l) (FF d P)) := by
          simp only [Finset.sum_mul_sum]
          simp only [Finset.mul_sum, Finset.sum_smul]
          rw [Finset.sum_congr rfl fun c _ => Finset.sum_comm, Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_congr rfl fun c _ => Finset.sum_comm, Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
          congr 1; ring
      _ = _ := by simp [a1, a2, ite_and]
open scoped Real
def pR (δ x : ℂ) (j : ℕ) : ℂ := ∏ r ∈ Finset.range j, (x + δ * r) / (δ * π)
theorem pR_succ_eq_mul (δ x : ℂ) (j) : pR δ x (j + 1) = pR δ x j * ((x + δ * j) / (δ * π)) := Finset.prod_range_succ _ _
theorem pR_succ_eq_mul_shift (δ x : ℂ) (j) : pR δ x (j + 1) = x / (δ * π) * pR δ (x + δ) j := by
  rw [pR, Finset.prod_range_succ', mul_comm]; simp [pR, mul_add, add_assoc, add_comm δ]
theorem pi0 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
def RealMoment (e : ℕ) (v : ℂ) (m : Unit → ℕ) : ℂ := if Even (m () + e) then pR 2 (v + 1 + (e % 2 : ℕ)) (m () / 2) else 0
def dR (c : ℂ) : FourierOperatorData Unit := ⟨id, fun _ => rfl, 2 * π, c / (2 * π)⟩
theorem clR {c : ℂ} (hc : c ^ 2 = -1) :
    Cl (dR c) fun M M' => ∃ (a : ℂ) (e : ℕ) (v : ℂ), M = a • RealMoment e v ∧ M' = (a * c ^ (e % 2)) • RealMoment e (-v - 1) := by
  have p := pi0
  constructor
  · rintro _ _ ⟨a, e, v, rfl, rfl⟩
    rcases Nat.even_or_odd' e with ⟨k, rfl | rfl⟩ <;> simp [RealMoment, pR, Nat.even_add_one]
  · rintro _ _ i ⟨a, e, v, rfl, rfl⟩
    rcases Nat.even_or_odd' e with ⟨k, rfl | rfl⟩
    · refine ⟨a * ((v + 1) / (2 * π)), 1, v + 1, funext fun m => ?_, funext fun m => ?_⟩ <;>
      simp only [Sh, MomentShiftOperator, RealMoment, dR, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, smul_eq_mul, id] <;>
      rcases Nat.even_or_odd' (m ()) with ⟨j, h | h⟩ <;> rw [h]
      · simp [parity_simps]
      · rw [show (2 * j + 1 + 1) / 2 = j + 1 by omega, show (2 * j + 1) / 2 = j by omega, pR_succ_eq_mul_shift]
        simp [parity_simps]; ring_nf
      · rcases j with _ | j
        · simp [parity_simps]
        · rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]; simp [parity_simps]
      · rw [show (2 * j + 1 + 1) / 2 = j + 1 by omega, show (2 * j + 1) / 2 = j by omega, pR_succ_eq_mul,
          show 2 * j + 1 - 1 = 2 * j by omega, show 2 * j / 2 = j by omega]
        simp [parity_simps]
        field_simp; ring
    · refine ⟨a, 0, v + 1, funext fun m => ?_, funext fun m => ?_⟩ <;>
      simp only [Sh, MomentShiftOperator, RealMoment, dR, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, smul_eq_mul, id] <;>
      rcases Nat.even_or_odd' (m ()) with ⟨j, h | h⟩ <;> rw [h]
      · rw [show (2 * j + 1) / 2 = j by omega, show 2 * j / 2 = j by omega]
        simp [parity_simps]
      · simp [parity_simps]
      · rcases j with _ | j
        · simp [parity_simps, pR]; field_simp; simp [hc]
        · rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, show (2 * (j + 1) + 1) / 2 = j + 1 by omega,
            show (2 * j + 1) / 2 = j by omega, show 2 * (j + 1) / 2 = j + 1 by omega, pR_succ_eq_mul, pR_succ_eq_mul_shift]
          simp [parity_simps]
          rw [show -1 + -v + 2 = -v + 1 by ring]; field_simp; rw [hc]; ring
      · simp [parity_simps]
def ComplexMoment (k : ℤ) (v : ℂ) (m : Bool → ℕ) : ℂ :=
  if (m true : ℤ) - m false + k = 0 then pR 1 (v + (k.natAbs : ℂ) / 2 + 1) (min (m true) (m false)) else 0
def dC (c : ℂ) : FourierOperatorData Bool := ⟨not, Bool.not_not, π, c / π⟩
def fl (M : (Bool → ℕ) → ℂ) (m : Bool → ℕ) : ℂ := M fun b => m (!b)
theorem NC_eq_fl_NC_neg (k v) : ComplexMoment k v = fl (ComplexMoment (-k) v) := funext fun m => by
  simp only [ComplexMoment, fl, Bool.not_true, Bool.not_false, Int.natAbs_neg, min_comm]
  exact if_congr (by omega) rfl rfl
theorem complexMoment_recursion {c : ℂ} (hc : c ^ 2 = -1) (k : ℤ) (v : ℂ) : ∃ a : ℂ, Sh true (ComplexMoment k v) = a • ComplexMoment (k + 1) (v + 1 / 2) ∧
    (c / π * c ^ k.natAbs) • MomentShiftOperator true false π (ComplexMoment (-k) (-v - 1)) =
      (a * c ^ (k + 1).natAbs) • ComplexMoment (-(k + 1)) (-(v + 1 / 2) - 1) := by
  have p := pi0
  obtain ⟨k, rfl | rfl⟩ : ∃ j : ℕ, k = j ∨ k = -(j + 1) := ⟨if 0 ≤ k then k.toNat else (-k - 1).toNat, by split_ifs <;> omega⟩
  · refine ⟨(v + k / 2 + 1) / π, funext fun m => ?_, funext fun m => ?_⟩ <;>
    simp only [Sh, MomentShiftOperator, ComplexMoment, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, smul_eq_mul,
      Pi.single_eq_of_ne Bool.false_ne_true, Pi.single_eq_of_ne Bool.false_ne_true.symm, add_zero, tsub_zero, Int.natAbs_neg,
      show ((k : ℤ) + 1).natAbs = k + 1 by omega, Int.natAbs_natCast] <;> generalize m true = a <;> generalize m false = b
    · by_cases h : b = a + 1 + k
      · rw [if_pos (by omega), if_pos (by omega), show min (a + 1) b = a + 1 by omega, show min a b = a by omega, pR_succ_eq_mul_shift]
        push_cast; ring_nf
      · rw [if_neg (by omega), if_neg (by omega), mul_zero]
    · by_cases h : a = b + 1 + k
      · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), show min (a - 1) b = b by omega,
          show min a (b + 1) = b + 1 by omega, show min a b = b by omega, pR_succ_eq_mul, h]
        push_cast
        rw [show -(v + 1 / 2) - 1 + (k + 1) / 2 + 1 = -v - 1 + k / 2 + 1 by ring]; field_simp; ring
      · rw [if_neg (show ¬ ((a : ℤ) - (b + 1 : ℕ) + -k = 0) by omega), if_neg (show ¬ ((a : ℤ) - b + -(k + 1) = 0) by omega)]
        rcases a with _ | a
        · simp
        · rw [if_neg (by omega)]; simp
  · refine ⟨1, funext fun m => ?_, funext fun m => ?_⟩ <;>
    simp only [Sh, MomentShiftOperator, ComplexMoment, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, smul_eq_mul,
      Pi.single_eq_of_ne Bool.false_ne_true, Pi.single_eq_of_ne Bool.false_ne_true.symm, add_zero, tsub_zero, Int.natAbs_neg,
      show (-((k : ℤ) + 1) + 1).natAbs = k by omega, show ((k : ℤ) + 1).natAbs = k + 1 by omega] <;>
      generalize m true = a <;> generalize m false = b
    · by_cases h : a = b + k
      · rw [if_pos (by omega), if_pos (by omega), show min (a + 1) b = b by omega, show min a b = b by omega]
        push_cast; ring_nf
      · rw [if_neg (by omega), if_neg (by omega), mul_zero]
    · by_cases h : b = a + k
      · rw [if_pos (show (a : ℤ) - (b + 1 : ℕ) + - -(k + 1) = 0 by omega), if_pos (show (a : ℤ) - b + -(-(k + 1) + 1) = 0 by omega),
          show min a (b + 1) = a by omega, show min a b = a by omega]
        rcases a with _ | a
        · simp [pR]; field_simp; rw [pow_succ]; linear_combination (-c ^ k) * hc
        · rw [if_pos (by omega), show min (a + 1 - 1) b = a by omega, pR_succ_eq_mul, pR_succ_eq_mul_shift]
          push_cast
          rw [show -(v + 1 / 2) - 1 + k / 2 + 1 + 1 = -v - 1 + (k + 1) / 2 + 1 by ring]
          generalize pR 1 (-v - 1 + (k + 1) / 2 + 1) a = z
          field_simp
          rw [pow_succ]; linear_combination (c ^ k * z * (2 * v + 1 - k)) * hc
      · rw [if_neg (show ¬ ((a : ℤ) - (b + 1 : ℕ) + - -(k + 1) = 0) by omega),
          if_neg (show ¬ ((a : ℤ) - b + -(-(k + 1) + 1) = 0) by omega)]
        rcases a with _ | a
        · simp
        · rw [if_neg (by omega)]; simp
theorem clC {c : ℂ} (hc : c ^ 2 = -1) :
    Cl (dC c) fun M M' => ∃ (a : ℂ) (k : ℤ) (v : ℂ), M = a • ComplexMoment k v ∧ M' = (a * c ^ k.natAbs) • ComplexMoment (-k) (-v - 1) := by
  constructor
  · rintro _ _ ⟨a, k, v, rfl, rfl⟩
    by_cases h : k = 0 <;> simp [ComplexMoment, pR, h]
  · rintro _ _ i ⟨a, k, v, rfl, rfl⟩
    cases i
    · obtain ⟨b, h1, h2⟩ := complexMoment_recursion hc (-k) v
      refine ⟨a * b, -(-k + 1), v + 1 / 2, funext fun m => ?_, funext fun m => ?_⟩
      · have := congrFun h1 fun b => m (!b)
        rw [NC_eq_fl_NC_neg k, NC_eq_fl_NC_neg (-(-k + 1)), neg_neg]
        simp only [Sh, fl, Pi.smul_apply, smul_eq_mul, mul_assoc] at this ⊢
        rw [← this]; congr 2; ext b; cases b <;> simp
      · have := congrFun h2 fun b => m (!b)
        rw [NC_eq_fl_NC_neg (-k), NC_eq_fl_NC_neg (- -(-k + 1)), neg_neg (-(-k + 1)), Int.natAbs_neg (-k + 1)]
        simp only [MomentShiftOperator, dC, fl, Pi.smul_apply, smul_eq_mul, Int.natAbs_neg, Bool.not_false, Bool.not_true] at this ⊢
        rw [show (fun b => (m - Pi.single false 1 : Bool → ℕ) (!b)) = (fun b => m (!b)) - Pi.single true 1 by
            ext b; cases b <;> simp, show (fun b => (m + Pi.single true 1 : Bool → ℕ) (!b)) = (fun b => m (!b)) + Pi.single false 1 by
            ext b; cases b <;> simp]
        linear_combination a * this
    · obtain ⟨b, h1, h2⟩ := complexMoment_recursion hc k v
      refine ⟨a * b, k + 1, v + 1 / 2, funext fun m => ?_, funext fun m => ?_⟩
      · have := congrFun h1 m
        simp only [Sh, Pi.smul_apply, smul_eq_mul, mul_assoc] at this ⊢
        rw [this]
      · have := congrFun h2 m
        simp only [MomentShiftOperator, dC, Pi.smul_apply, smul_eq_mul, Bool.not_true] at this ⊢
        linear_combination a * this
end RankinSelbergTheory.E1
end
end
section
open Matrix MvPolynomial MeasureTheory Complex
open scoped Real NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.E1
open LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.Z
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
def br (x y : Mt 𝕜 n) : ℝ := RCLike.re (∑ p : Pos n, x p.1 p.2 * y p.1.rev p.2.rev)
def ep (x y : Mt 𝕜 n) : ℂ := cexp (2 * π * I * br x y)
structure Tau (τ : ι → 𝕜 →+* ℂ) (d : FourierOperatorData ι) (a : ℂ) : Prop where
  nm : ∀ i t, ‖τ i t‖ = ‖t‖
  re : ∀ t, (RCLike.re t : ℝ) = a * ∑ i, τ i t
  st : ∀ i t, τ (d.σ i) t = τ i (star t)
  rl : ∀ i (r : ℝ), τ i (r : 𝕜) = r
  sep : ∀ f : ι → ℂ, (∀ h, ∑ i, τ i h * f i = 0) → ∀ i, f i = 0
  c0 : d.c0 = 2 * π * a
  c : d.c * (2 * π * I * a) = 1
theorem tauR : Tau τR (dR (-I)) 1 where
  nm := τR_norm
  re t := by simp [τR]
  st i t := rfl
  rl i r := rfl
  sep f h i := by simpa using h 1
  c0 := by simp [dR]
  c := by have := pi0; simp only [dR]; field_simp; simp
theorem tauC : Tau τC (dC (-I)) (1 / 2) where
  nm := τC_norm
  re t := by simp [τC, add_conj]
  st i t := by cases i <;> simp [τC, dC]
  rl i r := by cases i <;> simp [τC]
  sep f h i := by
    have a := h 1
    have b := h I
    simp [τC] at a b
    cases i
    · linear_combination a / 2 + I * b / 2 - (f true - f false) / 2 * I_mul_I
    · linear_combination a / 2 - I * b / 2 + (f true - f false) / 2 * I_mul_I
  c0 := by simp only [dC]; ring
  c := by have := pi0; simp only [dC]; field_simp; simp
variable {τ : ι → 𝕜 →+* ℂ} {d : FourierOperatorData ι} {a : ℂ}
def E (p : Pos n) (h : 𝕜) : Mt 𝕜 n := Pi.single p.1 (Pi.single p.2 h)
theorem E_ap (p q : Pos n) (h : 𝕜) : E p h q.1 q.2 = if q = p then h else 0 := by
  simp only [E, Pi.single_apply, ite_apply, Prod.ext_iff, ite_and]; rfl
theorem ev_der (T : Tau τ d a) (y : Mt 𝕜 n) (p h) (Q : PP ι n) : HasDerivAt (fun t : ℝ => ev τ (y + t • E p h) Q)
    (∑ i, τ i h * ev τ y (pderiv (i, p) Q)) 0 := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa [ev] using hasDerivAt_const (0 : ℝ) a
  | add p q a b => simp only [map_add, mul_add, Finset.sum_add_distrib]; exact a.add b
  | mul_X Q v ih =>
    obtain ⟨j, q⟩ := v
    have e (t : ℝ) : ev τ (y + t • E p h) (X (j, q)) = τ j (y q.1 q.2) + t * τ j (if q = p then h else 0) := by
      simp only [ev, aeval_X, Pi.add_apply, Pi.smul_apply, E_ap, RCLike.real_smul_eq_coe_mul, map_add, map_mul, T.rl]
    have := ih.mul (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (τ j (if q = p then h else 0))).const_add (τ j (y q.1 q.2)))
    simp only [map_mul, e]
    refine HasDerivAt.congr_deriv this ?_
    by_cases z : q = p
    · subst z
      simp [ev, pderiv_X, Pi.single_apply, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_comm, mul_left_comm,
          add_comm, Finset.mul_sum, apply_ite]
    · simp [ev, pderiv_X, Pi.single_apply, z, Finset.sum_mul, mul_comm, mul_left_comm, Finset.mul_sum]
theorem hasDerivAt_gs_add_smul (T : Tau τ d a) (y : Mt 𝕜 n) (p h) : HasDerivAt (fun t : ℝ => gs π (y + t • E p h))
    (-(d.c0 * ∑ i, τ i h * τ (d.σ i) (y p.1 p.2)) * gs π y) 0 := by
  let Q : PP ι n := ∑ q : Pos n, ∑ j, X (j, q) * X (d.σ j, q)
  have e (x : Mt 𝕜 n) : gs π x = cexp (-π * a * ev τ x Q) := by
    rw [gs, qq, mul_assoc]; congr 2
    simp only [Q, map_sum, map_mul, ev, aeval_X, T.st]
    simp only [← map_mul, Finset.mul_sum (s := (Finset.univ : Finset (Pos n))), ← T.re, ofReal_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [RCLike.star_def, RCLike.mul_conj]; norm_cast
  have e2 (i) : ev τ y (pderiv (i, p) Q) = 2 * τ (d.σ i) (y p.1 p.2) := by
    have s (j) : (d.σ j = i) = (j = d.σ i) := propext ⟨fun h => by rw [← h, d.inv], fun h => by rw [h, d.inv]⟩
    simp only [Q, map_sum, Derivation.leibniz, pderiv_X, Pi.single_apply, Prod.mk.injEq, s, smul_eq_mul, map_add, map_mul,
      apply_ite (ev τ y), map_one, map_zero, Finset.sum_add_distrib, ite_and, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp [ev, two_mul]
  simp only [e]
  refine HasDerivAt.congr_deriv ((ev_der T y p h Q).const_mul (-π * a)).cexp ?_
  simp only [e2, T.c0, zero_smul, add_zero, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem integrable_gs (μ : Measure (Mt 𝕜 n)) [μ.IsAddHaarMeasure] {δ : ℝ} (hδ : 0 < δ) : Integrable (gs δ) μ := by
  let lam : Measure 𝕜 := Measure.addHaar
  let v : Measure (Mt 𝕜 n) := Measure.pi fun _ => Measure.pi fun _ => lam
  have : v.IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  rw [Measure.isAddLeftInvariant_eq_smul μ v]
  refine Integrable.smul_measure_nnreal ?_
  rw [_root_.funext (gs_eq_prod_exp δ)]
  simp only [Fintype.prod_prod_type]
  exact Integrable.fintype_prod (f := fun (_ : Fin n) (r : Fin n → 𝕜) => ∏ b, cexp (-δ * (‖r b‖ : ℂ) ^ 2)) fun _ =>
    Integrable.fintype_prod (f := fun (_ : Fin n) (t : 𝕜) => cexp (-δ * (‖t‖ : ℂ) ^ 2)) fun _ => gauss_int lam hδ
theorem integrable_mul_gaussian_of_growth (μ : Measure (Mt 𝕜 n)) [μ.IsAddHaarMeasure] {f : Mt 𝕜 n → ℂ} (m : Measurable f) (h : IsSubexponentialIn qq f) :
    Integrable (fun x => f x * gs π x) μ := by
  obtain ⟨C, hC⟩ := h.bd
  exact ((integrable_gs μ one_pos).norm.const_mul C).mono' (m.mul (gs_cont _).measurable).aestronglyMeasurable
    (.of_forall fun x => hC x x rfl)
theorem norm_fourierKernel₂ (x y : Mt 𝕜 n) : ‖ep x y‖ = 1 := by rw [ep, norm_exp]; simp
theorem continuous_fourierKernel₂ (y : Mt 𝕜 n) : Continuous fun x => ep x y := by unfold ep br; fun_prop
theorem integrable_polynomial_mul_gaussian (hτ : ∀ i t, ‖τ i t‖ = ‖t‖) (μ : Measure (Mt 𝕜 n)) [μ.IsAddHaarMeasure] (P : PP ι n) :
    Integrable (fun x => ev τ x P * gs π x) μ := integrable_mul_gaussian_of_growth μ (continuous_ev_and_SG hτ P).1.measurable (continuous_ev_and_SG hτ P).2
theorem integrable_polynomial_mul_gaussian_mul_fourierKernel (hτ : ∀ i t, ‖τ i t‖ = ‖t‖) (μ : Measure (Mt 𝕜 n)) [μ.IsAddHaarMeasure] (P : PP ι n) (y) :
    Integrable (fun x => ev τ x P * gs π x * ep x y) μ :=
  (integrable_polynomial_mul_gaussian hτ μ P).mul_bdd (continuous_fourierKernel₂ y).aestronglyMeasurable (.of_forall fun x => (norm_fourierKernel₂ x y).le)
theorem integral_gs_mul_ep (μ : Measure (Mt 𝕜 n)) [μ.IsAddHaarMeasure] (y) : ∫ x, gs π x * ep x y ∂μ = (∫ x, gs π x ∂μ) * gs π y ∧
    ∫ x, gs π x ∂μ ≠ 0 := by
  let lam : Measure 𝕜 := (measureSpaceOfInnerProductSpace (E := 𝕜)).volume
  have : lam.IsAddHaarMeasure := instIsAddHaarMeasureVolume
  let v : Measure (Mt 𝕜 n) := Measure.pi fun _ => Measure.pi fun _ => lam
  have : v.IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have k (y) : ∫ x, gs π x * ep x y ∂v = gs π y := by
    have e (x : Mt 𝕜 n) : gs π x * ep x y = ∏ a, ∏ b, cexp (-π * (‖x a b‖ : ℂ) ^ 2 + 2 * π * I *
        (inner ℝ (star (y a.rev b.rev)) (x a b) : ℝ)) := by
      simp only [gs_eq_prod_exp, ep, br, map_sum, ofReal_sum, Finset.mul_sum, Complex.exp_sum, Complex.exp_add,
        Finset.prod_mul_distrib, Fintype.prod_prod_type, Fintype.sum_prod_type]
      simp [real_inner_eq_re_inner 𝕜]
    simp only [e]
    simp only [v]
    rw [integral_fintype_prod_eq_prod fun (a : Fin n) (r : Fin n → 𝕜) => ∏ b : Fin n, cexp (-π * (‖r b‖ : ℂ) ^ 2 + 2 * π * I *
        (inner ℝ (star (y a.rev b.rev)) (r b) : ℝ)), gs_eq_prod_exp, Fintype.prod_prod_type, ← Equiv.prod_comp Fin.revPerm]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [integral_fintype_prod_eq_prod fun (b : Fin n) (r : 𝕜) => cexp (-π * (‖r‖ : ℂ) ^ 2 + 2 * π * I *
        (inner ℝ (star (y (Fin.revPerm a).rev b.rev)) r : ℝ)), ← Equiv.prod_comp Fin.revPerm]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := 𝕜) (by simpa using Real.pi_pos), div_self pi0, one_cpow,
      one_mul]
    congr 1
    have := pi0
    simp; field_simp; simp; ring
  have k0 : ∫ x, gs π x ∂v = 1 := by simpa [ep, br, gs, qq] using k 0
  rw [Measure.isAddLeftInvariant_eq_smul μ v, integral_smul_nnreal_measure, integral_smul_nnreal_measure, k, k0]
  exact ⟨by simp [NNReal.smul_def], by simpa [NNReal.smul_def] using (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ v).ne'⟩
theorem ft (T : Tau τ d a) (μ : Measure (Mt 𝕜 n)) [μ.IsAddHaarMeasure] (P : PP ι n) (y) :
    ∫ x, ev τ x P * gs π x * ep x y ∂μ = (∫ x, gs π x ∂μ) * (ev τ y (FF d P) * gs π y) := by
  induction P using MvPolynomial.induction_on generalizing y with
  | C a => simp only [FF_map_C, ev, aeval_C, mul_assoc, integral_const_mul, (integral_gs_mul_ep μ y).1]; ring
  | add p q a b => simp only [map_add, add_mul, mul_add]; rw [integral_add (integrable_polynomial_mul_gaussian_mul_fourierKernel T.nm μ _ _) (integrable_polynomial_mul_gaussian_mul_fourierKernel T.nm μ _ _), a, b]
  | mul_X P v ih =>
    obtain ⟨i, p⟩ := v
    generalize ∫ x, gs π x ∂μ = c at ih ⊢
    have := T.sep (fun i => (2 * π * I * a) * ∫ x, ev τ x (P * X (i, p)) * gs π x * ep x y ∂μ -
      c * (ev τ y (DD i (d.σ i) d.c0 (rv2 p) (FF d P)) * gs π y)) (fun h => ?_) i
    · rw [FF_mul_X, DF, LinearMap.smul_apply, map_smul, smul_eq_mul]
      linear_combination d.c * this - (∫ x, ev τ x (P * X (i, p)) * gs π x * ep x y ∂μ) * T.c
    have h1 := ((ev_der T y (rv2 p) h (FF d P)).mul (hasDerivAt_gs_add_smul T y (rv2 p) h)).const_mul c
    let L : PP ι n := ∑ i, (2 * π * I * a * τ i h) • X (i, p)
    have eL (x : Mt 𝕜 n) : ev τ x L = 2 * π * I * (RCLike.re (x p.1 p.2 * h) : ℝ) := by
      simp only [L, map_sum, map_smul, T.re, map_mul, Finset.mul_sum, ev, aeval_X, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    have eb (x : Mt 𝕜 n) (t : ℝ) : ep x (y + t • E (rv2 p) h) = ep x y * cexp (t * ev τ x L) := by
      have (q : Pos n) : E (rv2 p) h q.1.rev q.2.rev = if q = p then h else 0 :=
        (E_ap (rv2 p) (rv2 q) h).trans (if_congr reversePosition_injective.eq_iff rfl rfl)
      simp only [eL, ep, br, ← Complex.exp_add, Pi.add_apply, Pi.smul_apply, this, mul_add, Finset.sum_add_distrib, map_add,
        mul_smul_comm, ← Finset.smul_sum, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, RCLike.smul_re]
      push_cast; ring_nf
    have h2 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := (0 : ℝ)) (s := Set.univ) Filter.univ_mem
      (F := fun t x => ev τ x P * gs π x * ep x (y + t • E (rv2 p) h))
      (F' := fun t x => ev τ x (P * L) * gs π x * ep x (y + t • E (rv2 p) h))
      (.of_forall fun t => (integrable_polynomial_mul_gaussian_mul_fourierKernel T.nm μ _ _).1) (integrable_polynomial_mul_gaussian_mul_fourierKernel T.nm μ _ _) (integrable_polynomial_mul_gaussian_mul_fourierKernel T.nm μ _ _).1
      (.of_forall fun x t _ => by rw [norm_mul, norm_fourierKernel₂, mul_one]) (integrable_polynomial_mul_gaussian T.nm μ (P * L)).norm
      (.of_forall fun x t _ => by
        simp only [eb, map_mul]
        refine HasDerivAt.congr_deriv ((((hasDerivAt_id t).ofReal_comp.mul_const (ev τ x L)).cexp.const_mul (ep x y)).const_mul
          (ev τ x P * gs π x)) ?_
        simp; ring)).2
    simp only [ih] at h2
    have h3 := h2.unique h1
    simp only [zero_smul, add_zero, L, Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul, Finset.sum_mul] at h3
    have hi (i) : Integrable (fun x => 2 * π * I * a * τ i h * ev τ x (P * X (i, p)) * gs π x * ep x y) μ := by
      have := (integrable_polynomial_mul_gaussian_mul_fourierKernel T.nm μ (P * X (i, p)) y).const_mul (2 * π * I * a * τ i h)
      simpa only [← mul_assoc] using this
    rw [integral_finset_sum _ fun i _ => hi i] at h3
    simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero, DD_apply, map_sub, map_smul, smul_eq_mul, sub_mul]
    refine .trans (Finset.sum_congr rfl fun i _ => ?_) (h3.trans ?_)
    · simp only [mul_assoc, integral_const_mul]; ring
    · simp only [mul_add, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib, map_mul, Finset.sum_mul]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_
      · ring
      · simp only [ev, aeval_X]; ring
end RankinSelbergTheory.E1
end
end
section
open Matrix MvPolynomial MeasureTheory Complex
open scoped Real NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.E1
open LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.Z AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {μ : Measure (Mt 𝕜 n)} [μ.IsAddHaarMeasure] {lam : Measure 𝕜} [lam.IsAddHaarMeasure] {c : ℝ≥0}
  (mp : MeasurePreserving (fun p : MaximalCompactGL 𝕜 n × (UpperTriangularIndex n → 𝕜) => sw 1 p.1.1.val (um p.2))
      ((hm _).prod ((Measure.pi fun _ => lam).withDensity fun b => (c * jac b : ℝ≥0))) μ)
  {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  {m : Measure Y} [IsFiniteMeasure m] {κ : Y → G 𝕜 n} {w : Y → G 𝕜 n → ℂ} (cκ : Continuous κ) (hκ : ∀ y, κ y ∈ MaximalCompactGL 𝕜 n)
  (cw : Continuous (Function.uncurry w)) {χ : Fin n → 𝕜 → ℂ} (hw : ∀ y, Eqv χ (w y)) {F : G 𝕜 n → ℂ}
  (hF : ∀ g, F g = ∫ y, w y (κ y * g) ∂m)
include mp cκ hκ cw hw hF
set_option maxHeartbeats 800000 in
theorem unfoldX (ω) (hω : Om χ ω) (f : Mt 𝕜 n → ℂ) (mf : Measurable f) (sf : IsSubexponentialIn qq f) :
      Integrable (fun x => f x * gs π x * DetTwistedFunction F ω x) μ ∧
      Integrable (fun y : Y × MaximalCompactGL 𝕜 n => c * w y.1 y.2 * ω (((κ y.1)⁻¹).val.det * y.2.1.val.det) *
        ∫ b, f (sw ((κ y.1)⁻¹).val y.2.1.val (um b)) *
        (gs π (um b) * ∏ a, psi χ ω a (um b a a)) ∂Measure.pi fun _ => lam) (m.prod (hm _)) ∧
      ∫ x, f x * gs π x * DetTwistedFunction F ω x ∂μ = ∫ y : Y × MaximalCompactGL 𝕜 n, c * w y.1 y.2 * ω (((κ y.1)⁻¹).val.det * y.2.1.val.det) *
        (∫ b, f (sw ((κ y.1)⁻¹).val y.2.1.val (um b)) *
          (gs π (um b) * ∏ a, psi χ ω a (um b a a)) ∂Measure.pi fun _ => lam) ∂m.prod (hm _) := by
  set β : Measure (UpperTriangularIndex n → 𝕜) := Measure.pi fun _ => lam
  have := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 n)
  have cκ' : Continuous fun y => ((κ y)⁻¹).val := Units.continuous_val.comp cκ.inv
  let g : Y → MaximalCompactGL 𝕜 n × (UpperTriangularIndex n → 𝕜) → Mt 𝕜 n := fun y p => sw ((κ y)⁻¹).val p.1.1.val (um p.2)
  have mg : Measurable (Function.uncurry g) := (continuous_sw₃.comp (((cκ'.comp continuous_fst).prodMk
    (val_cont.comp (continuous_fst.comp continuous_snd))).prodMk
      (continuous_um₂.comp (continuous_snd.comp continuous_snd)))).measurable
  have mp2 := ((MeasurePreserving.id m).skew_product mg (μd := μ)
    (μc := (hm _).prod (β.withDensity fun b => (c * jac b : ℝ≥0))) (.of_forall fun y => by
    have e : g y = sw ((κ y)⁻¹).val 1 ∘ fun p => sw 1 p.1.1.val (um p.2) := by
      ext1 p; exact of.injective (by simp [g, of_sw_eq_mul_mul, Matrix.mul_assoc])
    have ms : Measurable (sw ((κ y)⁻¹).val 1 : Mt 𝕜 n → _) :=
      (continuous_sw₃.comp ((continuous_const (y := (((κ y)⁻¹).val, 1))).prodMk continuous_id)).measurable
    rw [e, ← Measure.map_map ms mp.1, mp.2, mp_left μ (inv_mem (hκ y))])).comp (measurePreserving_prodAssoc _ _ _)
  let Th : Y × Mt 𝕜 n → ℂ := fun p => f p.2 * gs π p.2 * (w p.1 (κ p.1 * un p.2) * ω (of p.2).det)
  have mT : Measurable Th := ((mf.comp measurable_snd).mul ((gs_cont π).measurable.comp measurable_snd)).mul
    (((cw.comp (continuous_fst.prodMk ((cκ.comp continuous_fst).mul continuous_snd))).measurable.comp
      (measurable_fst.prodMk (measurable_un.comp measurable_snd))).mul
        (hω.ms.comp (det_cont.measurable.comp measurable_snd)))
  have mj : Measurable fun b : UpperTriangularIndex n → 𝕜 => (c * jac b : ℝ≥0) := jac_meas.const_mul c
  have mj2 : Measurable fun p : (Y × MaximalCompactGL 𝕜 n) × (UpperTriangularIndex n → 𝕜) => (c * jac p.2 : ℝ≥0) := mj.comp measurable_snd
  rw [prod_withDensity_right mj.coe_nnreal_ennreal] at mp2
  let T : (Y × MaximalCompactGL 𝕜 n) × (UpperTriangularIndex n → 𝕜) → Y × Mt 𝕜 n := fun p => (p.1.1, g p.1.1 (p.1.2, p.2))
  have mp3 : MeasurePreserving T _ _ := mp2
  let Ξ : (Y × MaximalCompactGL 𝕜 n) × (UpperTriangularIndex n → 𝕜) → ℂ := fun p => c * w p.1.1 p.1.2 * ω (((κ p.1.1)⁻¹).val.det * p.1.2.1.val.det) *
    (f (sw ((κ p.1.1)⁻¹).val p.1.2.1.val (um p.2)) * (gs π (um p.2) * ∏ a, psi χ ω a (um p.2 a a)))
  have qs (p : (Y × MaximalCompactGL 𝕜 n) × (UpperTriangularIndex n → 𝕜)) : qq (sw ((κ p.1.1)⁻¹).val p.1.2.1.val (um p.2)) = qq (um p.2) :=
    qq_sw_of_unitary (Loc.mem_unitaryMaximalCompact.1 (inv_mem (hκ _))) (Loc.mem_unitaryMaximalCompact.1 p.1.2.2) _
  have eΞ (p) : (c * jac p.2 : ℝ≥0) • Th (T p) = Ξ p := by
    have := key hω.zero (hw p.1.1) (κ p.1.1) p.1.2 p.2
    simp only [Th, T, g, Ξ, NNReal.smul_def, real_smul, NNReal.coe_mul, ofReal_mul, gs, qs]
    linear_combination (c * f (sw ((κ p.1.1)⁻¹).val p.1.2.1.val (um p.2)) * cexp (-π * qq (um p.2))) * this
  have iΞ : Integrable Ξ ((m.prod (hm _)).prod β) := by
    obtain ⟨C, hC⟩ := (isCompact_range (cw.comp (continuous_fst.prodMk (continuous_subtype_val.comp
      (continuous_snd (X := Y) (Y := MaximalCompactGL 𝕜 n)))))).isBounded.exists_norm_le
    have s1 : IsSubexponentialIn (fun p : (Y × MaximalCompactGL 𝕜 n) × (UpperTriangularIndex n → 𝕜) => qq (um p.2)) fun p =>
        f (sw ((κ p.1.1)⁻¹).val p.1.2.1.val (um p.2)) * ∏ a, psi χ ω a (um p.2 a a) := by
      have a1 := sf.comp (q' := fun p : (Y × MaximalCompactGL 𝕜 n) × (UpperTriangularIndex n → 𝕜) => qq (um p.2)) _ fun p => (qs p).le
      have a2 := (SG_qq_prod_psi hω).comp (q' := fun p : (Y × MaximalCompactGL 𝕜 n) × (UpperTriangularIndex n → 𝕜) => qq (um p.2)) _ fun p => le_rfl
      exact a1.mul a2
    obtain ⟨D, d, hD⟩ := s1 1 one_pos
    refine Integrable.mono' (((integrable_gs_um lam one_pos).norm.const_mul (c * C * D)).comp_snd _) ?_ (.of_forall fun p => ?_)
    · rw [← funext eΞ]
      exact ((mj.comp measurable_snd).smul (mT.comp mp3.1)).aestronglyMeasurable
    · have h1 : ‖w p.1.1 p.1.2‖ ≤ C := hC _ ⟨p.1, rfl⟩
      have h2 := hω.un (((κ p.1.1)⁻¹).val.det * p.1.2.1.val.det) (by
        rw [norm_mul, norm_det (inv_mem (hκ _)), norm_det p.1.2.2, one_mul])
      have h3 : Real.exp (1 * qq (um p.2)) * ‖gs π (um p.2)‖ ≤ ‖gs 1 (um p.2)‖ := by
        rw [norm_gs_eq_exp, norm_gs_eq_exp, ← Real.exp_add]; gcongr; nlinarith [qq_nonneg (um p.2), Real.pi_gt_three]
      have C0 := (norm_nonneg _).trans h1
      simp only [Ξ, Function.comp]
      rw [mul_comm (gs _ _), ← mul_assoc (f _), norm_mul, norm_mul, norm_mul, norm_mul _ (gs _ _), h2, mul_one,
        mul_assoc _ D, norm_real, NNReal.norm_eq]
      refine mul_le_mul (mul_le_mul_of_nonneg_left h1 c.2) ?_ (by positivity) (by positivity)
      exact (mul_le_mul_of_nonneg_right (hD p) (norm_nonneg _)).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h3 d)
  have iT : Integrable Th (m.prod μ) := by
    rw [← mp3.integrable_comp mT.aestronglyMeasurable, integrable_withDensity_iff_integrable_smul mj2]
    exact iΞ.congr (.of_forall fun p => (eΞ p).symm)
  have e1 (x) : ∫ y, Th (y, x) ∂m = f x * gs π x * DetTwistedFunction F ω x := by
    simp only [Th, integral_const_mul, integral_mul_const, DetTwistedFunction, hF]
  refine ⟨by simpa only [e1] using iT.integral_prod_right, by
    simpa only [Ξ, integral_const_mul] using iΞ.integral_prod_left, ?_⟩
  simp only [← e1]
  rw [← integral_prod_symm _ iT, ← mp3.2, integral_map mp3.1.aemeasurable mT.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul mj2]
  simp only [Function.comp, eΞ]
  rw [integral_prod _ iΞ]
  simp only [Ξ, integral_const_mul]
variable {τ : ι → 𝕜 →+* ℂ} {d : FourierOperatorData ι} {a : ℂ}
omit mp cκ hκ cw hw hF in
abbrev PolynomialTranslate (τ : ι → 𝕜 →+* ℂ) (A B : G 𝕜 n) (P : PP ι n) : PP ι n :=
  Z.RS (fun i => A.val.map (τ i)) (fun i => B.val.map (τ i)) P
theorem zetaIntegral_eq_integral_prod_compact (hτ : ∀ i t, ‖τ i t‖ = ‖t‖) {ω} (hω : Om χ ω) (h1 : ∀ t, ‖t‖ = 1 → ω t = 1) (P : PP ι n) :
    Integrable (fun y : Y × MaximalCompactGL 𝕜 n => c * w y.1 y.2 * ell (MM lam τ (psi χ ω)) (PolynomialTranslate τ (κ y.1)⁻¹ y.2.1 P)) (m.prod (hm _)) ∧
    GaussianPolynomialIntegral μ τ F ω P = ∫ y : Y × MaximalCompactGL 𝕜 n, c * w y.1 y.2 * ell (MM lam τ (psi χ ω)) (PolynomialTranslate τ (κ y.1)⁻¹ y.2.1 P) ∂m.prod (hm _) := by
  have o (y : Y × MaximalCompactGL 𝕜 n) : ω (((κ y.1)⁻¹).val.det * y.2.1.val.det) = 1 :=
    h1 _ (by rw [norm_mul, norm_det (inv_mem (hκ _)), norm_det y.2.2, one_mul])
  simpa only [GaussianPolynomialIntegral, ← ev_RS_eq_ev_sw, int_ell hτ lam hω, o, mul_one] using
    (unfoldX mp cκ hκ cw hw hF ω hω _ (continuous_ev_and_SG hτ P).1.measurable (continuous_ev_and_SG hτ P).2).2
omit mp cκ hκ cw hw hF in
theorem eqv_star {f : G 𝕜 n → ℂ} (h : Eqv χ f) {χ' : Fin n → 𝕜 → ℂ} (h' : ∀ a t, t ≠ 0 → χ' a t = χ a.rev t⁻¹) :
    Eqv χ' (f ∘ SymplecticTransfer.starGL) := fun b g hb => by
  rw [Function.comp, SymplecticTransfer.starGL_mul, h (SymplecticTransfer.starGL b) _ fun i j hij =>
    (Loc.tri_inv hb).1 (i := j.rev) (j := i.rev) (Fin.rev_lt_rev.2 hij)]
  congr 1
  refine Fintype.prod_equiv Fin.revPerm _ _ fun a => ?_
  have z : b.val a.rev a.rev ≠ 0 := fun e => b.det_ne_zero (by
    rw [det_of_upperTriangular hb]; exact Finset.prod_eq_zero (Finset.mem_univ a.rev) e)
  simp only [SymplecticTransfer.starGL_val, (Loc.tri_inv hb).2, Fin.revPerm_apply, Fin.rev_rev, norm_inv, Complex.ofReal_inv, h' _ _ z]
  rw [Complex.inv_cpow _ _ (by simp [Complex.arg_ofReal_of_nonneg, Real.pi_ne_zero.symm]), ← Complex.cpow_neg]
  congr 2
  simp only [rhoB, Fin.val_rev, Nat.cast_sub a.2]; push_cast; ring
omit mp cκ hκ cw hw hF in
theorem FF_RK_eq_RK_starGL_FF (T : Tau τ d a) {A B : G 𝕜 n} (hA : A ∈ MaximalCompactGL 𝕜 n) (hB : B ∈ MaximalCompactGL 𝕜 n) (P : PP ι n) :
    FF d (PolynomialTranslate τ A B P) = PolynomialTranslate τ (SymplecticTransfer.starGL A) (SymplecticTransfer.starGL B) (FF d P) := by
  have k {A : G 𝕜 n} (hA : A ∈ MaximalCompactGL 𝕜 n) (i) : (A.val.map (τ i))ᵀ * A.val.map (τ (d.σ i)) = 1 := by
    have := congrArg (τ (d.σ i)).mapMatrix (Loc.mem_unitaryMaximalCompact.1 hA)
    rw [map_mul, map_one] at this
    rw [← this]; congr 1; ext a b
    simp [T.st]
  have k2 (A : G 𝕜 n) (i) : ((((SymplecticTransfer.starGL A).val.map (τ i)).submatrix Fin.rev Fin.rev)ᵀ) = (A⁻¹).val.map (τ i) := by
    ext a b; simp only [transpose_apply, submatrix_apply, map_apply, SymplecticTransfer.starGL_val, Fin.rev_rev]
  refine FF_RS_eq_RS_FF d _ _ _ _ (k (Loc.starGL_mem_unitaryMaximalCompact hA)) (fun i => mul_eq_one_comm.1 (k (Loc.starGL_mem_unitaryMaximalCompact hB) i)) (fun i => ?_) (fun i => ?_) P <;>
    rw [k2, ← Matrix.map_mul] <;> simp
omit mp cκ hκ cw hw hF in
theorem exists_measurePreserving_starGL : ∃ e : MaximalCompactGL 𝕜 n ≃ᵐ MaximalCompactGL 𝕜 n, MeasurePreserving e (hm _) (hm _) ∧ ∀ k, (e k).1 = SymplecticTransfer.starGL k.1 := by
  let e : MaximalCompactGL 𝕜 n ≃ₜ* MaximalCompactGL 𝕜 n :=
    { toFun k := ⟨_, Loc.starGL_mem_unitaryMaximalCompact k.2⟩, invFun k := ⟨_, Loc.starGL_mem_unitaryMaximalCompact k.2⟩
      left_inv k := Subtype.ext (SymplecticTransfer.starGL_starGL _), right_inv k := Subtype.ext (SymplecticTransfer.starGL_starGL _)
      map_mul' a b := Subtype.ext (SymplecticTransfer.starGL_mul _ _)
      continuous_toFun := (SymplecticTransfer.starGL_cont.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (SymplecticTransfer.starGL_cont.comp continuous_subtype_val).subtype_mk _ }
  have := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 n)
  have := hm_isHaarMeasure (MaximalCompactGL 𝕜 n)
  have := e.isHaarMeasure_map (hm _)
  have : IsProbabilityMeasure ((hm (MaximalCompactGL 𝕜 n)).map e) := inferInstance
  exact ⟨e.toHomeomorph.toMeasurableEquiv, ⟨e.continuous.measurable,
    Measure.isHaarMeasure_eq_of_isProbabilityMeasure ((hm _).map e) _⟩, fun _ => rfl⟩
theorem unfolding_polynomialFourierTransform (T : Tau τ d a) {χ' : Fin n → 𝕜 → ℂ} (h' : ∀ a t, t ≠ 0 → χ' a t = χ a.rev t⁻¹) {ω} (hω : Om χ' ω)
    (h1 : ∀ t, ‖t‖ = 1 → ω t = 1) (P : PP ι n) : GaussianPolynomialIntegral μ τ (F ∘ SymplecticTransfer.starGL) ω (FF d P) =
      ∫ y : Y × MaximalCompactGL 𝕜 n, c * w y.1 y.2 * ell (MM lam τ (psi χ' ω)) (FF d (PolynomialTranslate τ (κ y.1)⁻¹ y.2.1 P)) ∂m.prod (hm _) := by
  obtain ⟨e, he, h⟩ := exists_measurePreserving_starGL (𝕜 := 𝕜) (n := n)
  have := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 n)
  rw [(zetaIntegral_eq_integral_prod_compact mp (m := m) (κ := fun y => SymplecticTransfer.starGL (κ y)) (w := fun y => w y ∘ SymplecticTransfer.starGL) (SymplecticTransfer.starGL_cont.comp cκ)
    (fun y => Loc.starGL_mem_unitaryMaximalCompact (hκ y)) (cw.comp (continuous_fst.prodMk (SymplecticTransfer.starGL_cont.comp continuous_snd)))
    (fun y => eqv_star (hw y) h') (fun g => by simp [hF, SymplecticTransfer.starGL_mul]) T.nm hω h1 _).2,
    ← ((MeasurePreserving.id m).prod he).integral_comp ((MeasurableEquiv.refl Y).prodCongr e).measurableEmbedding]
  congr 1; ext y
  simp only [Prod.map_fst, Prod.map_snd, id, Function.comp, h, SymplecticTransfer.starGL_starGL, FF_RK_eq_RK_starGL_FF T (inv_mem (hκ y.1)) y.2.2,
    SymplecticTransfer.starGL_inv]
end RankinSelbergTheory.E1
end
end
section
open Matrix MvPolynomial MeasureTheory Complex
open scoped Real NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.E1
open LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.Z AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {τ : ι → 𝕜 →+* ℂ} {d : FourierOperatorData ι} {a : ℂ}
def om (𝕜 : Type) [RCLike 𝕜] (v : ℂ) : 𝕜 →* ℂ where
  toFun t := (‖t‖ : ℂ) ^ (dk 𝕜 * v)
  map_one' := by simp
  map_mul' a b := by rw [norm_mul, ofReal_mul, mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _)]
theorem om_apply₂ (v : ℂ) (t : 𝕜) : om 𝕜 v t = (‖t‖ : ℂ) ^ (dk 𝕜 * v) := rfl
def MatrixMomentFamily (lam : Measure 𝕜) (τ : ι → 𝕜 →+* ℂ) (N : Fin n → (ι → ℕ) → ℂ) (p : Pos n) : (ι → ℕ) → ℂ :=
  if p.1 = p.2 then N p.1 else MM lam τ (fun _ => 1) p
theorem ell_eq_prod_mul_matrixMomentFamily {lam : Measure 𝕜} {ψ : Fin n → 𝕜 → ℂ} {N : Fin n → (ι → ℕ) → ℂ} {Γ : Fin n → ℂ}
    (h : ∀ a, gaussianMoment lam τ (ψ a) = Γ a • N a) (Q) : ell (MM lam τ ψ) Q = (∏ a, Γ a) * ell (MatrixMomentFamily lam τ N) Q :=
  ell_ext (fun m => by
    rw [Fintype.prod_prod_type, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), ← Finset.mul_prod_erase _ _ (Finset.mem_univ a), ← mul_assoc]
    congr 1
    · simp [MM, MatrixMomentFamily, h]
    · refine Finset.prod_congr rfl fun b hb => ?_
      have := (Finset.ne_of_mem_erase hb).symm
      simp [MM, MatrixMomentFamily, this]) Q
theorem interp (lam : Measure 𝕜) (N : Fin n → ℂ → (ι → ℕ) → ℂ) (hN : ∀ a m, ∃ q : Polynomial ℂ, ∀ s, N a s m = q.eval s)
    (P : PP ι n) (σ : ℝ) : ∃ (m : ℕ) (z : Fin m → ℂ) (l : Fin m → ℂ → ℂ), (∀ j, σ < (z j).re) ∧ (∀ j, Differentiable ℂ (l j)) ∧
      ∀ A B s, ell (MatrixMomentFamily lam τ fun a => N a s) (Z.RS A B P) = ∑ j, l j s * ell (MatrixMomentFamily lam τ fun a => N a (z j)) (Z.RS A B P) := by
  choose q hq using hN
  let T : PP ι n →ₗ[ℂ] Polynomial ℂ := (basisMonomials (ι × Pos n) ℂ).constr ℂ fun m => ∏ p : Pos n,
    if p.1 = p.2 then q p.1 fun i => m (i, p) else Polynomial.C (MM lam τ (fun _ => 1) p fun i => m (i, p))
  have e (s) (Q) : ell (MatrixMomentFamily lam τ fun a => N a s) Q = (T Q).eval s := by
    induction Q using MvPolynomial.induction_on' with
    | add p q a b => simp only [map_add, a, b, Polynomial.eval_add]
    | monomial m a =>
      have : (monomial m a : PP ι n) = a • basisMonomials (ι × Pos n) ℂ m := by simp [smul_monomial]
      rw [ell_mon, this, map_smul, Module.Basis.constr_basis, Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_prod]
      congr 1
      refine Finset.prod_congr rfl fun p _ => ?_
      by_cases h : p.1 = p.2 <;> simp [MatrixMomentFamily, h, hq]
  obtain ⟨W, ⟨S, rfl⟩, hW⟩ := ex_W P
  let m := (S.sup fun Q => (T Q).natDegree) + 1
  have dg : ∀ Q ∈ Submodule.span ℂ (S : Set (PP ι n)), T Q ∈ Polynomial.degreeLT ℂ m := fun Q hQ =>
    (Submodule.span_le (p := (Polynomial.degreeLT ℂ m).comap T)).2 (fun Q hQ => Polynomial.mem_degreeLT.2
      (Polynomial.degree_le_natDegree.trans_lt (by
        exact_mod_cast Nat.lt_succ_of_le (Finset.le_sup (f := fun Q => (T Q).natDegree) hQ)))) hQ
  let z : Fin m → ℂ := fun j => σ + 1 + j.val
  have zi : Function.Injective z := fun i j h => Fin.ext (by simpa [z] using h)
  refine ⟨m, z, fun j s => (Lagrange.basis Finset.univ z j).eval s, fun j => by
    simp [z]; linarith [Nat.cast_nonneg (α := ℝ) j.val], fun j => Polynomial.differentiable _, fun A B s => ?_⟩
  simp only [e]
  have h1 := Polynomial.mem_degreeLT.1 (dg _ (hW A B))
  generalize T (Z.RS A B P) = f at h1
  have h2 := congrArg (Polynomial.eval s) (Lagrange.eq_interpolate (f := f) (s := Finset.univ) zi.injOn
    (by rwa [Finset.card_univ, Fintype.card_fin]))
  rw [h2, Lagrange.interpolate_apply, Polynomial.eval_finset_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Polynomial.eval_mul, Polynomial.eval_C, mul_comm]
theorem gj0 (T : Tau τ d a) {R} (hR : Cl d R) (μ : Measure (Mt 𝕜 n)) [μ.IsAddHaarMeasure] (lam : Measure 𝕜)
    [lam.IsAddHaarMeasure] (r1 : R (gaussianMoment lam τ 1) fun m => ∏ i, 0 ^ m i) (r2 : R (fun m => ∏ i, 0 ^ m i) (gaussianMoment lam τ 1))
    {χ χ' : Fin n → 𝕜 → ℂ} (h' : ∀ a t, t ≠ 0 → χ' a t = χ a.rev t⁻¹) (N : Fin n → ℂ → (ι → ℕ) → ℂ)
    (hN : ∀ a m, ∃ q : Polynomial ℂ, ∀ s, N a s m = q.eval s) (Γ Γ' : Fin n → ℂ → ℂ) (σ : ℝ) (v v' : ℂ → ℂ)
    (h1 : ∀ s, σ < s.re → Om χ (om 𝕜 (v s)) ∧ ∀ a, gaussianMoment lam τ (psi χ (om 𝕜 (v s)) a) = Γ a s • N a s ∧ Γ a s ≠ 0)
    (h2 : ∀ s, s.re < -σ → Om χ' (om 𝕜 (v' s)) ∧ ∀ a, ∃ N', gaussianMoment lam τ (psi χ' (om 𝕜 (v' s)) a.rev) = Γ' a s • N' ∧ R (N a s) N')
    (P : PP ι n) : ∃ (m : ℕ) (z : Fin m → ℂ) (l : Fin m → ℂ → ℂ), (∀ j, σ < (z j).re) ∧ (∀ j, Differentiable ℂ (l j)) ∧
      ∀ F, Coef χ F → (∀ j, Integrable (fun x => ev τ x P * gs π x * DetTwistedFunction F (om 𝕜 (v (z j))) x) μ) ∧
        (∀ s, σ < s.re → GaussianPolynomialIntegral μ τ F (om 𝕜 (v s)) P = (∏ a, Γ a s) * ∑ j, l j s * GaussianPolynomialIntegral μ τ F (om 𝕜 (v (z j))) P) ∧
        ∀ s, s.re < -σ → GaussianPolynomialIntegral μ τ (F ∘ SymplecticTransfer.starGL) (om 𝕜 (v' s)) (FF d P) =
          (∏ a, Γ' a s) * ∑ j, l j s * GaussianPolynomialIntegral μ τ F (om 𝕜 (v (z j))) P := by
  obtain ⟨m, z, l, hz, hl, H⟩ := interp (τ := τ) lam N hN P σ
  obtain ⟨c, -, mp⟩ := measurePreserving_iwasawa iwasawaLebesgueMeasure_holds μ (Measure.pi fun _ : UpperTriangularIndex n => lam)
  refine ⟨m, z, fun j s => l j s * (∏ a, Γ a (z j))⁻¹, hz, fun j => (hl j).mul_const _, ?_⟩
  rintro F ⟨Y, _, _, _, _, _, ν, κ, w, _, cκ, hκ, cw, hw, hF⟩
  have o (v : ℂ) (t : 𝕜) (h : ‖t‖ = 1) : om 𝕜 v t = 1 := by simp [om_apply₂, h]
  let I (s : ℂ) (y : Y × MaximalCompactGL 𝕜 n) : ℂ := c * w y.1 y.2 * ell (MatrixMomentFamily lam τ fun a => N a s) (PolynomialTranslate τ (κ y.1)⁻¹ y.2.1 P)
  have k (s) (hs : σ < s.re) := zetaIntegral_eq_integral_prod_compact mp cκ hκ cw hw hF T.nm (h1 s hs).1 (o _) P
  have g (s) (hs : σ < s.re) : ∏ a, Γ a s ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => ((h1 s hs).2 a).2
  have k1 (s) (hs : σ < s.re) : Integrable (I s) (ν.prod (hm _)) ∧
      GaussianPolynomialIntegral μ τ F (om 𝕜 (v s)) P = (∏ a, Γ a s) * ∫ y, I s y ∂ν.prod (hm _) := by
    have := k s hs
    simp only [ell_eq_prod_mul_matrixMomentFamily fun a => ((h1 s hs).2 a).1, mul_left_comm _ (∏ a, Γ a s), integral_const_mul] at this
    exact ⟨(integrable_const_mul_iff (IsUnit.mk0 _ (g s hs)) _).1 this.1, this.2⟩
  have k2 (s) : ∫ y, I s y ∂ν.prod (hm _) = ∑ j, l j s * (∏ a, Γ a (z j))⁻¹ * GaussianPolynomialIntegral μ τ F (om 𝕜 (v (z j))) P := by
    have : I s = fun y => ∑ j, l j s * I (z j) y := _root_.funext fun y => by
      simp only [I]; rw [H _ _ s, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, integral_finset_sum _ fun j _ => (k1 _ (hz j)).1.const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, (k1 _ (hz j)).2, mul_assoc, inv_mul_cancel_left₀ (g _ (hz j))]
  refine ⟨fun j => (unfoldX mp cκ hκ cw hw hF _ (h1 _ (hz j)).1 _ (continuous_ev_and_SG T.nm P).1.measurable (continuous_ev_and_SG T.nm P).2).1,
    fun s hs => by rw [(k1 s hs).2, k2], fun s hs => ?_⟩
  choose N' e1 e2 using (h2 s hs).2
  have e3 (Q) : ell (MM lam τ (psi χ' (om 𝕜 (v' s)))) (FF d Q) = (∏ a, Γ' a s) * ell (MatrixMomentFamily lam τ fun a => N a s) Q := by
    rw [ell_eq_prod_mul_matrixMomentFamily (N := fun a => N' a.rev) (Γ := fun a => Γ' a.rev s) fun a => by simpa using e1 a.rev,
      ell_polynomialFourierTransform d hR Q (MatrixMomentFamily lam τ fun a => N a s) _ fun p => ?_]
    · exact congrArg (· * _) (Equiv.prod_comp Fin.revPerm fun a => Γ' a s)
    · obtain ⟨a, b⟩ := p
      rcases lt_trichotomy a b with h | rfl | h
      · simpa [MatrixMomentFamily, MM, rv2, h.le, h.ne, h.not_ge] using r1
      · simpa [MatrixMomentFamily, rv2] using e2 a
      · simpa [MatrixMomentFamily, MM, rv2, h.le, h.ne', h.not_ge] using r2
  rw [unfolding_polynomialFourierTransform mp cκ hκ cw hw hF T h' (h2 s hs).1 (o _), ← k2]
  simp only [e3, mul_left_comm _ (∏ a, Γ' a s), integral_const_mul, I]
def zk (Φ : Mt 𝕜 n → ℂ) (s : ℂ) (x : Mt 𝕜 n) : ℂ := Φ x * om 𝕜 (s - (n + 1) / 2) (of x).det
def hat (μ : Measure (Mt 𝕜 n)) (Φ : Mt 𝕜 n → ℂ) (y : Mt 𝕜 n) : ℂ := ∫ x, Φ x * ep x ((dk 𝕜 : ℝ) • y) ∂μ
def PolynomialGaussian (τ : ι → 𝕜 →+* ℂ) (P : PP ι n) (x : Mt 𝕜 n) : ℂ := ev τ x P * gs π x
def GodementJacquetEntireKernel (μ : Measure (Mt 𝕜 n)) (χ : Fin n → 𝕜 → ℂ) (Φ : Mt 𝕜 n → ℂ) (Γ Γ' : ℂ → ℂ) : Prop :=
  ∃ (σ : ℝ) (m : ℕ) (κ : Fin m → Mt 𝕜 n → ℂ) (l : Fin m → ℂ → ℂ), (∀ j, Integrable (κ j) μ) ∧ (∀ j, Differentiable ℂ (l j)) ∧
    (∀ s : ℂ, σ < s.re → Integrable (zk Φ s) μ) ∧ (∀ s : ℂ, s.re < -σ → Integrable (zk (hat μ Φ) (1 - s)) μ) ∧
    ∀ F, Coef χ F → (∀ j, Integrable (fun x => κ j x * F (un x)) μ) ∧ (∀ s : ℂ, σ < s.re → ∫ x, zk Φ s x * F (un x) ∂μ = Γ s * ∑ j, l j s * ∫ x, κ j x * F (un x) ∂μ) ∧
      ∀ s : ℂ, s.re < -σ → ∫ x, zk (hat μ Φ) (1 - s) x * F (SymplecticTransfer.starGL (un x)) ∂μ =
        Γ' s * ∑ j, l j s * ∫ x, κ j x * F (un x) ∂μ
theorem integral_zk_mul_eq_Zf (μ : Measure (Mt 𝕜 n)) (P : PP ι n) (s) (F : G 𝕜 n → ℂ) :
    ∫ x, zk (PolynomialGaussian τ P) s x * F (un x) ∂μ = GaussianPolynomialIntegral μ τ F (om 𝕜 (s - (n + 1) / 2)) P := by
  simp only [zk, PolynomialGaussian, GaussianPolynomialIntegral, DetTwistedFunction]; congr 1; ext x; ring
theorem growthBound_norm_det : IsSubexponentialIn qq fun x : Mt 𝕜 n => ((‖(of x).det‖ : ℝ) : ℂ) := by
  have e (a b : Fin n) : IsSubexponentialIn qq fun x : Mt 𝕜 n => ((‖x a b‖ : ℝ) : ℂ) :=
    (IsSubexponentialIn.pw (fun t : 𝕜 => ((‖t‖ : ℝ) : ℂ)) zero_le_one fun t => by simp).comp (fun x : Mt 𝕜 n => x a b) fun x => norm_entry_sq_le_qq x a b
  have s (S : Finset (Equiv.Perm (Fin n))) : IsSubexponentialIn qq fun x : Mt 𝕜 n => ∑ σ ∈ S, ∏ a, ((‖x (σ a) a‖ : ℝ) : ℂ) := by
    induction S using Finset.induction_on with
    | empty => simpa using IsSubexponentialIn.const qq_nonneg 0
    | insert σ S h ih => simpa only [Finset.sum_insert h] using (IsSubexponentialIn.prod qq_nonneg _ fun a => e (σ a) a).add ih
  refine (s Finset.univ).mono fun x => ?_
  norm_cast
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (by positivity), det_apply]
  refine norm_sum_le_of_le _ fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
theorem measurable_om (v : ℂ) : Measurable (om 𝕜 v) := by show Measurable fun t : 𝕜 => (‖t‖ : ℂ) ^ (dk 𝕜 * v); fun_prop
theorem SG_om_det {v : ℂ} (hv : 0 ≤ v.re) : IsSubexponentialIn qq fun x : Mt 𝕜 n => om 𝕜 v (of x).det := by
  obtain ⟨N, hN⟩ := exists_nat_ge (dk 𝕜 * v).re
  have h0 : 0 ≤ (dk 𝕜 * v).re := by simp; positivity
  refine (IsSubexponentialIn.prod qq_nonneg (Finset.range N) fun _ => (IsSubexponentialIn.const qq_nonneg 1).add growthBound_norm_det).mono fun x => ?_
  rw [om_apply₂, Finset.prod_const, Finset.card_range, norm_pow]
  have r0 := norm_nonneg (of x).det
  generalize ‖(of x).det‖ = r at r0
  rw [show ‖1 + (r : ℂ)‖ = 1 + r by norm_cast; exact Real.norm_of_nonneg (by positivity)]
  refine (norm_cpow_le _ _).trans ?_
  rw [arg_ofReal_of_nonneg r0, zero_mul, Real.exp_zero, div_one, norm_real, Real.norm_of_nonneg r0, ← Real.rpow_natCast]
  exact (Real.rpow_le_rpow r0 (by linarith) h0).trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hN)
theorem integrable_zk_PG (hτ : ∀ i t, ‖τ i t‖ = ‖t‖) (μ : Measure (Mt 𝕜 n)) [μ.IsAddHaarMeasure] (P : PP ι n) {s : ℂ}
    (hs : (n + 1) / 2 ≤ s.re) : Integrable (zk (PolynomialGaussian τ P) s) μ := by
  have := integrable_mul_gaussian_of_growth μ ((continuous_ev_and_SG hτ P).1.measurable.mul ((measurable_om (s - (n + 1) / 2)).comp det_cont.measurable))
    ((continuous_ev_and_SG hτ P).2.mul (SG_om_det (by simpa using hs)))
  exact this.congr (.of_forall fun x => by simp only [zk, PolynomialGaussian, Function.comp, Pi.mul_apply]; ring)
end RankinSelbergTheory.E1
end
end
section
open Matrix MeasureTheory Complex
open scoped Real NNReal ContDiff Nat
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GodementJacquetTestFunction₂
theorem poly_gauss {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 ≤ t → (1 + t) ^ N * Real.exp (-(δ * t ^ 2)) ≤ B := by
  refine ⟨(2 / δ) ^ N * (N ! * Real.exp δ), by positivity, fun t ht => ?_⟩
  have a : 1 + t ≤ (2 / δ) * (δ * (1 + t ^ 2)) := by
    rw [← mul_assoc, div_mul_cancel₀ _ hδ.ne']; nlinarith [sq_nonneg (t - 1)]
  have h1 : (1 + t) ^ N ≤ (2 / δ) ^ N * (δ * (1 + t ^ 2)) ^ N := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) a N
  have h2 := Real.pow_div_factorial_le_exp (δ * (1 + t ^ 2)) (by positivity) N
  rw [div_le_iff₀ (by positivity)] at h2
  have h3 : (1 + t) ^ N ≤ (2 / δ) ^ N * (N ! * Real.exp (δ * (1 + t ^ 2))) :=
    h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  calc _ ≤ (2 / δ) ^ N * (N ! * Real.exp (δ * (1 + t ^ 2))) * Real.exp (-(δ * t ^ 2)) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = _ := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add]; congr 3; ring
theorem gauss_exists_schwartzMap_eq_exp_neg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : E → ℝ} (hQ : Q.HasTemperateGrowth)
    {δ : ℝ} (hδ : 0 < δ) (hq : ∀ x, δ * ‖x‖ ^ 2 ≤ Q x) :
    ∃ s : SchwartzMap E ℂ, ∀ x, s x = Complex.exp (-(Q x : ℂ)) := by
  have hn : (fun x => -Q x).HasTemperateGrowth := hQ.neg
  have hc : ContDiff ℝ ∞ (fun x => -Q x) := hn.1
  let f : E → ℝ := Real.exp ∘ fun x => -Q x
  have fc : ContDiff ℝ ∞ f := Real.contDiff_exp.comp hc
  have dec : ∀ k n : ℕ, ∃ C : ℝ, ∀ x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖ ≤ C := fun k n => by
    obtain ⟨m, C, c0, h⟩ := hn.norm_iteratedFDeriv_le_uniform n
    obtain ⟨B, B0, hB⟩ := poly_gauss hδ (k + m * n)
    refine ⟨n ! * (1 + C) ^ n * B, fun x => ?_⟩
    have p1 : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
    have Dn : 1 ≤ (1 + C) * (1 + ‖x‖) ^ m := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ p1)
    have d1 : ‖iteratedFDeriv ℝ n f x‖ ≤ n ! * Real.exp (-Q x) * ((1 + C) * (1 + ‖x‖) ^ m) ^ n := by
      refine norm_iteratedFDeriv_comp_le (N := ∞) Real.contDiff_exp hc (by exact_mod_cast le_top) x
        (fun i hi => ?_) (fun i h1 hi => ?_)
      · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
          Real.norm_of_nonneg (Real.exp_pos _).le]
      · refine (h i hi x).trans (le_trans ?_ (le_self_pow₀ Dn (by omega)))
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have e1 : Real.exp (-Q x) ≤ Real.exp (-(δ * ‖x‖ ^ 2)) := Real.exp_le_exp.2 (by linarith [hq x])
    have k1 : ‖x‖ ^ k ≤ (1 + ‖x‖) ^ k := pow_le_pow_left₀ (norm_nonneg _) (by linarith) k
    calc _ ≤ (1 + ‖x‖) ^ k * (n ! * Real.exp (-(δ * ‖x‖ ^ 2)) * ((1 + C) * (1 + ‖x‖) ^ m) ^ n) :=
          mul_le_mul k1 (d1.trans (by gcongr)) (norm_nonneg _) (by positivity)
      _ = n ! * (1 + C) ^ n * ((1 + ‖x‖) ^ (k + m * n) * Real.exp (-(δ * ‖x‖ ^ 2))) := by
          rw [mul_pow, ← pow_mul, pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hB _ (norm_nonneg _)) (by positivity)
  let s : SchwartzMap E ℝ := ⟨f, fc, dec⟩
  refine ⟨SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM s, fun x => ?_⟩
  show ((Real.exp (-Q x) : ℝ) : ℂ) = _
  push_cast; rfl
theorem hasTemperateGrowth_aeval {E σ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : σ → E → ℂ)
    (hf : ∀ s, (f s).HasTemperateGrowth) (P : MvPolynomial σ ℂ) :
    (fun x => MvPolynomial.aeval (fun s => f s x) P).HasTemperateGrowth := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; exact hp.fun_add hq
  | mul_X p s hp => simp only [map_mul, MvPolynomial.aeval_X]; exact hp.fun_mul (hf s)
end RankinSelbergTheory.GodementJacquetTestFunction₂
end
end
