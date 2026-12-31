import Gln.Functoriality.SmallRank.RealGroups.UnitaryDiscreteSeries.PerelomovPopov
import Gln.Functoriality.SmallRank.RealGroups.UnitaryDiscreteSeries.Defs
import Gln.Functoriality.SmallRank.LieTheory.WignerLemma.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.ArchimedeanPlaces
section
open Matrix Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.Wt
def SatisfiesGlRelations {ι A : Type} [Ring A] [DecidableEq ι] (E : Matrix ι ι A) : Prop := ∀ x y a b,
  E x y * E a b - E a b * E x y = (if y = a then E x b else 0) - (if x = b then E a y else 0)
variable {ι A W : Type} [Fintype ι] [DecidableEq ι] [Ring A] {E : Matrix ι ι A}
theorem SatisfiesGlRelations.pow (h : SatisfiesGlRelations E) (k : ℕ) (x y a b : ι) :
    E x y * (E ^ k) a b - (E ^ k) a b * E x y =
      (if y = a then (E ^ k) x b else 0) - (if x = b then (E ^ k) a y else 0) := by
  induction k generalizing a b with
  | zero =>
    simp only [pow_zero, one_apply]
    by_cases f : y = a <;> by_cases g : x = b <;> by_cases e : a = b <;> simp_all [eq_comm]
  | succ k ih =>
    simp only [pow_succ, mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_sub_distrib]
    have t : ∀ c, E x y * ((E ^ k) a c * E c b) - (E ^ k) a c * E c b * E x y =
        ((if y = a then (E ^ k) x c else 0) - (if x = c then (E ^ k) a y else 0)) * E c b +
        (E ^ k) a c * ((if y = c then E x b else 0) - (if x = b then E c y else 0)) := fun c => by
      rw [← ih a c, ← h x y c b]; noncomm_ring
    simp only [t, Finset.sum_add_distrib, sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, zero_mul, mul_ite, mul_zero]
    by_cases f : y = a <;> by_cases g : x = b <;> simp [f, g] <;> abel
theorem SatisfiesGlRelations.trace (h : SatisfiesGlRelations E) (k : ℕ) (x y : ι) : E x y * (E ^ k).trace = (E ^ k).trace * E x y := by
  have := Finset.sum_congr rfl fun a (_ : a ∈ (Finset.univ : Finset ι)) => h.pow k x y a a
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, sub_self] at this
  rw [← sub_eq_zero, Matrix.trace]
  simpa [Matrix.diag, Finset.mul_sum, Finset.sum_mul] using this
section hw
variable {n : ℕ} [Algebra ℂ A] [AddCommGroup W] [Module ℂ W] {E : Matrix (Fin n) (Fin n) A}
open UnitaryWhittaker.Hs in
def sv (l : Fin n → ℂ) (k : ℕ) (a : Fin n) : ℂ := MvPolynomial.aeval l (sp k a)
open UnitaryWhittaker.Hs in
theorem sv_succ_eq_mul_sub_sum (l : Fin n → ℂ) (k a) : sv l (k + 1) a = l a * sv l k a - ∑ c ∈ Finset.Iio a, sv l k c := by
  simp [sv, sp, map_sum]
theorem highestWeight_functional_pow_entries (h : SatisfiesGlRelations E) (τ : A →ₗ[ℂ] W) (μ : Fin n → ℂ) (h1 : ∀ a b x, a < b → τ (E a b * x) = 0)
    (h2 : ∀ a x, τ (E a a * x) = μ a • τ x) (k : ℕ) :
    (∀ a b x, a < b → τ ((E ^ k) a b * x) = 0) ∧
      ∀ a x, τ ((E ^ k) a a * x) = sv (fun a => μ a + (a : ℕ)) k a • τ x := by
  induction k with
  | zero =>
    refine ⟨fun a b x e => ?_, fun a x => ?_⟩
    · simp [one_apply, e.ne]
    · simp [sv, UnitaryWhittaker.Hs.sp]
  | succ k ih =>
    obtain ⟨i1, i2⟩ := ih
    set N := E ^ k
    have cm : ∀ a b c, N a c * E c b = E c b * N a c - (if b = a then N c c else 0) + N a b := fun a b c => by
      have : E c b * N a c - N a c * E c b = (if b = a then N c c else 0) - N a b := by simpa using h.pow k c b a c
      calc N a c * E c b = E c b * N a c - (E c b * N a c - N a c * E c b) := by abel
        _ = _ := by rw [this]; abel
    have ex : ∀ a b x, τ ((E ^ (k + 1)) a b * x) = ∑ c, τ (N a c * (E c b * x)) := fun a b x => by
      rw [pow_succ, mul_apply, Finset.sum_mul, map_sum]
      simp only [mul_assoc]; rfl
    refine ⟨fun a b x e => ?_, fun a x => ?_⟩
    · rw [ex]
      refine Finset.sum_eq_zero fun c _ => ?_
      rcases lt_or_ge a c with q | q
      · exact i1 a c _ q
      · rw [← mul_assoc, cm, if_neg e.ne', sub_zero, add_mul, map_add, i1 a b x e, add_zero, mul_assoc]
        exact h1 c b _ (q.trans_lt e)
    · rw [ex]
      have f : ∀ c, τ (N a c * (E c a * x)) = (if c < a then (sv (fun a => μ a + (a : ℕ)) k a - sv (fun a => μ a + (a : ℕ)) k c) • τ x
          else if c = a then (μ a * sv (fun a => μ a + (a : ℕ)) k a) • τ x else 0) := fun c => by
        rcases lt_trichotomy c a with q | q | q
        · rw [if_pos q, ← mul_assoc, cm, if_pos rfl, add_mul, sub_mul, map_add, map_sub, mul_assoc, h1 c a _ q, i2, i2, sub_smul]
          abel
        · subst q
          rw [if_neg (lt_irrefl _), if_pos rfl, ← mul_assoc, cm, if_pos rfl, sub_add_cancel, mul_assoc, h2, i2, smul_smul]
        · rw [if_neg q.not_gt, if_neg q.ne', i1 a c _ q]
      simp only [f]
      rw [Finset.sum_ite, Finset.sum_ite_eq', sv_succ_eq_mul_sub_sum]
      have fe : Finset.filter (· < a) Finset.univ = Finset.Iio a := by ext; simp
      rw [if_pos (by simp), fe, ← Finset.sum_smul, Finset.sum_sub_distrib, Finset.sum_const, Fin.card_Iio, ← add_smul]
      congr 1
      simp only [nsmul_eq_mul]; push_cast; ring
theorem highestWeight_trace_pow_eq_pp_smul (h : SatisfiesGlRelations E) (τ : A →ₗ[ℂ] W) (μ : Fin n → ℂ) (h1 : ∀ a b x, a < b → τ (E a b * x) = 0)
    (h2 : ∀ a x, τ (E a a * x) = μ a • τ x) (k : ℕ) (x : A) :
    τ ((E ^ k).trace * x) = UnitaryWhittaker.pp (fun a => μ a - AutomorphicRepresentationsGL.rhoB n a) k • τ x := by
  have e := UnitaryWhittaker.Hs.aeval_sum_sp_eq_perelomovPopov (fun a => μ a - AutomorphicRepresentationsGL.rhoB n a) k
  have l : (fun i : Fin n => μ i - AutomorphicRepresentationsGL.rhoB n i + ((n : ℂ) - 1) / 2) = fun a => μ a + (a : ℕ) := by
    funext i; simp only [AutomorphicRepresentationsGL.rhoB]; ring
  rw [l, map_sum] at e
  rw [← e, Matrix.trace, Finset.sum_mul, map_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun a _ => (highestWeight_functional_pow_entries h τ μ h1 h2 k).2 a x
end hw
end UnitaryBaseChange.Wt
end
end
section
open Matrix Complex
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.Wt
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Ring A] [Algebra ℂ A] (D : Matrix ι ι ℂ →ₗ[ℝ] A)
def HolomorphicPart : Matrix ι ι ℂ →ₗ[ℝ] A where
  toFun X := (1 / 2 : ℂ) • (D X - I • D (I • X))
  map_add' X Y := by simp only [smul_add, map_add]; module
  map_smul' r X := by
    rw [smul_comm I r X, map_smul, map_smul, RingHom.id_apply]
    simp only [← Complex.coe_smul]; module
def AntiholomorphicPart : Matrix ι ι ℂ →ₗ[ℝ] A where
  toFun X := (1 / 2 : ℂ) • (D X + I • D (I • X))
  map_add' X Y := by simp only [smul_add, map_add]; module
  map_smul' r X := by
    rw [smul_comm I r X, map_smul, map_smul, RingHom.id_apply]
    simp only [← Complex.coe_smul]; module
theorem Hm_apply₂ (X) : HolomorphicPart D X = (1 / 2 : ℂ) • (D X - I • D (I • X)) := rfl
theorem Am_ap (X) : AntiholomorphicPart D X = (1 / 2 : ℂ) • (D X + I • D (I • X)) := rfl
theorem holE_eq_holomorphicPart (a b) : holomorphicPartMatrix D a b = HolomorphicPart D (single a b 1) := rfl
theorem antiE_eq_antiholomorphicPart (a b) : antiholomorphicPartMatrix D a b = AntiholomorphicPart D (single a b 1) := rfl
theorem D_eq (X) : D X = HolomorphicPart D X + AntiholomorphicPart D X := by simp only [Hm_apply₂, Am_ap]; module
theorem D_neg_I (X) : D (I • I • X) = -D X := by rw [smul_smul, I_mul_I, neg_smul, one_smul, map_neg]
theorem Hm_I_smul (X) : HolomorphicPart D (I • X) = I • HolomorphicPart D X := by
  rw [Hm_apply₂, Hm_apply₂, D_neg_I]
  match_scalars <;> first | ring1 | linear_combination (1 / 2 : ℂ) * I_mul_I | linear_combination (-1 / 2 : ℂ) * I_mul_I
theorem Am_I (X) : AntiholomorphicPart D (I • X) = -I • AntiholomorphicPart D X := by
  rw [Am_ap, Am_ap, D_neg_I]
  match_scalars <;> first | ring1 | linear_combination (1 / 2 : ℂ) * I_mul_I | linear_combination (-1 / 2 : ℂ) * I_mul_I
theorem re_im_smul (c : ℂ) (X : Matrix ι ι ℂ) : c • X = c.re • X + c.im • (I • X) := by
  ext a b
  simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  conv_lhs => rw [← Complex.re_add_im c]
  ring
theorem Hm_complex_smul (c : ℂ) (X) : HolomorphicPart D (c • X) = c • HolomorphicPart D X := by
  rw [re_im_smul, map_add, map_smul, map_smul, Hm_I_smul]
  simp only [← Complex.coe_smul, smul_smul]
  rw [← add_smul]; congr 1
  exact Complex.re_add_im c
theorem Am_c (c : ℂ) (X) : AntiholomorphicPart D (c • X) = (starRingEnd ℂ c) • AntiholomorphicPart D X := by
  rw [re_im_smul, map_add, map_smul, map_smul, Am_I]
  simp only [← Complex.coe_smul, smul_smul]
  rw [← add_smul]; congr 1
  apply Complex.ext <;> simp
theorem single_commutator_single₂ (x y a b : ι) : (single x y (1 : ℂ)) * single a b 1 - single a b 1 * single x y 1 =
    (if y = a then single x b 1 else 0) - (if x = b then single a y 1 else 0) := by
  by_cases e : y = a <;> by_cases f : x = b <;> simp [e, f, single_mul_single_of_ne, Ne.symm] <;>
    first | (subst_vars; simp [single_mul_single_same]) | skip
variable {D} (h : IsRealLieHom D)
include h
theorem commutator_real_imag_parts (X Y : Matrix ι ι ℂ) :
    D X * D Y - D Y * D X = D (X * Y - Y * X) ∧
    D X * D (I • Y) - D (I • Y) * D X = D (I • (X * Y - Y * X)) ∧
    D (I • X) * D Y - D Y * D (I • X) = D (I • (X * Y - Y * X)) ∧
    D (I • X) * D (I • Y) - D (I • Y) * D (I • X) = -D (X * Y - Y * X) := by
  refine ⟨(h X Y).symm, ?_, ?_, ?_⟩
  · rw [← h]; congr 1; simp only [mul_smul_comm, smul_mul_assoc, smul_sub]
  · rw [← h]; congr 1; simp only [mul_smul_comm, smul_mul_assoc, smul_sub]
  · rw [← h, ← D_neg_I D]; congr 1; simp only [mul_smul_comm, smul_mul_assoc, smul_sub]
theorem Hm_commutator₂ (X Y : Matrix ι ι ℂ) : HolomorphicPart D X * HolomorphicPart D Y - HolomorphicPart D Y * HolomorphicPart D X = HolomorphicPart D (X * Y - Y * X) := by
  obtain ⟨c1, c2, c3, c4⟩ := commutator_real_imag_parts h X Y
  have e : HolomorphicPart D (X * Y - Y * X) = (1 / 4 : ℂ) • ((D X * D Y - D Y * D X) - I • (D X * D (I • Y) - D (I • Y) * D X) -
      I • (D (I • X) * D Y - D Y * D (I • X)) - (D (I • X) * D (I • Y) - D (I • Y) * D (I • X))) := by
    rw [c1, c2, c3, c4, Hm_apply₂]; module
  rw [e]
  simp only [Hm_apply₂, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, smul_sub, smul_smul]
  match_scalars <;> first | ring1 | linear_combination (1 / 4 : ℂ) * I_mul_I | linear_combination (-1 / 4 : ℂ) * I_mul_I
theorem antiholomorphicPart_commutator (X Y : Matrix ι ι ℂ) : AntiholomorphicPart D X * AntiholomorphicPart D Y - AntiholomorphicPart D Y * AntiholomorphicPart D X = AntiholomorphicPart D (X * Y - Y * X) := by
  obtain ⟨c1, c2, c3, c4⟩ := commutator_real_imag_parts h X Y
  have e : AntiholomorphicPart D (X * Y - Y * X) = (1 / 4 : ℂ) • ((D X * D Y - D Y * D X) + I • (D X * D (I • Y) - D (I • Y) * D X) +
      I • (D (I • X) * D Y - D Y * D (I • X)) - (D (I • X) * D (I • Y) - D (I • Y) * D (I • X))) := by
    rw [c1, c2, c3, c4, Am_ap]; module
  rw [e]
  simp only [Am_ap, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, add_mul, mul_add, smul_sub, smul_add, smul_smul]
  match_scalars <;> first | ring1 | linear_combination (1 / 4 : ℂ) * I_mul_I | linear_combination (-1 / 4 : ℂ) * I_mul_I
theorem holomorphicPart_comm_antiholomorphicPart (X Y : Matrix ι ι ℂ) : HolomorphicPart D X * AntiholomorphicPart D Y = AntiholomorphicPart D Y * HolomorphicPart D X := by
  obtain ⟨c1, c2, c3, c4⟩ := commutator_real_imag_parts h X Y
  have z : (D X * D Y - D Y * D X) + I • (D X * D (I • Y) - D (I • Y) * D X) -
      I • (D (I • X) * D Y - D Y * D (I • X)) + (D (I • X) * D (I • Y) - D (I • Y) * D (I • X)) = 0 := by
    rw [c1, c2, c3, c4]; module
  rw [← sub_eq_zero]
  have : HolomorphicPart D X * AntiholomorphicPart D Y - AntiholomorphicPart D Y * HolomorphicPart D X = (1 / 4 : ℂ) • ((D X * D Y - D Y * D X) + I • (D X * D (I • Y) - D (I • Y) * D X) -
      I • (D (I • X) * D Y - D Y * D (I • X)) + (D (I • X) * D (I • Y) - D (I • Y) * D (I • X))) := by
    simp only [Hm_apply₂, Am_ap, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, add_mul, mul_add, smul_sub, smul_add, smul_smul]
    match_scalars <;> first | ring1 | linear_combination (1 / 4 : ℂ) * I_mul_I | linear_combination (-1 / 4 : ℂ) * I_mul_I
  rw [this, z, smul_zero]
theorem satisfiesGlRelations_holE : SatisfiesGlRelations (holomorphicPartMatrix D) := fun x y a b => by
  simp only [holE_eq_holomorphicPart, Hm_commutator₂ h, single_commutator_single₂, map_sub]
  by_cases e : y = a <;> by_cases f : x = b <;> simp [e, f]
theorem satisfiesGlRelations_antiE : SatisfiesGlRelations (antiholomorphicPartMatrix D) := fun x y a b => by
  simp only [antiE_eq_antiholomorphicPart, antiholomorphicPart_commutator h, single_commutator_single₂, map_sub]
  by_cases e : y = a <;> by_cases f : x = b <;> simp [e, f]
end UnitaryBaseChange.Wt
end
end
section
open Matrix Complex
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.Wt
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Ring A] [Algebra ℂ A]
theorem tr_cm (P Z : Matrix ι ι A) (h : ∀ a b x, P a b * x = x * P a b) : (P * Z).trace = (Z * P).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, h]
  exact Finset.sum_comm
theorem tr_conj {E F : Matrix ι ι A} (m m' : Matrix ι ι ℂ) (h1 : m * m' = 1) (h2 : m' * m = 1)
    (hF : ∀ a b, F a b = ∑ c, ∑ d, (m c a * m' b d) • E c d) (k : ℕ) : (F ^ k).trace = (E ^ k).trace := by
  set P : Matrix ι ι A := mᵀ.map (algebraMap ℂ A)
  set P' : Matrix ι ι A := m'ᵀ.map (algebraMap ℂ A)
  have e1 : P * P' = 1 := by
    have : P * P' = (mᵀ * m'ᵀ).map (algebraMap ℂ A) := (Matrix.map_mul (f := algebraMap ℂ A)).symm
    rw [this, ← transpose_mul, h2, transpose_one, Matrix.map_one _ (map_zero _) (map_one _)]
  have e2 : P' * P = 1 := by
    have : P' * P = (m'ᵀ * mᵀ).map (algebraMap ℂ A) := (Matrix.map_mul (f := algebraMap ℂ A)).symm
    rw [this, ← transpose_mul, h1, transpose_one, Matrix.map_one _ (map_zero _) (map_one _)]
  have eF : F = P * E * P' := by
    ext a b
    simp only [hF, Matrix.mul_apply, Finset.sum_mul, P, P', Matrix.map_apply, transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [Algebra.smul_def, map_mul, mul_assoc, mul_assoc]
    congr 1
    exact Algebra.commutes _ _
  have ek : ∀ k, F ^ k = P * E ^ k * P' := fun k => by
    induction k with
    | zero => simp [e1]
    | succ k ih =>
      rw [pow_succ, ih, eF, pow_succ]
      calc P * E ^ k * P' * (P * E * P') = P * E ^ k * (P' * P) * E * P' := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [e2]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [ek, Matrix.mul_assoc, tr_cm P _ (fun a b x => Algebra.commutes _ x), Matrix.mul_assoc, e2, Matrix.mul_one]
theorem conj_trace_pow_eq {R R' : A} (h2 : R' * R = 1) {E F : Matrix ι ι A} (hF : ∀ a b, R * E a b * R' = F a b)
    (hR : R * R' = 1) (k : ℕ) : R * (E ^ k).trace * R' = (F ^ k).trace := by
  have ent : ∀ k a b, R * (E ^ k) a b * R' = (F ^ k) a b := fun k => by
    induction k with
    | zero =>
      intro a b
      by_cases e : a = b <;> simp [Matrix.one_apply, e, hR]
    | succ k ih =>
      intro a b
      simp only [pow_succ, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← ih, ← hF]
      calc R * ((E ^ k) a c * E c b) * R' = R * (E ^ k) a c * 1 * E c b * R' := by simp only [mul_one, mul_assoc]
        _ = _ := by rw [← h2]; simp only [mul_assoc]
  simp only [Matrix.trace, Matrix.diag, Finset.mul_sum, Finset.sum_mul, ent]
theorem single_conj (g g' : Matrix ι ι ℂ) (a b : ι) :
    g * single a b 1 * g' = ∑ c, ∑ d, (g c a * g' b d) • single c d 1 := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, single_apply, Matrix.mul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_eq_single b, Finset.sum_eq_single a, Finset.sum_eq_single x, Finset.sum_eq_single y] <;> simp +contextual [eq_comm]
variable {D : Matrix ι ι ℂ →ₗ[ℝ] A} {g g' : Matrix ι ι ℂ} {R R' : A}
theorem commute_trace_holE_pow_of_conj (h1 : g * g' = 1) (h2 : g' * g = 1) (hR : R * R' = 1) (hR' : R' * R = 1)
    (c : ∀ X, R * D X * R' = D (g * X * g')) (k : ℕ) : R * ((holomorphicPartMatrix D) ^ k).trace = ((holomorphicPartMatrix D) ^ k).trace * R := by
  have e : ∀ X, R * HolomorphicPart D X * R' = HolomorphicPart D (g * X * g') := fun X => by
    simp only [Hm_apply₂, smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, c]
  have := conj_trace_pow_eq hR' (E := holomorphicPartMatrix D) (F := of fun a b => ∑ c, ∑ d, (g c a * g' b d) • holomorphicPartMatrix D c d) (fun a b => by
    simp only [holE_eq_holomorphicPart, e, single_conj, map_sum, Hm_complex_smul, of_apply]) hR k
  rw [tr_conj g g' h1 h2 (E := holomorphicPartMatrix D) (F := of fun a b => ∑ c, ∑ d, (g c a * g' b d) • holomorphicPartMatrix D c d) (fun a b => rfl)] at this
  calc R * ((holomorphicPartMatrix D) ^ k).trace = R * ((holomorphicPartMatrix D) ^ k).trace * (R' * R) := by rw [hR', mul_one]
    _ = _ := by rw [← mul_assoc, this]
theorem Am_conj (h1 : g * g' = 1) (h2 : g' * g = 1) (hR : R * R' = 1) (hR' : R' * R = 1)
    (c : ∀ X, R * D X * R' = D (g * X * g')) (k : ℕ) : R * ((antiholomorphicPartMatrix D) ^ k).trace = ((antiholomorphicPartMatrix D) ^ k).trace * R := by
  have e : ∀ X, R * AntiholomorphicPart D X * R' = AntiholomorphicPart D (g * X * g') := fun X => by
    simp only [Am_ap, smul_mul_assoc, mul_smul_comm, mul_add, add_mul, c]
  have := conj_trace_pow_eq hR' (E := antiholomorphicPartMatrix D) (F := of fun a b => ∑ c, ∑ d, (g.map (starRingEnd ℂ) c a * g'.map (starRingEnd ℂ) b d) • antiholomorphicPartMatrix D c d) (fun a b => by
    simp only [antiE_eq_antiholomorphicPart, e, single_conj, map_sum, Am_c, of_apply, map_mul, Matrix.map_apply]) hR k
  rw [tr_conj (g.map (starRingEnd ℂ)) (g'.map (starRingEnd ℂ)) (by rw [← Matrix.map_mul, h1]; simp) (by rw [← Matrix.map_mul, h2]; simp)
    (E := antiholomorphicPartMatrix D) (F := of fun a b => ∑ c, ∑ d, (g.map (starRingEnd ℂ) c a * g'.map (starRingEnd ℂ) b d) • antiholomorphicPartMatrix D c d) (fun a b => rfl)] at this
  calc R * ((antiholomorphicPartMatrix D) ^ k).trace = R * ((antiholomorphicPartMatrix D) ^ k).trace * (R' * R) := by rw [hR', mul_one]
    _ = _ := by rw [← mul_assoc, this]
section ipw
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (S : V →ₗ[ℂ] W)
  {E : Matrix ι ι (Module.End ℂ V)} {E' : Matrix ι ι (Module.End ℂ W)}
theorem intertwines_pow_entry (h : ∀ a b v, S (E a b v) = E' a b (S v)) (k : ℕ) : ∀ a b v, S ((E ^ k) a b v) = (E' ^ k) a b (S v) := by
  induction k with
  | zero =>
    intro a b v
    by_cases e : a = b <;> simp [Matrix.one_apply, e]
  | succ k ih =>
    intro a b v
    simp only [pow_succ, Matrix.mul_apply, LinearMap.sum_apply, map_sum, Module.End.mul_apply, ih, h]
theorem intertwine_trace_pow (h : ∀ a b v, S (E a b v) = E' a b (S v)) (k : ℕ) (v : V) : S ((E ^ k).trace v) = (E' ^ k).trace (S v) := by
  simp only [Matrix.trace, Matrix.diag, LinearMap.sum_apply, map_sum, intertwines_pow_entry S h k]
end ipw
theorem intertwines_holE {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (S : V →ₗ[ℂ] W)
    {D : Matrix ι ι ℂ →ₗ[ℝ] Module.End ℂ V} {D' : Matrix ι ι ℂ →ₗ[ℝ] Module.End ℂ W}
    (h : ∀ X v, S (D X v) = D' X (S v)) (a b) (v) : S (holomorphicPartMatrix D a b v) = holomorphicPartMatrix D' a b (S v) := by
  simp [holomorphicPartMatrix, h]
theorem intertwines_antiE {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (S : V →ₗ[ℂ] W)
    {D : Matrix ι ι ℂ →ₗ[ℝ] Module.End ℂ V} {D' : Matrix ι ι ℂ →ₗ[ℝ] Module.End ℂ W}
    (h : ∀ X v, S (D X v) = D' X (S v)) (a b) (v) : S (antiholomorphicPartMatrix D a b v) = antiholomorphicPartMatrix D' a b (S v) := by
  simp [antiholomorphicPartMatrix, h]
def reR {V : Type} [AddCommGroup V] [Module ℂ V] (f : Matrix ι ι ℂ → Module.End ℂ V) (ha : ∀ X Y, f (X + Y) = f X + f Y)
    (hs : ∀ (r : ℝ) X, f (r • X) = (r : ℂ) • f X) : Matrix ι ι ℂ →ₗ[ℝ] Module.End ℂ V where
  toFun := f
  map_add' := ha
  map_smul' r X := by rw [hs]; rfl
end UnitaryBaseChange.Wt
end
end
section
open Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.Wt
def ProdOneSubMulX₂ (N : Multiset ℂ) : ℂ[X] := (N.map fun c => 1 - C c * X).prod
def ProdXSubC₂ (N : Multiset ℂ) : ℂ[X] := (N.map fun c => X - C c).prod
theorem eval_QM_eq_pow_mul_eval_PM_inv (N : Multiset ℂ) {z : ℂ} (hz : z ≠ 0) : (ProdXSubC₂ N).eval z = z ^ N.card * (ProdOneSubMulX₂ N).eval z⁻¹ := by
  induction N using Multiset.induction_on with
  | empty => simp [ProdXSubC₂, ProdOneSubMulX₂]
  | cons c N ih =>
    have e : ∀ (a : ℂ[X]), True := fun _ => trivial
    simp only [ProdXSubC₂, ProdOneSubMulX₂, Multiset.map_cons, Multiset.prod_cons, eval_mul, Multiset.card_cons] at ih ⊢
    rw [ih, pow_succ]
    simp only [eval_sub, eval_X, eval_C, eval_one, eval_mul]
    field_simp
theorem eq_of_PM_eq_of_card_eq {N N' : Multiset ℂ} (h : ProdOneSubMulX₂ N = ProdOneSubMulX₂ N') (c : N.card = N'.card) : N = N' := by
  have e : ProdXSubC₂ N = ProdXSubC₂ N' := Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono (s := {z : ℂ | z ≠ 0})
    (fun z hz => by simp only [Set.mem_setOf_eq]; rw [eval_QM_eq_pow_mul_eval_PM_inv N hz, eval_QM_eq_pow_mul_eval_PM_inv N' hz, h, c]) (Set.Finite.infinite_compl (Set.finite_singleton 0)))
  have := congrArg Polynomial.roots e
  simpa [ProdXSubC₂, Polynomial.roots_multiset_prod_X_sub_C] using this
theorem shift_inj {M M' : Multiset ℂ} (h : M.map (· + 1) + M' = M'.map (· + 1) + M) : M = M' := by
  have cnt : ∀ z : ℂ, (M.count (z + 1) : ℤ) - M'.count (z + 1) = (M.count z : ℤ) - M'.count z := fun z => by
    have := congrArg (Multiset.count (z + 1)) h
    rw [Multiset.count_add, Multiset.count_add, Multiset.count_map_eq_count' _ _ (add_left_injective 1) z,
      Multiset.count_map_eq_count' _ _ (add_left_injective 1) z] at this
    omega
  have it : ∀ (k : ℕ) (z : ℂ), (M.count (z + k) : ℤ) - M'.count (z + k) = (M.count z : ℤ) - M'.count z := fun k z => by
    induction k with
    | zero => simp
    | succ k ih => rw [← ih, ← cnt (z + k)]; push_cast; rw [add_assoc]
  refine Multiset.ext.2 fun z => ?_
  have inf : Set.Infinite (Set.range fun k : ℕ => z + k) := Set.infinite_range_of_injective fun a b e => by
    simpa using e
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := inf.exists_notMem_finset (M + M').toFinset
  have h0 : (M + M').count (z + k) = 0 := Multiset.count_eq_zero_of_notMem (by simpa using hk)
  rw [Multiset.count_add] at h0
  have := it k z
  omega
open PowerSeries in
theorem mk_inv (c : ℂ) : (PowerSeries.mk fun j => c ^ j) * (1 - PowerSeries.C c * PowerSeries.X) = 1 := UnitaryWhittaker.Hs.mk_one_pow_mul c
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def PerelomovPopovSeries₂ (lam : ι → ℂ) : PowerSeries ℂ := ∏ i, (1 - PowerSeries.C (lam i + ((Fintype.card ι : ℂ) + 1) / 2) * PowerSeries.X) *
    PowerSeries.mk fun j => (lam i + ((Fintype.card ι : ℂ) - 1) / 2) ^ j
theorem coeff_zero_GS (lam : ι → ℂ) : PowerSeries.coeff 0 (PerelomovPopovSeries₂ lam) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PerelomovPopovSeries₂, map_prod]
  simp
theorem GS_eq_of_powerSum_eq {lam lam' : ι → ℂ} (h : ∀ m, UnitaryWhittaker.pp lam m = UnitaryWhittaker.pp lam' m) : PerelomovPopovSeries₂ lam = PerelomovPopovSeries₂ lam' := by
  ext k
  cases k with
  | zero => rw [coeff_zero_GS, coeff_zero_GS]
  | succ k => exact neg_injective (h k)
theorem multiset_eq_of_powerSum_eq₃ {lam lam' : ι → ℂ} (h : ∀ m, UnitaryWhittaker.pp lam m = UnitaryWhittaker.pp lam' m) :
    Finset.univ.val.map lam = Finset.univ.val.map lam' := by
  set δ : ℂ := ((Fintype.card ι : ℂ) - 1) / 2
  set M := Finset.univ.val.map fun i => lam i + δ
  set M' := Finset.univ.val.map fun i => lam' i + δ
  have key : ∀ l : ι → ℂ, (PerelomovPopovSeries₂ l) * ((ProdOneSubMulX₂ (Finset.univ.val.map fun i => l i + δ) : ℂ[X]) : PowerSeries ℂ) =
      ((ProdOneSubMulX₂ ((Finset.univ.val.map fun i => l i + δ).map (· + 1)) : ℂ[X]) : PowerSeries ℂ) := fun l => by
    simp only [ProdOneSubMulX₂, Multiset.map_map, Function.comp_def, PerelomovPopovSeries₂]
    rw [show ∀ f : ι → ℂ[X], (Multiset.map f Finset.univ.val).prod = ∏ i, f i from fun _ => rfl,
      show ∀ f : ι → ℂ[X], (Multiset.map f Finset.univ.val).prod = ∏ i, f i from fun _ => rfl]
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod, map_prod,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_X]
    rw [mul_assoc, mk_inv, mul_one]
    congr 3
    simp only [δ]; ring
  have e := GS_eq_of_powerSum_eq h
  have eq : ProdOneSubMulX₂ (M.map (· + 1) + M') = ProdOneSubMulX₂ (M'.map (· + 1) + M) := by
    apply Polynomial.coe_injective
    simp only [ProdOneSubMulX₂, Multiset.map_add, Multiset.prod_add, Polynomial.coe_mul]
    have k1 := key lam
    have k2 := key lam'
    simp only [ProdOneSubMulX₂] at k1 k2
    rw [← k1, ← k2, e]; ring
  have := shift_inj (eq_of_PM_eq_of_card_eq eq (by simp [M, M', add_comm]))
  have e2 := congrArg (Multiset.map (· - δ)) this
  simpa [M, M', Multiset.map_map, Function.comp_def] using e2
end UnitaryBaseChange.Wt
end
end
