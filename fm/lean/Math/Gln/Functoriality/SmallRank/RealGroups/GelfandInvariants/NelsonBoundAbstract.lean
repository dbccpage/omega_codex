import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous
open scoped InnerProductSpace
open Sum
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.NelsonBound
variable {ι κ : Type} [Fintype ι] [Fintype κ]
structure Op (f : κ → ι ⊕ κ → ι ⊕ κ → ℂ) (τ : ℂ) (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U] where
  Z : ι ⊕ κ → Module.End ℂ U
  T : Module.End ℂ U
  skew : ∀ i (u v : U), ⟪Z (inl i) u, v⟫_ℂ = -⟪u, Z (inl i) v⟫_ℂ
  br : ∀ a b u, Z (inr a) (Z b u) = Z b (Z (inr a) u) + ∑ b', f a b b' • Z b' u
  comm : ∀ b u, Z b (T u) = T (Z b u)
  cas : ∀ u, T u = τ • u - (∑ i, Z (inl i) (Z (inl i) u) - ∑ a, Z (inr a) (Z (inr a) u))
variable {f : κ → ι ⊕ κ → ι ⊕ κ → ℂ} {τ : ℂ} {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  {J : Type} [Fintype J]
def Cl (O : Op f τ U) (A : κ → Matrix J J ℂ) (c : J → U) : Prop :=
  ∀ a p, O.Z (inr a) (c p) = ∑ q, A a p q • c q
def q (c : J → U) : ℝ := ∑ p, ‖c p‖
theorem q_nn (c : J → U) : 0 ≤ q c := Finset.sum_nonneg fun _ _ => norm_nonneg _
theorem le_q (c : J → U) (p) : ‖c p‖ ≤ q c :=
  Finset.single_le_sum (f := fun p => ‖c p‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ p)
theorem norm_sum_smul_le_mul_of_sum_norm_le (B : J → ℂ) (c : J → U) {M D : ℝ} (h : ∑ q, ‖B q‖ ≤ M) (hc : ∀ q, ‖c q‖ ≤ D) (hD : 0 ≤ D) :
    ‖∑ q, B q • c q‖ ≤ M * D := by
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ q, ‖B q‖ * D := Finset.sum_le_sum fun q _ => by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hc q) (norm_nonneg _)
    _ = (∑ q, ‖B q‖) * D := by rw [Finset.sum_mul]
    _ ≤ M * D := mul_le_mul_of_nonneg_right h hD
theorem Cl.T {O : Op f τ U} {A : κ → Matrix J J ℂ} {c : J → U} (h : Cl O A c) : Cl O A fun p => O.T (c p) := fun a p => by
  rw [O.comm, h a p, map_sum]; simp
theorem Cl.isMatrixEquivariantTuple_pow {O : Op f τ U} {A : κ → Matrix J J ℂ} {c : J → U} (h : Cl O A c) (j : ℕ) :
    Cl O A fun p => (O.T ^ j) (c p) := by
  induction j with
  | zero => simpa using h
  | succ j ih => simpa only [pow_succ', Module.End.mul_apply] using ih.T
theorem T_pow_apply_Z_comm (O : Op f τ U) (j : ℕ) (b) (u : U) : (O.T ^ j) (O.Z b u) = O.Z b ((O.T ^ j) u) := by
  induction j generalizing u with
  | zero => simp
  | succ j ih => simp only [pow_succ', Module.End.mul_apply, ih, O.comm]
def gr (O : Op f τ U) (c : J → U) (x : (ι ⊕ κ) × J) : U := O.Z x.1 (c x.2)
open Classical in
def dA (f : κ → ι ⊕ κ → ι ⊕ κ → ℂ) (A : κ → Matrix J J ℂ) (a : κ) : Matrix ((ι ⊕ κ) × J) ((ι ⊕ κ) × J) ℂ :=
  fun x y => (if x.1 = y.1 then A a x.2 y.2 else 0) + (if x.2 = y.2 then f a x.1 y.1 else 0)
theorem Cl.gr {O : Op f τ U} {A : κ → Matrix J J ℂ} {c : J → U} (h : Cl O A c) : Cl O (dA f A) (gr O c) := by
  classical
  rintro a ⟨b, p⟩
  simp only [TwistedTraceFormula.NelsonBound.gr, dA, add_smul, Finset.sum_add_distrib, O.br, h a p, map_sum, map_smul]
  simp only [Fintype.sum_prod_type, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  congr 1
  rw [Finset.sum_comm]
  simp
theorem first (f : κ → ι ⊕ κ → ι ⊕ κ → ℂ) (τ : ℂ) (A : κ → Matrix J J ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : Type) [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] (O : Op f τ U) (e : J → U), Cl O A e → ∀ b p,
      ‖O.Z b (e p)‖ ≤ C * (q e + q fun p => O.T (e p)) := by
  set M : ℝ := ∑ a, ∑ p, ∑ q, ‖A a p q‖ with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hA : ∀ a p, ∑ q, ‖A a p q‖ ≤ M := fun a p =>
    (Finset.single_le_sum (f := fun p => ∑ q, ‖A a p q‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ p)).trans
      (Finset.single_le_sum (f := fun a => ∑ p, ∑ q, ‖A a p q‖) (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a))
  set B : ℝ := ‖τ‖ + Fintype.card κ * (M * M) with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨1 + B + M, by positivity, fun U _ _ O e he b p => ?_⟩
  have hq := q_nn e
  have ht := q_nn fun p => O.T (e p)
  have hx : ∀ a p, ‖O.Z (inr a) (e p)‖ ≤ M * q e := fun a p => by
    rw [he a p]; exact norm_sum_smul_le_mul_of_sum_norm_le _ _ (hA a p) (le_q e) hq
  have hxx : ∀ a p, ‖O.Z (inr a) (O.Z (inr a) (e p))‖ ≤ M * (M * q e) := fun a p => by
    rw [he a p, map_sum]
    simp only [map_smul]
    exact norm_sum_smul_le_mul_of_sum_norm_le _ _ (hA a p) (fun q => hx a q) (by positivity)
  have hy : ‖∑ i, O.Z (inl i) (O.Z (inl i) (e p))‖ ≤ B * q e + q fun p => O.T (e p) := by
    have e1 : ∑ i, O.Z (inl i) (O.Z (inl i) (e p)) =
        τ • e p - O.T (e p) + ∑ a, O.Z (inr a) (O.Z (inr a) (e p)) := by rw [O.cas]; abel
    rw [e1]
    have h1 : ‖∑ a, O.Z (inr a) (O.Z (inr a) (e p))‖ ≤ Fintype.card κ * (M * (M * q e)) := by
      refine (norm_sum_le _ _).trans ?_
      simpa using Finset.sum_le_sum (s := Finset.univ) fun a _ => hxx a p
    have h2 : ‖τ • e p‖ ≤ ‖τ‖ * q e := by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (le_q e p) (norm_nonneg _)
    have h3 := le_q (fun p => O.T (e p)) p
    have h4 := norm_add_le (τ • e p - O.T (e p)) (∑ a, O.Z (inr a) (O.Z (inr a) (e p)))
    have h5 := norm_sub_le (τ • e p) (O.T (e p))
    rw [hB]; nlinarith
  rcases b with i | a
  · have hs : ∑ i, ‖O.Z (inl i) (e p)‖ ^ 2 ≤ ‖∑ i, O.Z (inl i) (O.Z (inl i) (e p))‖ * ‖e p‖ := by
      have e2 : ⟪∑ i, O.Z (inl i) (O.Z (inl i) (e p)), e p⟫_ℂ = -∑ i, ((‖O.Z (inl i) (e p)‖ ^ 2 : ℝ) : ℂ) := by
        rw [sum_inner, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [O.skew, inner_self_eq_norm_sq_to_K]; simp
      have e3 := norm_inner_le_norm (𝕜 := ℂ) (∑ i, O.Z (inl i) (O.Z (inl i) (e p))) (e p)
      rw [e2, norm_neg, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at e3
      exact e3
    have h1 : ‖O.Z (inl i) (e p)‖ ^ 2 ≤ ∑ i, ‖O.Z (inl i) (e p)‖ ^ 2 :=
      Finset.single_le_sum (f := fun i => ‖O.Z (inl i) (e p)‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
    have h2 := le_q e p
    have h3 : ‖O.Z (inl i) (e p)‖ ^ 2 ≤ ((1 + B + M) * (q e + q fun p => O.T (e p))) ^ 2 := by
      set t := q fun p => O.T (e p)
      have h4 : ‖∑ i, O.Z (inl i) (O.Z (inl i) (e p))‖ * ‖e p‖ ≤ (B * q e + t) * q e :=
        mul_le_mul hy h2 (norm_nonneg _) (by positivity)
      have h5 : (B * q e + t) * q e ≤ ((1 + B + M) * (q e + t)) * ((1 + B + M) * (q e + t)) :=
        mul_le_mul (by nlinarith [mul_nonneg hB0 hq, mul_nonneg hB0 ht, mul_nonneg hM0 hq, mul_nonneg hM0 ht])
          (by nlinarith [mul_nonneg hB0 hq, mul_nonneg hB0 ht, mul_nonneg hM0 hq, mul_nonneg hM0 ht]) hq (by positivity)
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h3
  · refine (hx a p).trans ?_
    nlinarith [mul_nonneg hB0 hq, mul_nonneg hB0 ht, mul_nonneg hM0 ht]
def wd (O : Op f τ U) : List (ι ⊕ κ → ℂ) → Module.End ℂ U
  | [] => 1
  | v :: l => wd O l * ∑ b, v b • O.Z b
def PowerNormSum (O : Op f τ U) (c : J → U) (k : ℕ) : ℝ := ∑ j ∈ Finset.range (k + 1), q fun p => (O.T ^ j) (c p)
theorem Sq_nn (O : Op f τ U) (c : J → U) (k) : 0 ≤ PowerNormSum O c k := Finset.sum_nonneg fun _ _ => q_nn _
theorem main (f : κ → ι ⊕ κ → ι ⊕ κ → ℂ) (τ : ℂ) (Λ : ℝ) (hΛ : 0 ≤ Λ) (k : ℕ) : ∀ (J : Type) [Fintype J] (A : κ → Matrix J J ℂ),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U] (O : Op f τ U) (c : J → U), Cl O A c →
      ∀ l : List (ι ⊕ κ → ℂ), l.length = k → (∀ v ∈ l, ∀ b, ‖v b‖ ≤ Λ) → ∀ p, ‖wd O l (c p)‖ ≤ C * PowerNormSum O c k := by
  induction k with
  | zero =>
    intro J _ A
    refine ⟨1, zero_le_one, fun U _ _ O c _ l hl _ p => ?_⟩
    obtain rfl := List.length_eq_zero_iff.1 hl
    simpa [wd, PowerNormSum] using le_q c p
  | succ k ih =>
    intro J _ A
    obtain ⟨C₁, h1, H₁⟩ := ih ((ι ⊕ κ) × J) (dA f A)
    obtain ⟨C₂, h2, H₂⟩ := first f τ A
    set n : ℝ := Nat.cast (Fintype.card (ι ⊕ κ)) with hn
    set n' : ℝ := Nat.cast (Fintype.card ((ι ⊕ κ) × J)) with hn'
    refine ⟨n * (Λ * (C₁ * (n' * (C₂ * 2)))), by positivity, fun U _ _ O c hc l hl hv p => ?_⟩
    obtain ⟨v, l, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    have hS : PowerNormSum O (gr O c) k ≤ n' * (C₂ * (2 * PowerNormSum O c (k + 1))) := by
      have e : ∀ j, (q fun x => (O.T ^ j) (gr O c x)) ≤ n' * (C₂ * ((q fun p => (O.T ^ j) (c p)) + q fun p => (O.T ^ (j + 1)) (c p))) := fun j => by
        have : ∀ x : (ι ⊕ κ) × J, ‖(O.T ^ j) (gr O c x)‖ ≤ C₂ * ((q fun p => (O.T ^ j) (c p)) + q fun p => (O.T ^ (j + 1)) (c p)) := fun x => by
          have := H₂ U O _ (hc.isMatrixEquivariantTuple_pow j) x.1 x.2
          simp only [pow_succ', Module.End.mul_apply]
          rwa [gr, T_pow_apply_Z_comm]
        simpa [q, hn'] using Finset.sum_le_sum (s := Finset.univ) fun x _ => this x
      have e2 : ∑ j ∈ Finset.range (k + 1), (q fun p => (O.T ^ (j + 1)) (c p)) ≤ PowerNormSum O c (k + 1) := by
        rw [PowerNormSum, Finset.sum_range_succ' _ (k + 1)]
        have := q_nn fun p => (O.T ^ 0) (c p)
        linarith
      have e3 : PowerNormSum O c k ≤ PowerNormSum O c (k + 1) := by
        rw [PowerNormSum, PowerNormSum, Finset.sum_range_succ _ (k + 1)]
        have := q_nn fun p => (O.T ^ (k + 1)) (c p)
        linarith
      calc PowerNormSum O (gr O c) k ≤ ∑ j ∈ Finset.range (k + 1), n' * (C₂ * ((q fun p => (O.T ^ j) (c p)) + q fun p => (O.T ^ (j + 1)) (c p))) :=
            Finset.sum_le_sum fun j _ => e j
        _ = n' * (C₂ * (PowerNormSum O c k + ∑ j ∈ Finset.range (k + 1), (q fun p => (O.T ^ (j + 1)) (c p)))) := by
            simp only [← Finset.mul_sum, Finset.sum_add_distrib, PowerNormSum]
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ h2) (by positivity)
            linarith
    have hw : wd O (v :: l) (c p) = ∑ b, v b • wd O l (gr O c (b, p)) := by
      simp [wd, gr, Module.End.mul_apply, LinearMap.sum_apply, map_sum]
    rw [hw]
    have hb : ∀ b, ‖v b • wd O l (gr O c (b, p))‖ ≤ Λ * (C₁ * (n' * (C₂ * (2 * PowerNormSum O c (k + 1))))) := fun b => by
      rw [norm_smul]
      refine mul_le_mul (hv v (by simp) b) ?_ (norm_nonneg _) hΛ
      refine (H₁ U O _ hc.gr l (by simpa using hl) (fun u hu => hv u (by simp [hu])) _).trans ?_
      exact mul_le_mul_of_nonneg_left hS h1
    have := (norm_sum_le _ _).trans (Finset.sum_le_sum (s := Finset.univ) fun b _ => hb b)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    refine this.trans (le_of_eq ?_)
    rw [hn]; ring
end TwistedTraceFormula.NelsonBound
