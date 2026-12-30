import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.Defs

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
variable {S : Type} [CommRing S] {Z : ℕ → S → Prop}

theorem IsSz.zero (h : IsSz Z) (s) : Z s 0 := by
  have := h.sum (∅ : Finset Unit) (fun _ => 0) (fun _ => 0) s 0 (by simp) (by simp)
  simpa using this
theorem IsSz.neg (h : IsSz Z) {s f} (hf : Z s f) : Z s (-f) := by
  have := h.sum ({()} : Finset Unit) (fun _ => -1) (fun _ => f) s 0 (fun _ _ => hf) (by simp)
  simpa using this
theorem IsSz.add (h : IsSz Z) {s f f'} (hf : Z s f) (hf' : Z s f') : Z (s + 1) (f + f') := by
  have := h.sum (Finset.univ : Finset Bool) (fun _ => 1) (fun b => if b then f else f') s 1
    (by intro b _; cases b <;> simp [hf, hf']) (by norm_num [Fintype.sum_bool])
  simpa [Fintype.sum_bool] using this
theorem IsSz.pow (h : IsSz Z) {s f} (hf : Z s f) (k : ℕ) : Z (s * k) (f ^ k) := by
  induction k with
  | zero => simpa using h.one
  | succ k ih => rw [pow_succ, mul_add, mul_one]; exact h.mul ih hf
theorem IsSz.prod (h : IsSz Z) {J : Type} (A : Finset J) (s : J → ℕ) (f : J → S) (hf : ∀ j ∈ A, Z (s j) (f j)) :
    Z (∑ j ∈ A, s j) (∏ j ∈ A, f j) := by
  induction A using Finset.cons_induction with
  | empty => simpa using h.one
  | cons a B ha ih =>
    rw [Finset.sum_cons, Finset.prod_cons]
    exact h.mul (hf a (by simp)) (ih fun j hj => hf j (by simp [hj]))
theorem IsSz.sum' (h : IsSz Z) {J : Type} (A : Finset J) (f : J → S) (s k : ℕ) (hf : ∀ j ∈ A, Z s (f j)) (hk : A.card ≤ 2 ^ k) :
    Z (s + k) (∑ j ∈ A, f j) := by
  have := h.sum A (fun _ => 1) f s k hf (by simp; exact_mod_cast hk)
  simpa using this
theorem IsSz.aeval (h : IsSz Z) {V : Type} (w : V → S) {s D k : ℕ} (hw : ∀ a, Z s (w a)) (Q : MvPolynomial V ℤ)
    (hD : Q.totalDegree ≤ D) (hk : l1 Q ≤ 2 ^ k) : Z (s * D + k) (MvPolynomial.aeval w Q) := by
  have hQ : MvPolynomial.aeval w Q = ∑ μ ∈ Q.support, Q.coeff μ • ∏ a ∈ μ.support, w a ^ μ a := by
    conv_lhs => rw [Q.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [MvPolynomial.aeval_monomial, Finsupp.prod, zsmul_eq_mul]
    simp
  rw [hQ]
  refine h.sum Q.support (fun μ => Q.coeff μ) (fun μ => ∏ a ∈ μ.support, w a ^ μ a) (s * D) k (fun μ hμ => ?_) hk
  refine h.mono (h.prod μ.support (fun a => s * μ a) _ fun a _ => h.pow (hw a) _) ?_
  calc ∑ a ∈ μ.support, s * μ a = s * ∑ a ∈ μ.support, μ a := by rw [Finset.mul_sum]
    _ ≤ s * D := Nat.mul_le_mul_left _ ((MvPolynomial.le_totalDegree hμ).trans hD)

theorem l1Norm_nonneg {V : Type} (P : MvPolynomial V ℤ) : 0 ≤ l1 P :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _
theorem l1Norm_eq_sum_of_support_subset {V : Type} (P : MvPolynomial V ℤ) (U : Finset (V →₀ ℕ)) (hU : P.support ⊆ U) :
    l1 P = ∑ μ ∈ U, |P.coeff μ| := by
  unfold l1
  refine Finset.sum_subset hU fun μ _ hμ => ?_
  rw [MvPolynomial.notMem_support_iff.mp hμ, abs_zero]
theorem l1Norm_add_le₂ {V : Type} (P Q : MvPolynomial V ℤ) : l1 (P + Q) ≤ l1 P + l1 Q := by
  classical
  rw [l1Norm_eq_sum_of_support_subset (P + Q) (P.support ∪ Q.support) MvPolynomial.support_add,
    l1Norm_eq_sum_of_support_subset P (P.support ∪ Q.support) Finset.subset_union_left,
    l1Norm_eq_sum_of_support_subset Q (P.support ∪ Q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun μ _ => by rw [MvPolynomial.coeff_add]; exact abs_add_le _ _
theorem l1Norm_sum_le₂ {V J : Type} (A : Finset J) (F : J → MvPolynomial V ℤ) :
    l1 (∑ j ∈ A, F j) ≤ ∑ j ∈ A, l1 (F j) := by
  induction A using Finset.cons_induction with
  | empty => simp [l1]
  | cons a A ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (l1Norm_add_le₂ _ _).trans (add_le_add le_rfl ih)
theorem l1Norm_monomial₂ {V : Type} (μ : V →₀ ℕ) (c : ℤ) : l1 (MvPolynomial.monomial μ c) = |c| := by
  classical
  rw [l1Norm_eq_sum_of_support_subset _ {μ} MvPolynomial.support_monomial_subset]
  simp
theorem l1Norm_mul_le₂ {V : Type} (P Q : MvPolynomial V ℤ) : l1 (P * Q) ≤ l1 P * l1 Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (l1Norm_sum_le₂ _ _).trans ?_
  show _ ≤ (∑ μ ∈ P.support, |P.coeff μ|) * (∑ ν ∈ Q.support, |Q.coeff ν|)
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun μ _ => (l1Norm_sum_le₂ _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
  exact le_of_eq (by rw [MvPolynomial.monomial_mul_monomial, l1Norm_monomial₂, abs_mul])
theorem l1Norm_pderiv_le₂ {V : Type} (b : V) (Q : MvPolynomial V ℤ) :
    l1 (MvPolynomial.pderiv b Q) ≤ Q.totalDegree * l1 Q := by
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  refine (l1Norm_sum_le₂ _ _).trans ?_
  show _ ≤ (Q.totalDegree : ℤ) * ∑ μ ∈ Q.support, |Q.coeff μ|
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun μ hμ => ?_
  rw [MvPolynomial.pderiv_monomial, l1Norm_monomial₂, abs_mul, mul_comm (Q.totalDegree : ℤ)]
  have h1 : μ b ≤ Q.totalDegree :=
    (MvPolynomial.monomial_le_degreeOf b hμ).trans (MvPolynomial.degreeOf_le_totalDegree Q b)
  have h2 : |((μ b : ℕ) : ℤ)| ≤ Q.totalDegree := by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast h1
  exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
theorem totalDegree_pderiv_le_totalDegree {V : Type} (b : V) (Q : MvPolynomial V ℤ) :
    (MvPolynomial.pderiv b Q).totalDegree ≤ Q.totalDegree := by
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun μ hμ => ?_
  rw [MvPolynomial.pderiv_monomial]
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans (le_trans ?_ (MvPolynomial.le_totalDegree hμ))
  have h : Finsupp.degree (μ - Finsupp.single b 1) ≤ Finsupp.degree μ := Finsupp.degree_mono tsub_le_self
  exact h

theorem aeval_int_mem_subring {V T : Type} [CommRing T] (A : Subring T) (w : V → T) (hw : ∀ a, w a ∈ A)
    (Q : MvPolynomial V ℤ) : MvPolynomial.aeval w Q ∈ A := by
  induction Q using MvPolynomial.induction_on with
  | C c => simpa using A.intCast_mem c
  | add p q hp hq => rw [map_add]; exact A.add_mem hp hq
  | mul_X p b hp => rw [map_mul, MvPolynomial.aeval_X]; exact A.mul_mem hp (hw b)
theorem derivation_aeval_eq_sum_pderiv₄ {V : Type} [Fintype V] {T : Type} [CommRing T] (A : Subring T) (d : T → T) (w : V → T)
    (hw : ∀ a, w a ∈ A)
    (hd : ∀ f ∈ A, ∀ f' ∈ A, d (f + f') = d f + d f' ∧ d (f * f') = d f * f' + f * d f')
    (Q : MvPolynomial V ℤ) :
    d (MvPolynomial.aeval w Q) = ∑ b, MvPolynomial.aeval w (MvPolynomial.pderiv b Q) * d (w b) := by
  classical
  have h0 : d 0 = 0 := by simpa using (hd 0 A.zero_mem 0 A.zero_mem).1
  have h1 : d 1 = 0 := by simpa using (hd 1 A.one_mem 1 A.one_mem).2
  have hC : ∀ c : ℤ, d (c : T) = 0 := by
    intro c
    let D : A →+ T := { toFun := fun x => d x, map_zero' := by simpa using h0,
                        map_add' := fun x y => by simpa using (hd x x.2 y y.2).1 }
    have e1 : D (c • 1) = c • D 1 := map_zsmul D c 1
    have e2 : D 1 = 0 := by simpa [D] using h1
    have e3 : D (c • 1) = d (c : T) := by simp [D]
    rw [← e3, e1, e2, smul_zero]
  induction Q using MvPolynomial.induction_on with
  | C c => simp [hC]
  | add p q hp hq =>
    rw [map_add, (hd _ (aeval_int_mem_subring A w hw p) _ (aeval_int_mem_subring A w hw q)).1, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_add, map_add, add_mul]
  | mul_X p c hp =>
    have hpA := aeval_int_mem_subring A w hw p
    rw [map_mul, MvPolynomial.aeval_X, (hd _ hpA _ (hw c)).2, hp, Finset.sum_mul]
    have e : ∀ b, MvPolynomial.aeval w (MvPolynomial.pderiv b (p * MvPolynomial.X c)) * d (w b)
        = MvPolynomial.aeval w (MvPolynomial.pderiv b p) * d (w b) * w c
          + if b = c then MvPolynomial.aeval w p * d (w c) else 0 := by
      intro b
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul, map_mul, MvPolynomial.aeval_X,
        Pi.single_apply]
      by_cases hb : b = c
      · subst hb; rw [if_pos rfl, if_pos rfl, map_one]; ring
      · rw [if_neg (Ne.symm hb), if_neg hb, map_zero]; ring
    simp only [e, Finset.sum_add_distrib]
    simp
def IteratedDerivativePolynomial {I V : Type} [Fintype V] (P : I → V → MvPolynomial V ℤ) (a : V) (L : List I) : MvPolynomial V ℤ :=
  L.foldr (fun k Q => ∑ b, P k b * MvPolynomial.pderiv b Q) (MvPolynomial.X a)
theorem totalDegree_iteratedDerivativePolynomial_le {I V : Type} [Fintype V] (P : I → V → MvPolynomial V ℤ) (a : V) (dP : ℕ)
    (hdeg : ∀ k b, (P k b).totalDegree ≤ dP) (L : List I) :
    (IteratedDerivativePolynomial P a L).totalDegree ≤ 1 + dP * L.length := by
  induction L with
  | nil => simp [IteratedDerivativePolynomial]
  | cons k L ih =>
    show (∑ b, P k b * MvPolynomial.pderiv b (IteratedDerivativePolynomial P a L)).totalDegree ≤ 1 + dP * (L.length + 1)
    refine MvPolynomial.totalDegree_finsetSum_le fun b _ => (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 := hdeg k b
    have h2 := (totalDegree_pderiv_le_totalDegree b (IteratedDerivativePolynomial P a L)).trans ih
    rw [Nat.mul_add, Nat.mul_one]
    omega

theorem l1Norm_iteratedDerivativePolynomial_le {I V : Type} [Fintype V] (P : I → V → MvPolynomial V ℤ) (a : V) (dP M : ℕ)
    (hdeg : ∀ k b, (P k b).totalDegree ≤ dP) (hl1 : ∀ k, ∑ b, l1 (P k b) ≤ (M : ℤ)) (L : List I) :
    l1 (IteratedDerivativePolynomial P a L) ≤ (((M * (1 + dP * L.length)) ^ L.length : ℕ) : ℤ) := by
  induction L with
  | nil =>
    show l1 (MvPolynomial.X a : MvPolynomial V ℤ) ≤ _
    rw [MvPolynomial.X, l1Norm_monomial₂]; simp
  | cons k L ih =>
    show l1 (∑ b, P k b * MvPolynomial.pderiv b (IteratedDerivativePolynomial P a L)) ≤
      (((M * (1 + dP * (L.length + 1))) ^ (L.length + 1) : ℕ) : ℤ)
    have hd := totalDegree_iteratedDerivativePolynomial_le P a dP hdeg L
    have h0 := l1Norm_nonneg (IteratedDerivativePolynomial P a L)
    have hT : M * ((1 + dP * L.length) * (M * (1 + dP * L.length)) ^ L.length) ≤
        (M * (1 + dP * (L.length + 1))) ^ (L.length + 1) := by
      calc M * ((1 + dP * L.length) * (M * (1 + dP * L.length)) ^ L.length)
          = (M * (1 + dP * L.length)) ^ (L.length + 1) := by ring
        _ ≤ _ := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by nlinarith)) _
    calc l1 (∑ b, P k b * MvPolynomial.pderiv b (IteratedDerivativePolynomial P a L))
        ≤ ∑ b, l1 (P k b) * ((IteratedDerivativePolynomial P a L).totalDegree * l1 (IteratedDerivativePolynomial P a L)) :=
          (l1Norm_sum_le₂ _ _).trans (Finset.sum_le_sum fun b _ => (l1Norm_mul_le₂ _ _).trans
            (mul_le_mul_of_nonneg_left (l1Norm_pderiv_le₂ b _) (l1Norm_nonneg _)))
      _ = (∑ b, l1 (P k b)) * ((IteratedDerivativePolynomial P a L).totalDegree * l1 (IteratedDerivativePolynomial P a L)) := by rw [Finset.sum_mul]
      _ ≤ (M : ℤ) * (((1 + dP * L.length : ℕ) : ℤ) * (((M * (1 + dP * L.length)) ^ L.length : ℕ) : ℤ)) :=
          mul_le_mul (hl1 k) (mul_le_mul (by exact_mod_cast hd) ih h0 (Int.natCast_nonneg _))
            (mul_nonneg (Int.natCast_nonneg _) h0) (Int.natCast_nonneg _)
      _ ≤ _ := by exact_mod_cast hT
theorem mul_pow_le_two_pow_mul_log (M dP n B : ℕ) (hB : B = (M + 1) * (dP + 1)) :
    (M * (1 + dP * n)) ^ n ≤ 2 ^ ((dP + B + 2) * n * Nat.log 2 (n + 2)) := by
  have hl : 0 < Nat.log 2 (n + 2) := Nat.log_pos (by norm_num) (by omega)
  have h4 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n + 2)
  have h2 : M * (1 + dP * n) ≤ B * (n + 2) := by
    subst hB
    calc M * (1 + dP * n) ≤ (M + 1) * ((dP + 1) * (n + 2)) :=
          Nat.mul_le_mul (Nat.le_succ M) (by nlinarith)
      _ = (M + 1) * (dP + 1) * (n + 2) := by ring
  have h3 : B < 2 ^ B := Nat.lt_two_pow_self
  generalize Nat.log 2 (n + 2) = l at hl h4 ⊢
  have hT : M * (1 + dP * n) ≤ 2 ^ ((B + 2) * l) := by
    calc M * (1 + dP * n) ≤ B * (n + 2) := h2
      _ ≤ 2 ^ (B * l) * 2 ^ (2 * l) :=
          Nat.mul_le_mul (h3.le.trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith)))
            (h4.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
      _ = 2 ^ ((B + 2) * l) := by rw [← pow_add]; congr 1; ring
  calc (M * (1 + dP * n)) ^ n ≤ (2 ^ ((B + 2) * l)) ^ n := Nat.pow_le_pow_left hT n
    _ = 2 ^ ((B + 2) * l * n) := by rw [← pow_mul]
    _ ≤ 2 ^ ((dP + B + 2) * n * l) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        rw [show (dP + B + 2) * n * l = (B + 2) * l * n + dP * n * l by ring]
        exact Nat.le_add_right _ _

theorem poly_rec {I V : Type} [Finite I] [Finite V] (P : I → V → MvPolynomial V ℤ) : ∃ C : ℕ, ∀ (L : List I) (a : V),
    ∃ Q : MvPolynomial V ℤ, Q.totalDegree ≤ 1 + C * L.length ∧ l1 Q ≤ 2 ^ (C * L.length * Nat.log 2 (L.length + 2)) ∧
      ∀ (S : Type) [CommRing S] (A : Subring S) (δ : I → S → S) (w : V → S), (∀ a, w a ∈ A) →
        (∀ k, ∀ f ∈ A, ∀ f' ∈ A, δ k (f + f') = δ k f + δ k f' ∧ δ k (f * f') = δ k f * f' + f * δ k f') →
        (∀ k a, δ k (w a) = MvPolynomial.aeval w (P k a)) → L.foldr δ (w a) = MvPolynomial.aeval w Q := by
  classical
  haveI := Fintype.ofFinite I
  haveI := Fintype.ofFinite V
  obtain ⟨dP, hdeg⟩ : ∃ dP : ℕ, ∀ k b, (P k b).totalDegree ≤ dP :=
    ⟨Finset.univ.sup fun x : I × V => (P x.1 x.2).totalDegree, fun k b =>
      Finset.le_sup (f := fun x : I × V => (P x.1 x.2).totalDegree) (Finset.mem_univ (k, b))⟩
  obtain ⟨M, hl1⟩ : ∃ M : ℕ, ∀ k, ∑ b, l1 (P k b) ≤ (M : ℤ) := by
    refine ⟨∑ k, (∑ b, l1 (P k b)).toNat, fun k => (Int.self_le_toNat _).trans ?_⟩
    exact_mod_cast Finset.single_le_sum (f := fun k => (∑ b, l1 (P k b)).toNat)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  refine ⟨dP + (M + 1) * (dP + 1) + 2, fun L a => ⟨IteratedDerivativePolynomial P a L, ?_, ?_, ?_⟩⟩
  · refine (totalDegree_iteratedDerivativePolynomial_le P a dP hdeg L).trans ?_
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  · refine (l1Norm_iteratedDerivativePolynomial_le P a dP M hdeg hl1 L).trans ?_
    exact_mod_cast mul_pow_le_two_pow_mul_log M dP L.length _ rfl
  · intro S _ A δ w hw hd hP
    induction L with
    | nil => simp [IteratedDerivativePolynomial]
    | cons k L ih =>
      rw [List.foldr_cons, ih]
      show δ k _ = MvPolynomial.aeval w (∑ b, P k b * MvPolynomial.pderiv b (IteratedDerivativePolynomial P a L))
      rw [derivation_aeval_eq_sum_pderiv₄ A (δ k) w hw (hd k), map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hP, map_mul, mul_comm]

end MumfordTateTateForms.LG
