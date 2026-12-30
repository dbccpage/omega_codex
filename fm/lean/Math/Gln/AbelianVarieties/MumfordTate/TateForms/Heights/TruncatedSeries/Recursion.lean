import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSeries.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.FunctionField.FlatSections
open MvPolynomial NumberField Filter
noncomputable section
namespace MumfordTateTateForms.LU.S
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw

theorem isSize_mvPolynomial_int (W : Type) : IsSz (S := MvPolynomial W ℤ) fun s f => f.totalDegree ≤ s ∧ l1 f ≤ 2 ^ s where
  mono := fun hf hs => ⟨hf.1.trans hs, hf.2.trans (pow_le_pow_right₀ (by norm_num) hs)⟩
  mul := fun hf hf' => ⟨(MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hf.1 hf'.1),
    (l1Norm_mul_le₂ _ _).trans (by rw [pow_add]; exact mul_le_mul hf.2 hf'.2 (l1Norm_nonneg _) (by positivity))⟩
  one := ⟨by simp, by rw [← MvPolynomial.C_1, MvPolynomial.C_apply, l1Norm_monomial₂]; simp⟩
  sum := fun A c f s k hf hc => by
    refine ⟨MvPolynomial.totalDegree_finsetSum_le fun j hj =>
      (MvPolynomial.totalDegree_smul_le _ _).trans ((hf j hj).1.trans (Nat.le_add_right _ _)), ?_⟩
    calc l1 (∑ j ∈ A, c j • f j) ≤ ∑ j ∈ A, l1 (c j • f j) := l1Norm_sum_le₂ _ _
      _ ≤ ∑ j ∈ A, |c j| * 2 ^ s := Finset.sum_le_sum fun j hj => by
          rw [MvPolynomial.smul_eq_C_mul]
          refine (l1Norm_mul_le₂ _ _).trans ?_
          rw [MvPolynomial.C_apply, l1Norm_monomial₂]
          exact mul_le_mul_of_nonneg_left (hf j hj).2 (abs_nonneg _)
      _ = (∑ j ∈ A, |c j|) * 2 ^ s := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 ^ k * 2 ^ s := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = 2 ^ (s + k) := by rw [pow_add]; ring

theorem abs_coeff_le_l1 {W : Type} (f : MvPolynomial W ℤ) (μ : W →₀ ℕ) : |f.coeff μ| ≤ l1 f := by
  by_cases hμ : μ ∈ f.support
  · exact Finset.single_le_sum (f := fun μ => |f.coeff μ|) (fun _ _ => abs_nonneg _) hμ
  · rw [MvPolynomial.notMem_support_iff.mp hμ, abs_zero]; exact l1Norm_nonneg f

theorem aeval_aeval_int {V W R : Type} [CommRing R] (f : W → R) (σ : V → MvPolynomial W ℤ) (Q : MvPolynomial V ℤ) :
    MvPolynomial.aeval f (MvPolynomial.aeval σ Q) = MvPolynomial.aeval (fun v => MvPolynomial.aeval f (σ v)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p v hp => rw [map_mul, map_mul, hp, MvPolynomial.aeval_X, map_mul, MvPolynomial.aeval_X]

def matrixVariableMonomial (n m : ℕ) {g k : ℕ} (sb : (Fin (2 * k) → Fin (g + g)) × (Fin (2 * k) → Fin (g + g))) :
    MvPolynomial (flatSectionVariable n g m) ℤ :=
  ∏ a, MvPolynomial.X (Sum.inr (sb.1 a, sb.2 a))

def monomialChainRuleSystem {n g m : ℕ} (k : ℕ) (P : Fin n → (Fin n × Fin (g + g) × Fin (g + g)) ⊕ Fin m →
    MvPolynomial ((Fin n × Fin (g + g) × Fin (g + g)) ⊕ Fin m) ℤ) (ν : Fin n) :
    flatSectionVariable n g m ⊕ ((Fin (2 * k) → Fin (g + g)) × (Fin (2 * k) → Fin (g + g))) →
      MvPolynomial (flatSectionVariable n g m ⊕ ((Fin (2 * k) → Fin (g + g)) × (Fin (2 * k) → Fin (g + g)))) ℤ :=
  Sum.elim (fun a => MvPolynomial.rename Sum.inl (flatSectionSystem P ν a))
    (fun sb => ∑ b, MvPolynomial.rename Sum.inl (MvPolynomial.pderiv b (matrixVariableMonomial n m sb)) *
      MvPolynomial.rename Sum.inl (flatSectionSystem P ν b))

theorem truncatedSeriesRecursion_holds : S.TruncatedSeriesRecursion := by
  classical
  intro K₀ n g l _ Φ K hΦ hle hfin _ k
  have h : Std Φ K l := ⟨hΦ, hle, hfin⟩
  choose cf hcf using hΦ.conn
  obtain ⟨m, w, P, hw1, hw2, hw3⟩ := reg_sys h (fun q : Fin n × Fin (g + g) × Fin (g + g) =>
    fun τ : Φ.T => (cf q.1 q.2.1 q.2.2).1 τ) (fun q => reg_mem h _)
  obtain ⟨C0, hC0⟩ := poly_rec (monomialChainRuleSystem k P)
  let e := (Fintype.equivFin ((Fin n × Fin (g + g) × Fin (g + g)) ⊕ Fin m)).symm
  refine ⟨_, 2 * C0 + 1, fun i => ⟨w (e i), hw2 _⟩, fun β s => ?_⟩
  have hlen : β.toMultiset.toList.length = β.degree := by
    rw [Multiset.length_toList, Finsupp.card_toMultiset]; rfl
  choose Q0 hQD hQl hQ using fun t : Fin (2 * k) → Fin (g + g) => hC0 β.toMultiset.toList (Sum.inr (s, t))
  let σ : flatSectionVariable n g m ⊕ ((Fin (2 * k) → Fin (g + g)) × (Fin (2 * k) → Fin (g + g))) →
      MvPolynomial (Fin (Fintype.card ((Fin n × Fin (g + g) × Fin (g + g)) ⊕ Fin m))) ℤ :=
    Sum.elim (Sum.elim (fun a => MvPolynomial.X (e.symm a)) fun p => if p.1 = p.2 then 1 else 0)
      fun p => if p.1 = p.2 then 1 else 0
  refine ⟨fun t => MvPolynomial.aeval σ (Q0 t), fun t => ?_, fun v τ => ?_⟩
  · have h1 : ∀ W : Type, (1 : MvPolynomial W ℤ).totalDegree ≤ 1 ∧ l1 (1 : MvPolynomial W ℤ) ≤ 2 ^ 1 :=
      fun W => (isSize_mvPolynomial_int W).mono (isSize_mvPolynomial_int W).one (Nat.zero_le 1)
    have h0 : ∀ W : Type, (0 : MvPolynomial W ℤ).totalDegree ≤ 1 ∧ l1 (0 : MvPolynomial W ℤ) ≤ 2 ^ 1 :=
      fun W => ⟨by simp, by simp [l1]⟩
    have hσ : ∀ a, (σ a).totalDegree ≤ 1 ∧ l1 (σ a) ≤ 2 ^ 1 := by
      rintro ((a | p) | p)
      · refine ⟨(MvPolynomial.totalDegree_X _).le, ?_⟩
        show l1 (MvPolynomial.monomial _ 1) ≤ _
        rw [l1Norm_monomial₂]; norm_num
      · show ((if p.1 = p.2 then 1 else 0 : MvPolynomial _ ℤ)).totalDegree ≤ 1 ∧ l1 (if p.1 = p.2 then 1 else 0 : MvPolynomial _ ℤ) ≤ 2 ^ 1
        split_ifs
        · exact h1 _
        · exact h0 _
      · show ((if p.1 = p.2 then 1 else 0 : MvPolynomial _ ℤ)).totalDegree ≤ 1 ∧ l1 (if p.1 = p.2 then 1 else 0 : MvPolynomial _ ℤ) ≤ 2 ^ 1
        split_ifs
        · exact h1 _
        · exact h0 _
    obtain ⟨hd, hl⟩ := (isSize_mvPolynomial_int _).aeval σ hσ (Q0 t) (hQD t) (hQl t)
    rw [hlen] at hd hl
    have hN : 1 * (1 + C0 * β.degree) + C0 * β.degree * Nat.log 2 (β.degree + 2) ≤
        (2 * C0 + 1) * (β.degree + 1) * Nat.log 2 (β.degree + 2) := by
      have hlg : 1 ≤ Nat.log 2 (β.degree + 2) := Nat.log_pos (by norm_num) (by omega)
      generalize Nat.log 2 (β.degree + 2) = L at *
      generalize β.degree = d
      nlinarith [Nat.mul_le_mul_left (C0 * d) hlg, Nat.zero_le (C0 * L), Nat.zero_le (d * L)]
    exact ⟨hd.trans hN, fun μ => (abs_coeff_le_l1 _ μ).trans (hl.trans (pow_le_pow_right₀ (by norm_num) hN))⟩
  · set M := (Φ.per τ)⁻¹ with hM
    let F : Fin (g + g) × Fin (g + g) → BaseFunction Φ := fun p y => (Φ.per y * M) p.1 p.2
    let Wτ : flatSectionVariable n g m → BaseFunction Φ := Sum.elim w F
    let W2 : flatSectionVariable n g m ⊕ ((Fin (2 * k) → Fin (g + g)) × (Fin (2 * k) → Fin (g + g))) → BaseFunction Φ :=
      Sum.elim Wτ fun sb => MvPolynomial.aeval Wτ (matrixVariableMonomial n m sb)
    have hdec : ∀ p, F p = ∑ t, cst Φ (M t p.2) * fun y : Φ.T => Φ.per y p.1 t := by
      intro p; funext y
      simp only [F, Matrix.mul_apply, Finset.sum_apply, Pi.mul_apply]
      exact Finset.sum_congr rfl fun t _ => by rw [mul_comm]; rfl
    have hpr : ∀ a t, (fun y : Φ.T => Φ.per y a t) ∈ AnalyticFunctionRing hΦ := fun a t => isAnalytic_restrict hΦ (hΦ.an.2.1 a t)
    have han : ∀ v, Wτ v ∈ AnalyticFunctionRing hΦ := by
      rintro (a | p)
      · exact regularSubring_le_analyticSubring hΦ (hw2 a)
      · show F p ∈ AnalyticFunctionRing hΦ
        rw [hdec p]
        exact sum_mem fun t _ => mul_mem (const_mem_analyticSubring hΦ _) (hpr _ _)
    have han2 : ∀ v, W2 v ∈ AnalyticFunctionRing hΦ := by
      rintro (a | sb)
      · exact han a
      · exact aeval_int_mem_subring (AnalyticFunctionRing hΦ) Wτ han _
    have hd : ∀ k', ∀ f ∈ AnalyticFunctionRing hΦ, ∀ f' ∈ AnalyticFunctionRing hΦ, dy Φ (Finsupp.single k' 1) (f + f') =
        dy Φ (Finsupp.single k' 1) f + dy Φ (Finsupp.single k' 1) f' ∧ dy Φ (Finsupp.single k' 1) (f * f') =
        dy Φ (Finsupp.single k' 1) f * f' + f * dy Φ (Finsupp.single k' 1) f' :=
      fun k' f hf f' hf' => ⟨coordDeriv_add hΦ _ hf hf', coordDeriv_single_mul hΦ k' hf hf'⟩
    have hstep : ∀ k' a, dy Φ (Finsupp.single k' 1) (Wτ a) = MvPolynomial.aeval Wτ (flatSectionSystem P k' a) := by
      rintro k' (a | p)
      · simp only [Wτ, flatSectionSystem, Sum.elim_inl, MvPolynomial.aeval_rename, Sum.elim_comp_inl]
        exact hw3 k' a
      · simp only [Wτ, flatSectionSystem, Sum.elim_inr]
        rw [hdec p, coordDeriv_finset_sum hΦ _ _ _ fun t => mul_mem (const_mem_analyticSubring hΦ _) (hpr _ _)]
        have hds : ∀ a t (y : Φ.T), dy Φ (Finsupp.single k' 1) (fun y : Φ.T => Φ.per y a t) y =
            ∑ s, (cf k' a s).1 y * Φ.per y s t := fun a t y =>
          (coordDeriv_single_restrict hΦ k' (fun x => Φ.per x a t) y).trans (hcf k' y y.2 a t)
        funext y
        simp only [coordDeriv_const_mul hΦ, Finset.sum_apply, Pi.mul_apply, constFunction_apply_eq, hds]
        simp only [map_sum, map_mul, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, hw1, Finset.sum_apply,
          Pi.mul_apply, F, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
    have hstep2 : ∀ ν a, dy Φ (Finsupp.single ν 1) (W2 a) = MvPolynomial.aeval W2 (monomialChainRuleSystem k P ν a) := by
      rintro ν (a | sb)
      · simp only [W2, monomialChainRuleSystem, Sum.elim_inl, MvPolynomial.aeval_rename, Sum.elim_comp_inl]
        exact hstep ν a
      · simp only [W2, monomialChainRuleSystem, Sum.elim_inr, map_sum, map_mul, MvPolynomial.aeval_rename, Sum.elim_comp_inl]
        refine (derivation_aeval_eq_sum_pderiv₄ (AnalyticFunctionRing hΦ) (dy Φ (Finsupp.single ν 1)) Wτ han (hd ν) (matrixVariableMonomial n m sb)).trans
          (Finset.sum_congr rfl fun b _ => ?_)
        exact congrArg (MvPolynomial.aeval Wτ (MvPolynomial.pderiv b (matrixVariableMonomial n m sb)) * ·) (hstep ν b)
    have hfold : ∀ t, dy Φ β (W2 (Sum.inr (s, t))) = MvPolynomial.aeval W2 (Q0 t) := by
      intro t
      rw [coordDeriv_eq_foldr_single hΦ β (han2 _)]
      exact hQ t (BaseFunction Φ) (AnalyticFunctionRing hΦ) (fun ν => dy Φ (Finsupp.single ν 1)) W2 han2 hd hstep2
    have hval : ∀ sb (y : Φ.T), W2 (Sum.inr sb) y = ∏ a, (Φ.per y * M) (sb.1 a) (sb.2 a) := by
      intro sb y
      simp only [W2, Sum.elim_inr]
      rw [aeval_int_function_apply]
      simp [matrixVariableMonomial, Wτ, F]
    have hdet : IsUnit (Φ.per τ).det := isUnit_iff_ne_zero.mpr (per_det hΦ τ.2)
    have hI : M * Φ.per τ = 1 := Matrix.nonsing_inv_mul _ hdet
    have hI' : Φ.per τ * M = 1 := Matrix.mul_nonsing_inv _ hdet
    have hfun : (fun y : Φ.T => fl Φ v s y) = ∑ t, cst Φ (fl Φ v t τ) * W2 (Sum.inr (s, t)) := by
      funext y
      simp only [Finset.sum_apply, Pi.mul_apply, constFunction_apply_eq, hval, fl, slotwiseTensorAction]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hp : ∏ a, Φ.per y (s a) (c a) =
          ∑ t : Fin (2 * k) → Fin (g + g), ∏ a, ((Φ.per y * M) (s a) (t a) * Φ.per τ (t a) (c a)) := by
        rw [show (∏ a, Φ.per y (s a) (c a)) = ∏ a, ∑ j, (Φ.per y * M) (s a) j * Φ.per τ j (c a) from
          Finset.prod_congr rfl fun a _ => by rw [← Matrix.mul_apply, Matrix.mul_assoc, hI, Matrix.mul_one]]
        exact Fintype.prod_sum (fun a j => (Φ.per y * M) (s a) j * Φ.per τ j (c a))
      rw [hp, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.prod_mul_distrib]; ring
    rw [hfun, coordDeriv_finset_sum hΦ β Finset.univ (fun t => cst Φ (fl Φ v t τ) * W2 (Sum.inr (s, t)))
      fun t => mul_mem (const_mem_analyticSubring hΦ _) (han2 _)]
    simp only [coordDeriv_const_mul hΦ, Finset.sum_apply, Pi.mul_apply, constFunction_apply_eq]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_comm, hfold t]
    congr 1
    have hsub := congrFun (ringHom_map_aeval_int₂ (RegK Φ K).subtype
      (fun i => (⟨w (e i), hw2 _⟩ : RegK Φ K)) (MvPolynomial.aeval σ (Q0 t))) τ
    calc MvPolynomial.aeval W2 (Q0 t) τ = MvPolynomial.aeval (fun a => W2 a τ) (Q0 t) := aeval_int_function_apply W2 _ τ
      _ = MvPolynomial.aeval (fun a => MvPolynomial.aeval (fun i => w (e i) τ) (σ a)) (Q0 t) := by
          refine congrArg (fun u => MvPolynomial.aeval u (Q0 t)) (funext fun a => ?_)
          rcases a with ((a | p) | sb)
          · simp [W2, Wτ, σ]
          · show F p τ = MvPolynomial.aeval (fun i => w (e i) τ) (if p.1 = p.2 then 1 else 0)
            simp only [F, hI', Matrix.one_apply]
            split_ifs <;> simp
          · rw [hval]
            show _ = MvPolynomial.aeval (fun i => w (e i) τ) (if sb.1 = sb.2 then 1 else 0)
            simp only [hI', Matrix.one_apply]
            by_cases hh : sb.1 = sb.2
            · simp [hh]
            · obtain ⟨a, ha⟩ := Function.ne_iff.mp hh
              rw [if_neg hh, map_zero]
              exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])
      _ = MvPolynomial.aeval (fun i => w (e i) τ) (MvPolynomial.aeval σ (Q0 t)) :=
          (aeval_aeval_int _ σ (Q0 t)).symm
      _ = MvPolynomial.aeval (fun i => w (e i)) (MvPolynomial.aeval σ (Q0 t)) τ := (aeval_int_function_apply _ _ τ).symm
      _ = _ := hsub.symm

end MumfordTateTateForms.LU.S
