import Gln.Functoriality.SmallRank.Statements.SatoTate.SatakeClasses
import Gln.Functoriality.SmallRank.Statements.SatoTate.SeveralForms
import Gln.Functoriality.SmallRank.RepresentationTheory.BasedRings.IntegerGrading
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.MassAndWeights
import Gln.Functoriality.SmallRank.RepresentationTheory.WeylIntegration.BranchingRule
section
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
namespace GradedWordRing
open CyclicBaseChange AutomorphicBasedRingConstruction
variable {ι G : Type} [AddCommGroup G] {q : ι → ℝ} (X : ExactSatakeClassSystem ι q)
abbrev Alg (ι G : Type) [AddCommGroup G] := AddMonoidAlgebra (ι → ℂ) G
def β (x : X.C × G) : Alg ι G := AddMonoidAlgebra.single x.2 (tr X x.1)
def P (x y : X.C × G) : Multiset (X.C × G) := (X.ten x.1 y.1).map fun E => (E, x.2 + y.2)
def dd (x : X.C × G) : X.C × G := (X.dual x.1, -x.2)
def θ : Alg ι G →+* Alg ι G := (AddMonoidAlgebra.mapDomainRingHom (ι → ℂ) (negAddMonoidHom : G →+ G)).comp
  (AddMonoidAlgebra.mapRingHom G ((starRingEnd ℂ).compLeft ι))
theorem mc (hB : CyclicBaseChange.A.DirichletMeanRules₂) (hq : CyclicBaseChange.A.IsSummableNormSystem q) (S : Multiset (X.C × G)) (D : X.C) (i : G) :
    CyclicBaseChange.A.Mean q (fun v => (S.map fun x => if x.2 = i then tr X x.1 v * conj (tr X D v) else 0).sum)
      (S.count (D, i) : ℂ) := by
  have key := (hB ι q hq).2.2.2.2.2.2.1 (X.C × G) S (fun x v => if x.2 = i then tr X x.1 v * conj (tr X D v) else 0)
    (fun x => if x = (D, i) then 1 else 0) (fun x _ => by
      by_cases h : x.2 = i
      · simp only [h, if_true]
        refine ⟨bdd X _ _, ?_⟩
        have e : (x = (D, i)) ↔ x.1 = D := ⟨fun e => by rw [e], fun e => Prod.ext e h⟩
        simp only [e]; exact X.orth x.1 D
      · simp only [h, if_false]
        refine ⟨⟨0, Filter.Eventually.of_forall fun v => by simp⟩, ?_⟩
        have e : ¬ x = (D, i) := fun e => h (by rw [e])
        simp only [e, if_false]; exact mean_zero hB hq X)
  convert key using 1
  clear key
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.count_cons, Multiset.map_cons, Multiset.sum_cons, ← ih]
    by_cases h : a = (D, i)
    · simp [h]; ring
    · simp [h, Ne.symm h]
theorem coeff_sum (S : Multiset (X.C × G)) (i : G) (D : X.C) (v : ι) :
    ((S.map (β X)).sum.coeff i) v * conj (tr X D v) =
      (S.map fun x => if x.2 = i then tr X x.1 v * conj (tr X D v) else 0).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Pi.add_apply, add_mul, ih,
      Multiset.map_cons, Multiset.sum_cons]
    congr 1
    simp only [β, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> simp
theorem hiC (hB : CyclicBaseChange.A.DirichletMeanRules₂) (hq : CyclicBaseChange.A.IsSummableNormSystem q) (S T : Multiset (X.C × G))
    (h : (S.map (β X)).sum = (T.map (β X)).sum) : S = T := by
  ext x
  have h1 := mc X hB hq S x.1 x.2
  have h2 := mc X hB hq T x.1 x.2
  have e : (fun v => (S.map fun y => if y.2 = x.2 then tr X y.1 v * conj (tr X x.1 v) else 0).sum) =
      (fun v => (T.map fun y => if y.2 = x.2 then tr X y.1 v * conj (tr X x.1 v) else 0).sum) :=
    funext fun v => by rw [← coeff_sum, ← coeff_sum, h]
  rw [e] at h1
  exact_mod_cast (hB ι q hq).2.2.2.2.1 _ _ _ h1 h2
theorem single_sum (k : G) (s : Multiset X.C) :
    (s.map fun E => (AddMonoidAlgebra.single k (tr X E) : Alg ι G)).sum = AddMonoidAlgebra.single k (s.map (tr X)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.map_cons, Multiset.sum_cons, AddMonoidAlgebra.single_add]
theorem hP (x y : X.C × G) : β X x * β X y = ((P X x y).map (β X)).sum := by
  simp only [β, P, AddMonoidAlgebra.single_mul_single, Multiset.map_map, Function.comp_def]
  rw [single_sum]
  congr 1
  funext v
  rw [multiset_sum_pi_apply, Multiset.map_map, Pi.mul_apply]
  exact (sum_satake_tensor_eq_mul X _ _ v).symm
theorem hθ (x : X.C × G) : θ (β X x) = β X (dd X x) := by
  simp only [θ, β, dd, RingHom.comp_apply, AddMonoidAlgebra.mapRingHom_single, AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.mapDomain_single, tr_dual]
  rfl
theorem dual_dual_group_graded (hB : CyclicBaseChange.A.DirichletMeanRules₂) (hq : CyclicBaseChange.A.IsSummableNormSystem q) (x : X.C × G) : dd X (dd X x) = x := by
  simp [dd, dual_dual_class X hB hq]
theorem ho : β X ((X.one, 0) : X.C × G) = 1 := by
  show AddMonoidAlgebra.single 0 (fun v => (X.sa X.one v).sum) = 1
  simp only [X.one_sa, Multiset.sum_singleton]
  rfl
theorem htr (hB : CyclicBaseChange.A.DirichletMeanRules₂) (hq : CyclicBaseChange.A.IsSummableNormSystem q) (x y : X.C × G) :
    (P X x y).count (X.one, 0) = if y = dd X x then 1 else 0 := by
  obtain ⟨A, i⟩ := x
  obtain ⟨A', j⟩ := y
  have h1 := mc X hB hq (P X (A, i) (A', j)) X.one 0
  have t1 : ∀ v, tr X X.one v = 1 := fun v => by simp [tr, X.one_sa]
  by_cases hij : i + j = 0
  · have h2 := X.orth A (X.dual A')
    have e2 : ∀ v, conj (X.sa (X.dual A') v).sum = (X.sa A' v).sum := fun v => by
      rw [X.dual_sa, ← map_multiset_sum, Complex.conj_conj]
    simp only [e2] at h2
    have e : (fun v => ((P X (A, i) (A', j)).map fun x => if x.2 = 0 then tr X x.1 v * conj (tr X X.one v) else 0).sum) =
        fun v => (X.sa A v).sum * (X.sa A' v).sum := funext fun v => by
      simp only [P, Multiset.map_map, Function.comp_def, hij, if_true, t1, map_one, mul_one]
      exact sum_satake_tensor_eq_mul X A A' v
    rw [e] at h1
    have := (hB ι q hq).2.2.2.2.1 _ _ _ h1 h2
    by_cases hA : A = X.dual A'
    · rw [if_pos hA] at this
      rw [if_pos (Prod.ext (by simp [dd, hA, dual_dual_class X hB hq]) (by simpa [dd] using eq_neg_of_add_eq_zero_right hij))]
      exact_mod_cast this
    · rw [if_neg hA] at this
      rw [if_neg (fun e => hA (by rw [show A' = X.dual A from congrArg Prod.fst e, dual_dual_class X hB hq]))]
      exact_mod_cast this
  · have e : (fun v => ((P X (A, i) (A', j)).map fun x => if x.2 = 0 then tr X x.1 v * conj (tr X X.one v) else 0).sum) =
        fun _ => 0 := funext fun v => by
      simp [P, Multiset.map_map, hij]
    rw [e] at h1
    have := (hB ι q hq).2.2.2.2.1 _ _ _ h1 (mean_zero hB hq X)
    rw [if_neg (fun e => hij (by rw [show j = -i from congrArg Prod.snd e]; simp))]
    exact_mod_cast this
end GradedWordRing
end SchurFunctorLifts
end
end
section
open Filter Topology MeasureTheory Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace WeylCriterionOneBlock
open CyclicBaseChange
variable {n : ℕ}

def E (θ : Fin n → ℝ) : Fin n → Circle := fun i => Circle.exp (θ i)
def D (θ : Fin n → ℝ) : ℝ := ∏ i, ∏ j ∈ Finset.Ioi i, ‖(Circle.exp (θ i) : ℂ) - Circle.exp (θ j)‖ ^ 2
def S (n : ℕ) : Set (Fin n → ℝ) := Set.Icc (0 : Fin n → ℝ) fun _ => 2 * Real.pi
def cR (n : ℕ) : ℝ := ((n.factorial : ℝ) * (2 * Real.pi) ^ n)⁻¹

lemma realConstant_pos : 0 < cR n := by
  have := Real.pi_pos
  unfold cR
  positivity

lemma weyl_eq (Φ : (Fin n → Circle) → ℂ) :
    weylIntegral Φ = (cR n : ℂ) * ∫ θ in S n, Φ (E θ) * (D θ : ℂ) := by
  have e : (cR n : ℂ) = ((n.factorial : ℂ) * (2 * Real.pi) ^ n)⁻¹ := by
    unfold cR
    push_cast
    rfl
  rw [e]
  rfl

lemma cc : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val

lemma continuous_E : Continuous (E : (Fin n → ℝ) → Fin n → Circle) :=
  continuous_pi fun i => Circle.exp.continuous.comp (continuous_apply i)

lemma continuous_D : Continuous (D : (Fin n → ℝ) → ℝ) := by
  unfold D
  refine continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => ?_
  have h : ∀ k : Fin n, Continuous fun θ : Fin n → ℝ => ((Circle.exp (θ k) : Circle) : ℂ) := fun k =>
    cc.comp (Circle.exp.continuous.comp (continuous_apply k))
  exact ((h i).sub (h j)).norm.pow 2

lemma D_nonneg (θ : Fin n → ℝ) : 0 ≤ D θ :=
  Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity

lemma cont_wt {Φ : (Fin n → Circle) → ℂ} (h : Continuous Φ) :
    Continuous fun θ => Φ (E θ) * (D θ : ℂ) :=
  (h.comp continuous_E).mul (Complex.continuous_ofReal.comp continuous_D)

lemma int_wt {Φ : (Fin n → Circle) → ℂ} (h : Continuous Φ) :
    IntegrableOn (fun θ => Φ (E θ) * (D θ : ℂ)) (S n) :=
  (cont_wt h).continuousOn.integrableOn_compact isCompact_Icc

lemma int_D : IntegrableOn (D : (Fin n → ℝ) → ℝ) (S n) :=
  continuous_D.continuousOn.integrableOn_compact isCompact_Icc

lemma weyl_add {Φ Ψ : (Fin n → Circle) → ℂ} (hΦ : Continuous Φ) (hΨ : Continuous Ψ) :
    weylIntegral (fun x => Φ x + Ψ x) = weylIntegral Φ + weylIntegral Ψ := by
  simp only [weyl_eq, add_mul]
  rw [integral_add (int_wt hΦ) (int_wt hΨ), mul_add]

lemma weyl_smul (c : ℂ) (Φ : (Fin n → Circle) → ℂ) :
    weylIntegral (fun x => c * Φ x) = c * weylIntegral Φ := by
  simp only [weyl_eq, mul_assoc]
  rw [integral_const_mul]
  ring

lemma weyl_sub {Φ Ψ : (Fin n → Circle) → ℂ} (hΦ : Continuous Φ) (hΨ : Continuous Ψ) :
    weylIntegral (fun x => Φ x - Ψ x) = weylIntegral Φ - weylIntegral Ψ := by
  simp only [weyl_eq, sub_mul]
  rw [integral_sub (int_wt hΦ) (int_wt hΨ), mul_sub]

lemma mass (h : weylIntegral (fun _ : Fin n → Circle => (1 : ℂ)) = 1) : cR n * ∫ θ in S n, D θ = 1 := by
  rw [weyl_eq] at h
  simp only [one_mul] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

lemma norm_weyl_le (h1 : weylIntegral (fun _ : Fin n → Circle => (1 : ℂ)) = 1)
    {Φ : (Fin n → Circle) → ℂ} {B : ℝ} (hB : ∀ x, ‖Φ x‖ ≤ B) : ‖weylIntegral Φ‖ ≤ B := by
  rw [weyl_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg realConstant_pos.le]
  have h : ‖∫ θ in S n, Φ (E θ) * (D θ : ℂ)‖ ≤ ∫ θ in S n, B * D θ := by
    refine norm_integral_le_of_norm_le (int_D.const_mul B) (ae_of_all _ fun θ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (D_nonneg θ)]
    exact mul_le_mul_of_nonneg_right (hB _) (D_nonneg θ)
  rw [integral_const_mul] at h
  calc _ ≤ cR n * (B * ∫ θ in S n, D θ) := mul_le_mul_of_nonneg_left h realConstant_pos.le
    _ = B * (cR n * ∫ θ in S n, D θ) := by ring
    _ = B := by rw [mass h1, mul_one]

lemma gt_zero : ∀ n, gelfandTsetlinWeights n (0 : Fin n → ℤ) = {0}
  | 0 => rfl
  | n + 1 => by
    have h : (Fintype.piFinset fun i : Fin n => Finset.Icc ((0 : Fin (n + 1) → ℤ) i.succ)
        ((0 : Fin (n + 1) → ℤ) i.castSucc)) = {0} := by
      ext m
      simp only [Fintype.mem_piFinset, Pi.zero_apply, Finset.Icc_self, Finset.mem_singleton]
      exact ⟨fun h => funext h, fun h => by simp [h]⟩
    simp only [gelfandTsetlinWeights]
    rw [h]
    simp only [Finset.singleton_val, Multiset.singleton_bind, gt_zero n, Multiset.map_singleton,
      Multiset.singleton_inj]
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

def l0 (n : ℕ) : Dominant n := ⟨0, fun _ _ _ => le_refl _⟩

lemma eig_l0 (x : Fin n → ℂ) : (eig (l0 n) x).sum = 1 := by
  simp [eig, l0, gt_zero, mon]

def chi (l : Dominant n) (x : Fin n → Circle) : ℂ := (eig l fun i => (x i : ℂ)).sum

lemma continuous_chi (l : Dominant n) : Continuous (chi l) := by
  have : chi l = fun x => ((gelfandTsetlinWeights n l.1).map fun w => ∏ i, (((x i) ^ w i : Circle) : ℂ)).sum := rfl
  rw [this]
  exact continuous_multiset_sum _ fun w _ => continuous_finsetProd _ fun i _ =>
    cc.comp ((continuous_apply i).zpow _)

lemma weyl_chi (h : WeylOrthonormality) (l : Dominant n) : weylIntegral (chi l) = if l = l0 n then 1 else 0 := by
  have := h n l (l0 n)
  unfold chi
  simpa [eig_l0, chi] using this

lemma weyl_one (h : WeylOrthonormality) : weylIntegral (fun _ : Fin n → Circle => (1 : ℂ)) = 1 := by
  have := weyl_chi h (l0 n)
  rw [if_pos rfl] at this
  rwa [show chi (l0 n) = fun _ => (1 : ℂ) from funext fun x => eig_l0 _] at this

variable {ι : Type} {T : ℕ → Finset ι}

lemma avg_norm_le {u w : ι → ℂ} {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ v, ‖u v - w v‖ ≤ ε) (s : Finset ι) :
    ‖(∑ v ∈ s, u v) / (s.card : ℂ) - (∑ v ∈ s, w v) / (s.card : ℂ)‖ ≤ ε := by
  rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast]
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) hε ?_
  calc _ ≤ ∑ v ∈ s, ‖u v - w v‖ := norm_sum_le _ _
    _ ≤ ∑ _v ∈ s, ε := Finset.sum_le_sum fun v _ => h v
    _ = ε * s.card := by simp [mul_comm]

lemma mean_approx (h1 : weylIntegral (fun _ : Fin n → Circle => (1 : ℂ)) = 1) {x : ι → Fin n → Circle}
    {Φ : (Fin n → Circle) → ℂ} (hΦ : Continuous Φ)
    (h : ∀ ε > (0 : ℝ), ∃ Ψ : (Fin n → Circle) → ℂ, Continuous Ψ ∧ (∀ y, ‖Φ y - Ψ y‖ ≤ ε) ∧
      Mean T (fun v => Ψ (x v)) (weylIntegral Ψ)) : Mean T (fun v => Φ (x v)) (weylIntegral Φ) := by
  unfold Mean at *
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Ψ, hc, hb, hm⟩ := h (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hm (ε / 3) (by positivity)
  refine ⟨N, fun X hX => ?_⟩
  have a1 := avg_norm_le (u := fun v => Φ (x v)) (w := fun v => Ψ (x v)) (ε := ε / 3) (by positivity)
    (fun v => hb _) (T X)
  have a2 := hN X hX
  rw [dist_eq_norm] at a2 ⊢
  have a3 : ‖weylIntegral Ψ - weylIntegral Φ‖ ≤ ε / 3 := by
    rw [← weyl_sub hc hΦ]
    refine norm_weyl_le h1 fun y => ?_
    rw [norm_sub_rev]
    exact hb y
  have e : (∑ v ∈ T X, Φ (x v)) / ((T X).card : ℂ) - weylIntegral Φ =
      ((∑ v ∈ T X, Φ (x v)) / ((T X).card : ℂ) - (∑ v ∈ T X, Ψ (x v)) / ((T X).card : ℂ)) +
      ((∑ v ∈ T X, Ψ (x v)) / ((T X).card : ℂ) - weylIntegral Ψ) + (weylIntegral Ψ - weylIntegral Φ) := by ring
  rw [e]
  calc _ ≤ _ := norm_add₃_le
    _ < ε := by linarith

def G (T : ℕ → Finset ι) (x : ι → Fin n → Circle) (Ψ : (Fin n → Circle) → ℂ) : Prop :=
  Continuous Ψ ∧ Mean T (fun v => Ψ (x v)) (weylIntegral Ψ)

lemma G_sum {x : ι → Fin n → Circle} {κ : Type} (s : Finset κ) (c : κ → ℂ)
    (f : κ → (Fin n → Circle) → ℂ) (h : ∀ l ∈ s, G T x (f l)) :
    G T x fun y => ∑ l ∈ s, c l * f l y := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using continuous_const, ?_⟩
    simp [Mean, weyl_eq]
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self _ _)
    have h2 := ih fun l hl => h l (Finset.mem_insert_of_mem hl)
    have ca : Continuous fun y => c a * f a y := continuous_const.mul h1.1
    simp only [Finset.sum_insert ha]
    refine ⟨ca.add h2.1, ?_⟩
    rw [weyl_add ca h2.1, weyl_smul]
    unfold Mean at *
    have := (h1.2.const_mul (c a)).add h2.2
    refine this.congr fun X => ?_
    rw [Finset.sum_add_distrib, add_div]
    congr 1
    rw [← Finset.mul_sum, mul_div_assoc]
end WeylCriterionOneBlock
end SchurFunctorLifts
end
end
section
open Filter Topology MeasureTheory Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace WeylCriterionOneBlock
open CyclicBaseChange
variable {n : ℕ}

lemma ae_ne {i j : Fin n} (h : i ≠ j) (c : ℝ) : ∀ᵐ θ : Fin n → ℝ, θ i - θ j ≠ c := by
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i -
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j
  have hk : LinearMap.ker L ≠ ⊤ := by
    intro e
    have hm : (Pi.single i 1 : Fin n → ℝ) ∈ LinearMap.ker L := e ▸ Submodule.mem_top
    simp [L, Pi.single_eq_of_ne h.symm] at hm
  have h0 : volume ((LinearMap.ker L : Submodule ℝ (Fin n → ℝ)) : Set (Fin n → ℝ)) = 0 :=
    Measure.addHaar_submodule volume _ hk
  have e : {θ : Fin n → ℝ | ¬ (θ i - θ j ≠ c)} =
      (fun θ => θ + (-Pi.single i c)) ⁻¹' ((LinearMap.ker L : Submodule ℝ (Fin n → ℝ)) : Set _) := by
    ext θ
    simp only [Set.mem_setOf_eq, not_not, Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, L,
      LinearMap.sub_apply, LinearMap.proj_apply, Pi.add_apply, Pi.neg_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne h.symm, neg_zero, add_zero]
    constructor <;> intro hh <;> linarith
  rw [ae_iff, e, measure_preimage_add_right]
  exact h0

lemma root {M : ℕ} (hM : 0 < M) {a b : ℝ} (h : (Circle.exp a / Circle.exp b) ^ M = 1) :
    ∃ m : ℤ, a - b = m * (2 * Real.pi) / M := by
  rw [← Circle.exp_sub, ← Circle.exp_nsmul, Circle.exp_eq_one] at h
  obtain ⟨m, hm⟩ := h
  refine ⟨m, ?_⟩
  rw [nsmul_eq_mul] at hm
  have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  field_simp
  linarith

lemma null {M : ℕ} (hM : 0 < M) :
    ∀ᵐ θ : Fin n → ℝ, ∀ i j, i ≠ j → (E θ i / E θ j) ^ M ≠ 1 := by
  have h : ∀ᵐ θ : Fin n → ℝ, ∀ i j : Fin n, ∀ m : ℤ, i ≠ j → θ i - θ j ≠ m * (2 * Real.pi) / M := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    rw [ae_all_iff]
    intro m
    by_cases hij : i = j
    · exact ae_of_all _ fun _ hh => absurd hij hh
    · filter_upwards [ae_ne hij (m * (2 * Real.pi) / M)] with θ hθ _ using hθ
  filter_upwards [h] with θ hθ i j hij e
  obtain ⟨m, hm⟩ := root hM e
  exact hθ i j m hij hm

def gg (M : ℕ) (x : Fin n → Circle) (a b : Fin n) : ℝ :=
  if a = b then 1 else ‖(((x a / x b) ^ M : Circle) : ℂ) - 1‖
def pr (M : ℕ) (x : Fin n → Circle) : ℝ := ∏ i, ∏ j, gg M x i j
def TorusCutoffFunction (M k : ℕ) (x : Fin n → Circle) : ℂ := ((max 0 (1 - k * pr M x) : ℝ) : ℂ)

lemma rootOfUnityRatioProd_nonneg (M : ℕ) (x : Fin n → Circle) : 0 ≤ pr M x :=
  Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => by
    unfold gg
    split_ifs <;> positivity

lemma rootOfUnityRatioProd_eq_zero_iff {M : ℕ} {x : Fin n → Circle} : pr M x = 0 ↔ ∃ i j, i ≠ j ∧ (x i / x j) ^ M = 1 := by
  unfold pr gg
  simp only [Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, j, hij⟩
    by_cases h : i = j
    · rw [if_pos h] at hij
      exact absurd hij one_ne_zero
    · rw [if_neg h, norm_eq_zero, sub_eq_zero] at hij
      exact ⟨i, j, h, Circle.coe_eq_one.1 hij⟩
  · rintro ⟨i, j, h, e⟩
    exact ⟨i, j, by rw [if_neg h, e]; simp⟩

lemma continuous_rootOfUnityRatioProd (M : ℕ) : Continuous (pr M : (Fin n → Circle) → ℝ) := by
  unfold pr
  refine continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => ?_
  unfold gg
  by_cases h : i = j
  · simp only [if_pos h]
    exact continuous_const
  · simp only [if_neg h]
    have hc : Continuous fun x : Fin n → Circle => (x i / x j) ^ M := by fun_prop
    exact ((cc.comp hc).sub continuous_const).norm

lemma rootOfUnityRatioProd_perm (M : ℕ) (x : Fin n → Circle) (s : Perm (Fin n)) : pr M (x ∘ s) = pr M x := by
  have e : ∀ i j, gg M (x ∘ s) i j = gg M x (s i) (s j) := by
    intro i j
    unfold gg
    simp only [Function.comp_apply, s.injective.eq_iff]
  unfold pr
  simp only [e]
  calc (∏ i, ∏ j, gg M x (s i) (s j)) = ∏ i, ∏ j, gg M x (s i) j :=
        Finset.prod_congr rfl fun i _ => Equiv.prod_comp s (gg M x (s i))
    _ = ∏ i, ∏ j, gg M x i j := Equiv.prod_comp s (fun a => ∏ j, gg M x a j)

lemma pr_const_mul (M : ℕ) (x : Fin n → Circle) (c : Circle) : pr M (fun i => c * x i) = pr M x := by
  unfold pr gg
  simp only [mul_div_mul_left_eq_div]

lemma continuous_testFunction (M k : ℕ) : Continuous (TorusCutoffFunction M k : (Fin n → Circle) → ℂ) :=
  Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.sub
    (continuous_const.mul (continuous_rootOfUnityRatioProd M))))

lemma isClass_testFunction (M k : ℕ) : IsClass (TorusCutoffFunction M k : (Fin n → Circle) → ℂ) :=
  ⟨continuous_testFunction M k, fun s x => by unfold TorusCutoffFunction; rw [rootOfUnityRatioProd_perm], fun c x => by unfold TorusCutoffFunction; rw [pr_const_mul]⟩

lemma norm_testFunction_le_one (M k : ℕ) (x : Fin n → Circle) : ‖TorusCutoffFunction M k x‖ ≤ 1 := by
  unfold TorusCutoffFunction
  rw [Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (sub_le_self _ (mul_nonneg (Nat.cast_nonneg k) (rootOfUnityRatioProd_nonneg M x)))

lemma Ph_eventually_eq_zero {M : ℕ} {x : Fin n → Circle} (hp : 0 < pr M x) : ∀ᶠ k : ℕ in atTop, TorusCutoffFunction M k x = 0 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / pr M x)] with k hk
  have : 1 ≤ k * pr M x := (div_le_iff₀ hp).1 hk
  unfold TorusCutoffFunction
  rw [max_eq_left (by linarith)]
  simp

lemma tendsto_weylIntegral_testFunction_zero {M : ℕ} (hM : 0 < M) : Tendsto (fun k : ℕ => weylIntegral (TorusCutoffFunction M k : (Fin n → Circle) → ℂ))
    atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => ∫ θ in S n, TorusCutoffFunction M k (E θ) * (D θ : ℂ)) atTop
      (𝓝 (∫ _θ in S n, (0 : ℂ))) := by
    refine tendsto_integral_of_dominated_convergence (fun θ => D θ)
      (fun k => (cont_wt (continuous_testFunction M k)).aestronglyMeasurable) int_D
      (fun k => ae_of_all _ fun θ => ?_) ?_
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (D_nonneg θ)]
      exact mul_le_of_le_one_left (D_nonneg θ) (norm_testFunction_le_one M k _)
    · filter_upwards [ae_restrict_of_ae (null (n := n) hM)] with θ hθ
      have hp : 0 < pr M (E θ) := lt_of_le_of_ne (rootOfUnityRatioProd_nonneg M _) fun e => by
        obtain ⟨i, j, hij, e'⟩ := rootOfUnityRatioProd_eq_zero_iff.1 e.symm
        exact hθ i j hij e'
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ph_eventually_eq_zero hp] with k hk
      rw [hk, zero_mul]
  rw [integral_zero] at h
  have h2 := h.const_mul (cR n : ℂ)
  rw [mul_zero] at h2
  refine h2.congr fun k => ?_
  rw [weyl_eq]

end WeylCriterionOneBlock
end SchurFunctorLifts
end
end
section
open Filter Topology
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.SatakeUnitModulus
open CyclicBaseChange.A

variable {ι : Type} {q : ι → ℝ}

theorem qpos (hq : IsSummableNormSystem q) (v : ι) (s : ℝ) : 0 < q v ^ (-s) :=
  Real.rpow_pos_of_pos (by linarith [hq.1 v]) _

def ind (A : Set ι) (v : ι) : ℝ := if v ∈ A then 1 else 0

theorem ind_nn (A : Set ι) (v : ι) : 0 ≤ ind A v := by unfold ind; split_ifs <;> norm_num
theorem ind_le (A : Set ι) (v : ι) : ind A v ≤ 1 := by unfold ind; split_ifs <;> norm_num

theorem sum_ind (hq : IsSummableNormSystem q) (A : Set ι) {s : ℝ} (hs : 1 < s) :
    Summable fun v => ind A v * q v ^ (-s) :=
  Summable.of_nonneg_of_le (fun v => mul_nonneg (ind_nn A v) (qpos hq v s).le)
    (fun v => by have := ind_le A v; have := (qpos hq v s).le; nlinarith) (hq.2 s hs)

theorem log_pos_ev : ∀ᶠ s : ℝ in 𝓝[>] 1, 0 < Real.log (s - 1)⁻¹ := by
  filter_upwards [Ioo_mem_nhdsGT (show (1:ℝ) < 2 by norm_num)] with s hs
  apply Real.log_pos
  rw [one_lt_inv₀ (by linarith [hs.1])]; linarith [hs.2]

theorem cast_sum_ind (A : Set ι) (s : ℝ) :
    (∑' v, (if v ∈ A then 1 else 0 : ℂ) * ((q v ^ (-s) : ℝ) : ℂ)) =
      ((∑' v, ind A v * q v ^ (-s) : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum]; congr 1; funext v; unfold ind; split_ifs <;> simp

theorem mean_zero (hq : IsSummableNormSystem q) {A : Set ι} (hA : SchurFunctorLifts.DirichletDensityZero q A) (g : ι → ℂ) (C : ℝ)
    (hg : ∀ v, ‖g v‖ ≤ C * ind A v) : Mean q g 0 := by
  unfold SchurFunctorLifts.DirichletDensityZero Mean at *
  beta_reduce at hA
  have hA' := hA.norm.const_mul C
  simp only [norm_zero, mul_zero] at hA'
  refine squeeze_zero_norm' ?_ hA'
  filter_upwards [log_pos_ev, self_mem_nhdsWithin] with s hl hs
  have hs' : (1:ℝ) < s := hs
  rw [cast_sum_ind, norm_div, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hl.le,
    Real.norm_of_nonneg (tsum_nonneg fun v => mul_nonneg (ind_nn A v) (qpos hq v s).le), ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hl.le
  have hsum := sum_ind hq A hs'
  have hC : ∀ v, ‖g v * ((q v ^ (-s) : ℝ) : ℂ)‖ ≤ C * (ind A v * q v ^ (-s)) := fun v => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (qpos hq v s).le, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hg v) (qpos hq v s).le
  have hs2 : Summable fun v => ‖g v * ((q v ^ (-s) : ℝ) : ℂ)‖ :=
    Summable.of_nonneg_of_le (fun v => norm_nonneg _) hC (hsum.mul_left C)
  calc _ ≤ ∑' v, ‖g v * ((q v ^ (-s) : ℝ) : ℂ)‖ := norm_tsum_le_tsum_norm hs2
    _ ≤ ∑' v, C * (ind A v * q v ^ (-s)) := Summable.tsum_le_tsum hC hs2 (hsum.mul_left C)
    _ = _ := tsum_mul_left

theorem densityZero_mono (hq : IsSummableNormSystem q) {A A' : Set ι} (h : A' ⊆ A) (hA : SchurFunctorLifts.DirichletDensityZero q A) : SchurFunctorLifts.DirichletDensityZero q A' :=
  mean_zero hq hA _ 1 fun v => by
    unfold ind
    by_cases h1 : v ∈ A'
    · simp [h1, h h1]
    · simp only [h1, if_false, norm_zero, one_mul]; split_ifs <;> norm_num

theorem bdd_of (g : ι → ℂ) (C : ℝ) (h : ∀ v, ‖g v‖ ≤ C) : Bdd g := ⟨C, Eventually.of_forall h⟩

theorem densityZero_union (hB : DirichletMeanRules₂) (hq : IsSummableNormSystem q) {A A' : Set ι} (hA : SchurFunctorLifts.DirichletDensityZero q A) (hA' : SchurFunctorLifts.DirichletDensityZero q A') :
    SchurFunctorLifts.DirichletDensityZero q (A ∪ A') := by
  have h1 : SchurFunctorLifts.DirichletDensityZero q (A' \ A) := densityZero_mono hq Set.sdiff_subset hA'
  have hb : ∀ S : Set ι, Bdd fun v => (if v ∈ S then 1 else 0 : ℂ) := fun S =>
    bdd_of _ 1 fun v => by split_ifs <;> norm_num
  have := (hB ι q hq).2.1 _ _ 0 0 (hb A) (hb _) hA h1
  rw [add_zero] at this
  refine (hB ι q hq).1 _ _ 0 (Eventually.of_forall fun v => ?_) this
  by_cases h2 : v ∈ A <;> by_cases h3 : v ∈ A' <;> simp [h2, h3]

def DirichletDensityOneFilter (hB : DirichletMeanRules₂) (hq : IsSummableNormSystem q) : Filter ι where
  sets := {A | SchurFunctorLifts.DirichletDensityZero q Aᶜ}
  univ_sets := by
    show SchurFunctorLifts.DirichletDensityZero q Set.univᶜ
    simp [SchurFunctorLifts.DirichletDensityZero, Mean]
  sets_of_superset := fun hA h => densityZero_mono hq (Set.compl_subset_compl.2 h) hA
  inter_sets := fun hA hA' => by
    show SchurFunctorLifts.DirichletDensityZero q (_ ∩ _)ᶜ
    rw [Set.compl_inter]; exact densityZero_union hB hq hA hA'

theorem mem_dirichletDensityOneFilter (hB : DirichletMeanRules₂) (hq : IsSummableNormSystem q) (A : Set ι) : A ∈ DirichletDensityOneFilter hB hq ↔ SchurFunctorLifts.DirichletDensityZero q Aᶜ := Iff.rfl

theorem neBot_Fl_of_mean_one (hB : DirichletMeanRules₂) (hq : IsSummableNormSystem q) (h1 : Mean q (fun _ => 1) 1) : (DirichletDensityOneFilter hB hq).NeBot := by
  refine ⟨fun h => ?_⟩
  have h0 : SchurFunctorLifts.DirichletDensityZero q (∅ : Set ι)ᶜ := (mem_dirichletDensityOneFilter hB hq ∅).1 (h ▸ Filter.mem_bot)
  have h0' : Mean q (fun _ => 1) 0 := by simpa [SchurFunctorLifts.DirichletDensityZero] using h0
  have := (hB ι q hq).2.2.2.2.1 _ _ _ h1 h0'
  exact one_ne_zero this

theorem mean_congr (hB : DirichletMeanRules₂) (hq : IsSummableNormSystem q) {A : Set ι} (hA : SchurFunctorLifts.DirichletDensityZero q A) {g h : ι → ℂ} {C : ℝ}
    (hg : ∀ v, ‖g v‖ ≤ C) (hh : ∀ v, ‖h v‖ ≤ C) (he : ∀ v, v ∉ A → h v = g v) {m : ℂ}
    (hm : Mean q g m) : Mean q h m := by
  have hn : ∀ v, ‖h v - g v‖ ≤ 2 * C := fun v => by linarith [norm_sub_le (h v) (g v), hg v, hh v]
  have hd : Mean q (fun v => h v - g v) 0 := mean_zero hq hA _ (2 * C) fun v => by
    unfold ind
    by_cases hv : v ∈ A
    · simp only [hv, if_true, mul_one]; exact hn v
    · simp [hv, he v hv]
  have := (hB ι q hq).2.1 g _ m 0 (bdd_of _ C hg) (bdd_of _ _ hn) hm hd
  simpa using this

theorem avg (h1 : Mean q (fun _ => 1) 1) {g : ι → ℂ} {m : ℂ} (hm : Mean q g m) :
    Tendsto (fun s : ℝ => (∑' v, g v * ((q v ^ (-s) : ℝ) : ℂ)) / ((∑' v, q v ^ (-s) : ℝ) : ℂ))
      (𝓝[>] 1) (𝓝 m) := by
  have := hm.div h1 one_ne_zero
  rw [div_one] at this
  refine this.congr' ?_
  filter_upwards [log_pos_ev] with s hl
  have hl' : ((Real.log (s - 1)⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  simp only [Pi.div_apply, one_mul]
  rw [div_div_div_cancel_right₀ hl']
  congr 1; rw [Complex.ofReal_tsum]

end SchurFunctorLifts.SatakeUnitModulus
end
end
section
open NumberField Filter Topology Equiv
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
open RamanujanSelberg CyclicBaseChange
def blockDegrees {n r : ℕ} (bk : Fin n → Fin r) (w : W n) : Fin r → ℤ := fun i => ∑ j with bk j = i, w j
structure BlockLocalParameterData {R B : Type} [CommRing R] (D : Dat R B) (n r : ℕ) (ι : Type) where
  bk : Fin n → Fin r
  π : Fin r → B
  deg : B → Fin r → ℤ
  rk : B → ℕ
  α : ι → Fin n → ℂˣ
  ψ : ι → B → Multiset ℂ
  hπ : D.π = ∑ i, D.b (π i)
  unit : ∀ p i, ‖(α p i : ℂ)‖ = 1
  card : ∀ p ρ, (ψ p ρ).card = rk ρ
  pos : ∀ ρ, 0 < rk ρ
  one : ∀ p, ψ p D.o = {1}
  mul : ∀ p a c, tn (ψ p a) (ψ p c) = (D.b.repr (D.b a * D.b c)).sum fun e m => m.toNat • ψ p e
  ψπ : ∀ p i, ψ p (π i) = (Finset.univ.filter fun j => bk j = i).val.map fun j => (α p j : ℂ)
  dual : ∀ p a, ψ p (D.d a) = (ψ p a).map conj
  degπ : ∀ i, deg (π i) = Pi.single i 1
  degOne₂ : deg D.o = 0
  degDual : ∀ a, deg (D.d a) = -deg a
  degm : ∀ a c e, D.b.repr (D.b a * D.b c) e ≠ 0 → deg e = deg a + deg c
def ForAllBlockLocalParameterData (P : ∀ (n r : ℕ) (R B : Type) [CommRing R] (D : Dat R B) (ι : Type), BlockLocalParameterData D n r ι → Prop) : Prop :=
  ∀ (n r : ℕ) (R B : Type) [CommRing R] (D : Dat R B) (ι : Type) (L : BlockLocalParameterData D n r ι), P n r R B D ι L
def RingM : Prop := CyclicBaseChange.A.DirichletMeanRules₂ → ∀ (ι : Type) (q : ι → ℝ) (X : ExactSatakeClassSystem ι q) (n r : ℕ) (bk : Fin n → Fin r)
  (α : ι → Fin n → ℂˣ) (π : Fin r → X.C), CyclicBaseChange.A.IsSummableNormSystem q → CyclicBaseChange.A.Mean q (fun _ => 1) 1 →
  (∀ p i, X.sa (π i) p = (Finset.univ.filter fun j => bk j = i).val.map fun j => (α p j : ℂ)) →
  ∃ (R B : Type) (_ : CommRing R) (D : Dat R B) (L : BlockLocalParameterData D n r ι) (cl : B → X.C), L.α = α ∧ L.bk = bk ∧
    (∀ p ρ, L.ψ p ρ = X.sa (cl ρ) p) ∧ (∀ ρ, L.rk ρ = X.rk (cl ρ)) ∧
    ∀ ρ, L.deg ρ = 0 → CyclicBaseChange.A.Mean q (fun p => (L.ψ p ρ).sum) (if ρ = D.o then 1 else 0)
def IndepM {n r : ℕ} {ι : Type} (bk : Fin n → Fin r) (α : ι → Fin n → ℂˣ) (𝓕 : Filter ι) : Prop :=
  ∀ β : W n, β ≠ 0 → blockDegrees bk β = 0 → ∀ᶠ p in 𝓕, evC (α p) (laurentMonomial₃ β) ≠ 1
section
variable {n r : ℕ} {R B ι : Type} [CommRing R] {D : Dat R B} (L : BlockLocalParameterData D n r ι) (k : R →+* IntLaurentPolynomialRing n) (bk' : Fin n → Fin r)
def BlockLocalParameterData.Hom : Prop := (∀ ρ, mass (k (D.b ρ)) = L.rk ρ ∧ ∀ w, (k (D.b ρ)).coeff w ≠ 0 → blockDegrees bk' w = L.deg ρ) ∧
  ∀ i, k (D.b (L.π i)) = ∑ j with bk' j = i, laurentMonomial₃ (er j)
def BlockLocalParameterData.A3 (𝓕 : Filter ι) : Prop := ∀ F0 : Finset B, ∀ᶠ p in 𝓕, ∃ s : Perm (Fin n), (∀ j, L.bk (s j) = bk' j) ∧
  ∀ ρ ∈ F0, L.ψ p ρ = (weightMultiset₂ (k (D.b ρ))).map fun w => evC (L.α p ∘ s) (laurentMonomial₃ w)
end
def A3M : Prop := ForAllBlockLocalParameterData fun n _ R _ _ D ι L => ∀ 𝓕 : Filter ι, 𝓕.NeBot → IndepM L.bk L.α 𝓕 →
  (∃ φ : R →+* IntLaurentPolynomialRing n, D.Sh φ) ∧ ∀ g : Gal D n, ∃ bk', L.Hom g.k bk' ∧ L.A3 g.k bk' 𝓕
def MuM : Prop := CyclicBaseChange.A.DirichletMeanRules₂ → ∀ (ι : Type) (q : ι → ℝ), CyclicBaseChange.A.IsSummableNormSystem q → CyclicBaseChange.A.Mean q (fun _ => 1) 1 →
  ∀ 𝓕 : Filter ι, (∀ A, A ∈ 𝓕 ↔ DirichletDensityZero q Aᶜ) →
    ∀ (n r : ℕ) (R B : Type) [CommRing R] (D : Dat R B) (L : BlockLocalParameterData D n r ι) (g : Gal D n) bk', L.Hom g.k bk' →
      L.A3 g.k bk' 𝓕 → (∀ ρ, L.deg ρ = 0 → CyclicBaseChange.A.Mean q (fun p => (L.ψ p ρ).sum) (if ρ = D.o then 1 else 0)) → g.HasMu
def EigenvaluePermInvariance : Prop := (∀ (n : ℕ) (l : Dominant n) (x : Fin n → ℂ) (s : Perm (Fin n)), eig l (x ∘ s) = eig l x) ∧
  ∀ (r : ℕ) (n : Fin r → ℕ) (l : ∀ i, Dominant (n i)) (x : ∀ i, Fin (n i) → ℂ),
    (exteriorTensorEigenvalues l x).card = ∏ i, (gelfandTsetlinWeights (n i) (l i).1).card ∧ (exteriorTensorEigenvalues l x).sum = ∏ i, (eig (l i) (x i)).sum ∧
    ∀ s : ∀ i, Perm (Fin (n i)), exteriorTensorEigenvalues l (fun i => x i ∘ s i) = exteriorTensorEigenvalues l x
def BlocksAndCharacterProducts : Prop := GelfandTsetlinWeylFormula → GT2 → EigenvaluePermInvariance ∧ ∀ (N : ℕ) (R B : Type) [CommRing R] (D : Dat R B) (k : R →+* IntLaurentPolynomialRing N) blk lam,
  IsSch D k blk lam → ∀ (r : ℕ) (n : Fin r → ℕ) (bk' : Fin N → Fin r) (π : Fin r → B) (e : (Σ i, Fin (n i)) ≃ Fin N),
    (∀ i j, bk' (e ⟨i, j⟩) = i) → (∀ i, k (D.b (π i)) = ∑ j with bk' j = i, laurentMonomial₃ (er j)) →
    ∀ l : ∀ i, Dominant (n i), ∃ ρ, ∀ x : Fin N → ℂˣ,
      ((weightMultiset₂ (k (D.b ρ))).map fun w => evC x (laurentMonomial₃ w)) = exteriorTensorEigenvalues l fun i j => x (e ⟨i, j⟩)
def WeylCriterionProduct : Prop := GelfandTsetlinWeylFormula → GT2 → WeylOrthonormality → WeylCharacterDensity → EigenvaluePermInvariance → ∀ (r : ℕ) (n : Fin r → ℕ) (ι : Type) (T : ℕ → Finset ι)
  (x : ι → ∀ i, Fin (n i) → Circle), Tendsto (fun X => (T X).card) atTop atTop →
  (∀ l : ∀ i, Dominant (n i), (∀ i, ∑ j, (l i).1 j = 0) → (∃ i, (l i).1 ≠ 0) →
    Mean T (fun v => (exteriorTensorEigenvalues l fun i j => x v i j).sum) 0) →
  ∀ Φ, IsProductClassFunction Φ → Mean T (fun v => Φ (x v)) (productWeylIntegral Φ)
def Th1all : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (f : Form F) (S : Finset (Pl F))
  (t : Pl F → Fin f.n → ℂ), (∀ v ∉ S, Sat v f.φ (Finset.univ.val.map (t v))) → SatakeRelationsDensityZero S t → f.Tempered ∧ ST S t
def SatoTateFirstReduction : Prop := TotallyRealFunctorialityTheorem → AllR AnalyticInputsForForms → SatakeSystemsAndTensorProducts → PlN → TraceMeanPrimeNumberTheorem → PlaceCountRealVersusNatural → TemperedSatoTateOfGeneric → Th1all
def ProductCuspidality : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (r : ℕ) (f : Fin r → Form F)
  (S : Finset (Pl F)) (t : Pl F → ∀ i, Fin (f i).n → ℂ), (∀ v ∉ S, ∀ i, Sat v (f i).φ (Finset.univ.val.map (t v i))) →
  JointSatakeRelationsDensityZero S t → (∀ v ∉ S, ∀ i j, ‖t v i j‖ = 1) → ∀ l : ∀ i, Dominant (f i).n, ∃ (g : Form F) (c : _), Fam S g c ∧ IsUnitModulusFamily c ∧
    DirichletDensityZero (qo S) {v | c v ≠ exteriorTensorEigenvalues l (t v.1)}
def EndM2 : Prop := TotallyRealFunctorialityTheorem → AllR AnalyticInputsForForms → CyclicBaseChange.A.DirichletMeanRules₂ → SatakeSystemsAndTensorProducts → AllUpperDensityComparison → DensityFilterExists → RingM → A3M → MuM → GaloisDataExist → MeasureDeterminesStructure → GaloisDataChamberImplication → SchurBlockClassification →
  GelfandTsetlinWeylFormula → GT2 → BlocksAndCharacterProducts → Th1all → ProductCuspidality
def EndM3 : Prop := TotallyRealFunctorialityTheorem → AllR AnalyticInputsForForms → CyclicBaseChange.A.DirichletMeanRules₂ → SatakeSystemsAndTensorProducts → AllUpperDensityComparison → DensityFilterExists → TraceMeanPrimeNumberTheorem → PlN → PlaceCountRealVersusNatural → GelfandTsetlinWeylFormula → GT2 → WeylOrthonormality → WeylCharacterDensity → WeylCriterion →
  EigenvaluePermInvariance → WeylCriterionProduct → Th1all → ProductCuspidality → JointSatoTate
end SchurFunctorLifts
end
end
section
open NumberField Filter Topology Equiv MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
namespace RankOneSatoTate
open RamanujanSelberg CyclicBaseChange

theorem gt_one (l : Fin 1 → ℤ) : gelfandTsetlinWeights 1 l = {l} := by
  have h : ∀ w : Fin 1 → ℤ, w 0 = l 0 → w = l := fun w h => by
    funext i; rw [Subsingleton.elim i 0]; exact h
  simp only [gelfandTsetlinWeights]
  have h2 : (Fintype.piFinset fun i : Fin 0 => Finset.Icc (l i.succ) (l i.castSucc)) = {default} := by
    ext m; simp only [Finset.mem_singleton, Fintype.mem_piFinset]
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ i => i.elim0⟩
  rw [h2]
  simp only [Finset.singleton_val, Multiset.singleton_bind, Multiset.map_singleton]
  congr 1
  apply h
  simp [Fin.snoc]

theorem eig_one (l : Dominant 1) (x : Fin 1 → ℂ) : eig l x = {x 0 ^ l.1 0} := by
  simp [eig, gt_one, mon]

theorem univ_one (f : Fin 1 → ℂ) : (Finset.univ.val.map f : Multiset ℂ) = {f 0} := by
  simp [Finset.univ_unique]

theorem single_of_sum {C : Type} (rk : C → ℕ) (pos : ∀ A, 0 < rk A) (M : Multiset C)
    (h : (M.map rk).sum = 1) : ∃ c, M = {c} := by
  have h1 : Multiset.card (M.map rk) • 1 ≤ (M.map rk).sum :=
    Multiset.card_nsmul_le_sum fun x hx => by
      obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hx; exact pos a
  have h2 : M ≠ 0 := by rintro rfl; simp at h
  have h3 : Multiset.card M ≠ 0 := by simpa using h2
  simp only [Multiset.card_map, smul_eq_mul, mul_one, h] at h1
  exact Multiset.card_eq_one.1 (by omega)

theorem pow_cls {ι : Type} {q : ι → ℝ} (X : ExactSatakeClassSystem ι q) (v0 : ι) (A : X.C) (u : ι → ℂ)
    (hA : ∀ v, X.sa A v = {u v}) (m : ℕ) : ∃ B, ∀ v, X.sa B v = {u v ^ m} := by
  induction m with
  | zero => exact ⟨X.one, fun v => by simpa using X.one_sa v⟩
  | succ m ih =>
    obtain ⟨B, hB⟩ := ih
    have key : ∀ v, (X.ten B A).bind (X.sa · v) = {u v ^ (m + 1)} := fun v => by
      rw [X.tensor_satake, hB, hA]; simp [tn, pow_succ]
    have hs : ((X.ten B A).map X.rk).sum = 1 := by
      have := congrArg Multiset.card (key v0)
      rw [Multiset.card_bind] at this
      simp only [Multiset.card_singleton] at this
      rw [← this]; congr 1
      exact Multiset.map_congr rfl fun c _ => ((X.card c v0).1).symm
    obtain ⟨c, hc⟩ := single_of_sum X.rk X.pos _ hs
    exact ⟨c, fun v => by simpa [hc] using key v⟩

theorem zpow_cls {ι : Type} {q : ι → ℝ} (X : ExactSatakeClassSystem ι q) (v0 : ι) (A : X.C) (u : ι → ℂ)
    (hu : ∀ v, ‖u v‖ = 1) (hA : ∀ v, X.sa A v = {u v}) (m : ℤ) : ∃ B, ∀ v, X.sa B v = {u v ^ m} := by
  obtain ⟨k, rfl | rfl⟩ := m.eq_nat_or_neg
  · obtain ⟨B, hB⟩ := pow_cls X v0 A u hA k
    exact ⟨B, fun v => by simpa using hB v⟩
  · obtain ⟨B, hB⟩ := pow_cls X v0 A u hA k
    refine ⟨X.dual B, fun v => ?_⟩
    rw [X.dual_sa, hB, Multiset.map_singleton, zpow_neg, zpow_natCast, map_pow, ← Complex.inv_eq_conj (hu v), inv_pow]

theorem weyl_one (Φ : (Fin 1 → Circle) → ℂ) (h : ∀ y, Φ y = Φ 1) : weylIntegral Φ = Φ 1 := by
  have h0 : ∀ θ : Fin 1 → ℝ, Φ (fun i => Circle.exp (θ i)) *
      ((∏ i, ∏ j ∈ Finset.Ioi i, ‖(Circle.exp (θ i) : ℂ) - Circle.exp (θ j)‖ ^ 2 : ℝ) : ℂ) = Φ 1 := fun θ => by
    rw [h]
    simp
  unfold weylIntegral
  simp only [h0]
  rw [setIntegral_const, measureReal_def, Real.volume_Icc_pi]
  have hp' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp [ENNReal.toReal_ofReal Real.pi_pos.le]
  field_simp

theorem st_one {F : Type} [Field F] [NumberField F] (S : Finset (Pl F)) (t : Pl F → Fin 1 → ℂ)
    (hu : ∀ v ∉ S, ∀ i, ‖t v i‖ = 1)
    (Y : ∀ m : ℤ, ∃ f : Form F, f.n = 1 ∧ ∀ v ∉ S, Sat v f.φ {t v 0 ^ m})
    (hD : ∀ c : ℂ, Tendsto (fun X : ℝ => (∑ᶠ v ∈ {v : Pl F | q v ≤ X}, c) / {v : Pl F | q v ≤ X}.ncard) atTop (𝓝 c)) :
    ST S t := by
  have hnz : ∀ v ∉ S, t v 0 ≠ 0 := fun v hv h => by
    have := hu v hv 0; rw [h] at this; simp at this
  choose P hP1 hP2 using Y
  refine ⟨hu, fun l => P (l.1 0), fun l v => {t v 0 ^ l.1 0}, fun l => ⟨by simp [hP1, gt_one], hP2 _⟩,
    fun l hl v _ => ?_, fun l k => ⟨{⟨l.1 + k.1, l.2.add k.2⟩}, ?_, fun v hv => ?_⟩,
    fun v _ _ l => (eig_one l _).symm, fun v _ _ l => (eig_one l _).symm, ?_, ?_⟩
  · show ({t v 0 ^ l.1 0} : Multiset ℂ) = _
    rw [univ_one, hl]; simp
  · simp [LR, gt_one]
  · simp [zpow_add₀ (hnz v hv)]
  · have : {v | v ∈ ExceptionalPlaces S t} = (∅ : Set (Pl F)) := by
      ext v; simp only [ExceptionalPlaces, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, i, j, hij, -⟩; exact hij (Subsingleton.elim i j)
    have h2 : ∀ X : ℝ, {v ∈ ExceptionalPlaces S t | q v ≤ X} = (∅ : Set (Pl F)) := fun X => by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h, -⟩; exact (Set.ext_iff.1 this v).1 h
    simp [NatNull, h2]
  · intro x _ Φ hΦ
    have hc : ∀ y, Φ y = Φ 1 := fun y => by
      have := hΦ.2.2 (y 0) 1
      rw [← this]; congr 1; funext i; rw [Subsingleton.elim i 0]; simp
    rw [weyl_one Φ hc]
    simp only [hc]
    exact hD _

theorem core (hC : TotallyRealFunctorialityTheorem) (hFI : AllR AnalyticInputsForForms) (hX : SatakeSystemsAndTensorProducts) (hPl : PlN) (hPN : TraceMeanPrimeNumberTheorem) (hDT : PlaceCountRealVersusNatural)
    (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (φ : G F 1 → ℂ) (cusp : IsCuspForm φ)
    (S : Finset (Pl F)) (t : Pl F → Fin 1 → ℂ) (hs : ∀ v ∉ S, Sat v φ (Finset.univ.val.map (t v))) :
    (⟨1, one_pos, φ, cusp⟩ : Form F).Tempered ∧ ST S t := by
  obtain ⟨hC2, -, -, -, hK⟩ := hC F
  have hsol : Group.IsSolvable (F ≃ₐ[F] F) := by
    have : Subsingleton (F ≃ₐ[F] F) := ⟨fun a b => AlgEquiv.ext fun x => by
      have h1 := a.commutes x
      have h2 := b.commutes x
      simpa using h1.trans h2.symm⟩
    infer_instance
  have hT : (⟨1, one_pos, φ, cusp⟩ : Form F).Tempered := (hK F).1 F hsol _ (by simp)
  have hu : ∀ v ∉ S, ∀ i, ‖t v i‖ = 1 := fun v hv i =>
    hT.2.2.2.1 v _ (hs v hv) (t v i) (Multiset.mem_map_of_mem _ (Finset.mem_univ_val i))
  refine ⟨hT, ?_⟩
  have hcard := (hPN F).2.1
  obtain ⟨v0, hv0⟩ : ∃ v : Pl F, v ∉ S := by
    obtain ⟨X, hX'⟩ := (hcard.eventually_gt_atTop S.card).exists
    obtain ⟨v, -, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hX'
    exact ⟨v, hv⟩
  obtain ⟨X, hX1, hX2⟩ := hX.1 F (hFI F) hC2 S
  let a0 : Out F S → Multiset ℂ := fun v => Finset.univ.val.map (t v.1)
  obtain ⟨A, hA⟩ := hX2 ⟨1, one_pos, φ, cusp⟩ a0 (fun v => hs v.1 v.2) (fun v z hz => by
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz; exact hu v.1 v.2 i)
  have hA' : ∀ v : Out F S, X.sa A v = {t v.1 0} := fun v => by rw [hA]; exact univ_one _
  refine st_one S t hu (fun m => ?_) (fun c => ?_)
  · obtain ⟨B, hB⟩ := zpow_cls X ⟨v0, hv0⟩ A (fun v => t v.1 0) (fun v => hu v.1 v.2 0) hA' m
    obtain ⟨g, hg, hF⟩ := hX1 B
    refine ⟨g, ?_, fun v hv => ?_⟩
    · rw [hg, ← (X.card B ⟨v0, hv0⟩).1, hB]; simp
    · have := hF ⟨v, hv⟩
      rwa [hB] at this
  · refine (hDT hPl F).2.1 (fun _ => c) c ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hcard.eventually_gt_atTop 0] with n hn
    have : ((PlacesOfNormLe F n).card : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [this]

end RankOneSatoTate
end SchurFunctorLifts
end
end
section
namespace SchurFunctorLifts
open RamanujanSelberg CyclicBaseChange

theorem st1 : SatoTateFirstReduction := by
  intro hC hFI hX hPl hPN hDT h1 F _ _ _ f S t hs hg
  obtain ⟨n, pos, φ, cusp⟩ := f
  by_cases h2 : 2 ≤ n
  · exact h1 F ⟨n, pos, φ, cusp⟩ S t h2 hs hg
  · obtain rfl : n = 1 := by omega
    exact RankOneSatoTate.core hC hFI hX hPl hPN hDT F φ cusp S t hs

end SchurFunctorLifts
end
section
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
open CyclicBaseChange GradedWordRing
open AutomorphicBasedRingConstruction (cnt_sum cnt_apply)
theorem ringM : RingM := by
  intro hB ι q X n r bk α π hq _ hπ
  obtain ⟨R, B, inst, D, cl, p0, clinj, hDπ, hp0, ho', hd, hprod⟩ :=
    GradedWordRing.buildM (β (G := Fin r → ℤ) X) (P X) θ (dd X) (X.one, 0) (fun i => (π i, Pi.single i 1))
      (hiC X hB hq) (hP X) (ho X) (hθ X) (dual_dual_group_graded X hB hq) (fun x y => by convert htr X hB hq x y)
  let L : BlockLocalParameterData D n r ι :=
    { bk := bk, π := p0, deg := fun ρ => (cl ρ).2, rk := fun ρ => X.rk (cl ρ).1, α := α, ψ := fun p ρ => X.sa (cl ρ).1 p
      hπ := hDπ
      unit := fun p i => (X.card (π (bk i)) p).2 _ (by
        rw [hπ]; exact Multiset.mem_map_of_mem _ (by simp))
      card := fun p ρ => (X.card _ p).1
      pos := fun ρ => X.pos _
      one := fun p => by show X.sa (cl D.o).1 p = {1}; rw [ho']; exact X.one_sa p
      mul := fun p a c => by
        obtain ⟨S, hS, hr⟩ := hprod a c
        rw [hr]
        refine Eq.trans ?_ (cnt_sum S (fun e => X.sa (cl e).1 p)).symm
        rw [← X.tensor_satake, show (S.map fun e => X.sa (cl e).1 p) = (S.map cl).map (fun y => X.sa y.1 p) by
          rw [Multiset.map_map]; rfl, hS]
        simp only [P, Multiset.map_map]
        rfl
      ψπ := fun p i => by show X.sa (cl (p0 i)).1 p = _; rw [hp0]; exact hπ p i
      dual := fun p a => by show X.sa (cl (D.d a)).1 p = _; rw [hd]; exact X.dual_sa _ p
      degπ := fun i => by show (cl (p0 i)).2 = _; rw [hp0]
      degOne₂ := by show (cl D.o).2 = 0; rw [ho']
      degDual := fun a => by show (cl (D.d a)).2 = -(cl a).2; rw [hd]; rfl
      degm := fun a c e h => by
        obtain ⟨S, hS, hr⟩ := hprod a c
        rw [hr, cnt_apply] at h
        have : cl e ∈ P X (cl a) (cl c) := hS ▸ Multiset.mem_map_of_mem cl (Multiset.count_ne_zero.1 (by exact_mod_cast h))
        obtain ⟨E, -, hE⟩ := Multiset.mem_map.1 this
        show (cl e).2 = (cl a).2 + (cl c).2
        rw [← hE] }
  refine ⟨R, B, inst, D, L, fun ρ => (cl ρ).1, rfl, rfl, fun p ρ => rfl, fun ρ => rfl, fun ρ h0 => ?_⟩
  have h1 := X.orth (cl ρ).1 X.one
  simp only [X.one_sa, Multiset.sum_singleton, map_one, mul_one] at h1
  have e : (ρ = D.o) ↔ (cl ρ).1 = X.one := by
    constructor
    · intro h; rw [h, ho']
    · intro h; exact clinj (by rw [ho']; exact Prod.ext h h0)
  simp only [e]
  exact h1
end SchurFunctorLifts
end
end
section
open NumberField Filter Topology Equiv
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
open RamanujanSelberg CyclicBaseChange
namespace ExteriorTensorFamilies

theorem dep {r : ℕ} {n : Fin r → ℕ} (x : ∀ i, Fin (n i) → ℂ) (y : Σ i, Fin (n i)) :
    x ((finSigmaFinEquiv (n := n)).symm (finSigmaFinEquiv (n := n) y)).1
      ((finSigmaFinEquiv (n := n)).symm (finSigmaFinEquiv (n := n) y)).2 = x y.1 y.2 :=
  congrArg (fun z : Σ i, Fin (n i) => x z.1 z.2) ((finSigmaFinEquiv (n := n)).symm_apply_apply y)

theorem emb_inj {r : ℕ} (n : Fin r → ℕ) (i : Fin r) :
    Function.Injective fun j : Fin (n i) => finSigmaFinEquiv (n := n) ⟨i, j⟩ := by
  intro a b h
  have h' := congrArg (finSigmaFinEquiv (n := n)).symm h
  simp only [Equiv.symm_apply_apply] at h'
  simpa using h'

def emb {r : ℕ} (n : Fin r → ℕ) (i : Fin r) : Fin (n i) ↪ Fin (∑ i, n i) := ⟨_, emb_inj n i⟩

theorem emb_apply {r : ℕ} (n : Fin r → ℕ) (i : Fin r) (j : Fin (n i)) :
    emb n i j = finSigmaFinEquiv (n := n) ⟨i, j⟩ := rfl

theorem filter_eq {r : ℕ} (n : Fin r → ℕ) (i : Fin r) :
    (Finset.univ.filter fun j : Fin (∑ i, n i) => ((finSigmaFinEquiv (n := n)).symm j).1 = i) =
      (Finset.univ : Finset (Fin (n i))).map (emb n i) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb_apply]
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, rfl⟩ := (finSigmaFinEquiv (n := n)).surjective x
    simp only [Equiv.symm_apply_apply] at h
    subst h
    exact ⟨b, rfl⟩
  · rintro ⟨j, rfl⟩
    simp

theorem sa_eq {r : ℕ} (n : Fin r → ℕ) (x : ∀ i, Fin (n i) → ℂ) (i : Fin r) :
    (Finset.univ.filter fun j : Fin (∑ i, n i) => ((finSigmaFinEquiv (n := n)).symm j).1 = i).val.map
      (fun j => x ((finSigmaFinEquiv (n := n)).symm j).1 ((finSigmaFinEquiv (n := n)).symm j).2) =
      Finset.univ.val.map (x i) := by
  rw [filter_eq, Finset.map_val, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro j _
  exact dep x ⟨i, j⟩

theorem sum_eq {r : ℕ} (n : Fin r → ℕ) (β : Fin (∑ i, n i) → ℤ) (i : Fin r) :
    (∑ j with ((finSigmaFinEquiv (n := n)).symm j).1 = i, β j) =
      ∑ j, β (finSigmaFinEquiv (n := n) ⟨i, j⟩) := by
  rw [filter_eq, Finset.sum_map]
  rfl

theorem exists_block_perm {r : ℕ} (n : Fin r → ℕ) (u : Perm (Fin (∑ i, n i)))
    (hu : ∀ x, ((finSigmaFinEquiv (n := n)).symm (u x)).1 = ((finSigmaFinEquiv (n := n)).symm x).1) :
    ∃ σ : ∀ i, Perm (Fin (n i)), ∀ i j,
      u (finSigmaFinEquiv (n := n) ⟨i, j⟩) = finSigmaFinEquiv (n := n) ⟨i, σ i j⟩ := by
  have h1 : ∀ i (j : Fin (n i)), ∃ j' : Fin (n i),
      u (finSigmaFinEquiv (n := n) ⟨i, j⟩) = finSigmaFinEquiv (n := n) ⟨i, j'⟩ := by
    intro i j
    have h := hu (finSigmaFinEquiv (n := n) ⟨i, j⟩)
    rw [Equiv.symm_apply_apply] at h
    obtain ⟨⟨a, b⟩, hy⟩ := (finSigmaFinEquiv (n := n)).surjective (u (finSigmaFinEquiv (n := n) ⟨i, j⟩))
    rw [← hy, Equiv.symm_apply_apply] at h
    simp only at h
    subst h
    exact ⟨b, hy.symm⟩
  choose φ hφ using h1
  have hinj : ∀ i, Function.Injective (φ i) := by
    intro i a b hab
    have : u (finSigmaFinEquiv (n := n) ⟨i, a⟩) = u (finSigmaFinEquiv (n := n) ⟨i, b⟩) := by
      rw [hφ, hφ, hab]
    have := (finSigmaFinEquiv (n := n)).injective (u.injective this)
    simpa using this
  refine ⟨fun i => Equiv.ofBijective (φ i) (Finite.injective_iff_bijective.1 (hinj i)), ?_⟩
  intro i j
  simpa using hφ i j

theorem eigs_zero (n : Fin 0 → ℕ) (l : ∀ i, Dominant (n i)) (x : ∀ i, Fin (n i) → ℂ) : exteriorTensorEigenvalues l x = {1} := by
  have key : ∀ (m : Multiset (Fin 0)) (_ : m = 0) (hu : ∀ i, i ∈ m),
      (Multiset.pi m fun i => eig (l i) (x i)).map (fun c => ∏ i, c i (hu i)) = {1} := by
    intro m hm hu
    subst hm
    simp [Multiset.pi_zero]
  exact key _ rfl _

theorem eigs_one (n : Fin 1 → ℕ) (l : ∀ i, Dominant (n i)) (x : ∀ i, Fin (n i) → ℂ) :
    exteriorTensorEigenvalues l x = eig (l 0) (x 0) := by
  have key : ∀ (m : Multiset (Fin 1)) (_ : m = 0 ::ₘ 0) (hu : ∀ i, i ∈ m),
      (Multiset.pi m fun i => eig (l i) (x i)).map (fun c => ∏ i, c i (hu i)) = eig (l 0) (x 0) := by
    intro m hm hu
    subst hm
    rw [Multiset.pi_cons, Multiset.pi_zero]
    simp [Multiset.Pi.cons_same]
  exact key _ rfl _

theorem indep {F : Type} [Field F] [NumberField F] {r : ℕ} {n : Fin r → ℕ} (S : Finset (Pl F))
    (t : Pl F → ∀ i, Fin (n i) → ℂ) (hg : JointSatakeRelationsDensityZero S t) (𝓕 : Filter (Out F S))
    (h𝓕 : ∀ A, A ∈ 𝓕 ↔ DirichletDensityZero (qo S) Aᶜ)
    (hd : ∀ A : Set (Pl F), upperDens A = 0 ↔ DirichletDensityZero (qo S) {v | v.1 ∈ A})
    (α : Out F S → Fin (∑ i, n i) → ℂˣ)
    (hα : ∀ v j, (α v j : ℂ) = t v.1 ((finSigmaFinEquiv (n := n)).symm j).1 ((finSigmaFinEquiv (n := n)).symm j).2) :
    IndepM (fun j => ((finSigmaFinEquiv (n := n)).symm j).1) α 𝓕 := by
  intro β h0 hs
  have hβ : (fun i (j : Fin (n i)) => β (finSigmaFinEquiv (n := n) ⟨i, j⟩)) ≠ 0 := by
    intro h
    apply h0
    funext x
    obtain ⟨⟨i, j⟩, rfl⟩ := (finSigmaFinEquiv (n := n)).surjective x
    exact congrFun (congrFun h i) j
  have hsum : ∀ i, ∑ j, β (finSigmaFinEquiv (n := n) ⟨i, j⟩) = 0 := by
    intro i
    rw [← sum_eq]
    exact congrFun hs i
  have hn := (hd _).1 (hg _ hβ hsum)
  have hm := (h𝓕 _).2 (by rw [compl_compl]; exact hn)
  refine mem_of_superset hm ?_
  intro v hv he
  apply hv
  refine ⟨v.2, 1, ?_⟩
  rw [evalUnits_monomial] at he
  rw [← he]
  push_cast
  rw [← (finSigmaFinEquiv (n := n)).prod_comp, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [mon, hα, dep (t v.1)]

end ExteriorTensorFamilies
end SchurFunctorLifts
end
end
section
open NumberField Filter Topology Equiv
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
open RamanujanSelberg CyclicBaseChange
namespace ExteriorTensorFamilies

theorem big (hFI : AllR AnalyticInputsForForms) (hC : TotallyRealFunctorialityTheorem) (hB : CyclicBaseChange.A.DirichletMeanRules₂) (hX : SatakeSystemsAndTensorProducts) (hUD : AllUpperDensityComparison) (hRing : RingM)
    (hA3 : A3M) (hMuM : MuM) (hGA : GaloisDataExist) (hME : MeasureDeterminesStructure) (hUC : GaloisDataChamberImplication) (hCL : SchurBlockClassification) (hGT : GelfandTsetlinWeylFormula) (hGT2 : GT2) (hBlk : BlocksAndCharacterProducts)
    {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {r : ℕ} (f : Fin r → Form F) (S : Finset (Pl F))
    (t : Pl F → ∀ i, Fin (f i).n → ℂ) (hsat : ∀ v ∉ S, ∀ i, Sat v (f i).φ (Finset.univ.val.map (t v i)))
    (hgen : JointSatakeRelationsDensityZero S t) (hu : ∀ v ∉ S, ∀ i j, ‖t v i j‖ = 1) (l : ∀ i, Dominant (f i).n)
    (𝓕 : Filter (Out F S)) (hbot : 𝓕.NeBot) (h𝓕 : ∀ A, A ∈ 𝓕 ↔ DirichletDensityZero (qo S) Aᶜ)
    (hN : 2 ≤ ∑ i, (f i).n) :
    ∃ (g : Form F) (c : Out F S → Multiset ℂ), Fam S g c ∧ IsUnitModulusFamily c ∧ DirichletDensityZero (qo S) {v | c v ≠ exteriorTensorEigenvalues l (t v.1)} := by
  have hFIF := hFI F
  have hC2 : C2 F := (hC F).1
  obtain ⟨hPlc, hM1, -⟩ := hFIF.2.2.2 S
  obtain ⟨X, hXf, hXa⟩ := hX.1 F hFIF hC2 S
  have hne : ∀ (v : Out F S) i j, t v.1 i j ≠ 0 := fun v i j h => by
    have := hu v.1 v.2 i j
    rw [h] at this
    simp at this
  have hex : ∀ i, ∃ A, X.sa A = fun v : Out F S => Finset.univ.val.map (t v.1 i) := fun i =>
    hXa (f i) (fun v => Finset.univ.val.map (t v.1 i)) (fun v => hsat v.1 v.2 i) (by
      intro v z hz
      obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hz
      exact hu v.1 v.2 i j)
  choose π hπ using hex
  let e0 := finSigmaFinEquiv (n := fun i => (f i).n)
  let α : Out F S → Fin (∑ i, (f i).n) → ℂˣ := fun v j => Units.mk0 (t v.1 (e0.symm j).1 (e0.symm j).2) (hne v _ _)
  let bk : Fin (∑ i, (f i).n) → Fin r := fun j => (e0.symm j).1
  obtain ⟨R, B, _, D, L, cl, hLα, hLbk, hψ, hrk, hmean⟩ := hRing hB _ _ X (∑ i, (f i).n) r bk α π hPlc hM1 (by
    intro p i
    rw [hπ]
    exact (sa_eq (fun i => (f i).n) (t p.1) i).symm)
  have hI : IndepM L.bk L.α 𝓕 := by
    rw [hLα, hLbk]
    exact indep S t hgen 𝓕 h𝓕 (hUD F hB S hPlc hM1).1 α (fun v j => rfl)
  obtain ⟨⟨φ, hφ⟩, hall⟩ := hA3 (∑ i, (f i).n) r R B D _ L 𝓕 hbot hI
  obtain ⟨g⟩ := hGA (∑ i, (f i).n) R B D hN φ hφ
  obtain ⟨bk', hHom, hA⟩ := hall g
  have hMuG := hMuM hB _ _ hPlc hM1 𝓕 h𝓕 (∑ i, (f i).n) r R B D L g bk' hHom hA hmean
  have hE := hME (∑ i, (f i).n) R B D hN g hMuG
  have hU := hUC (∑ i, (f i).n) R B D hN g hE
  obtain ⟨blk, lam, hS, -⟩ := hCL (∑ i, (f i).n) R B D hN g hE hU
  obtain ⟨-, s0, hs0, -⟩ := (hA ∅).exists
  let e : (Σ i, Fin (f i).n) ≃ Fin (∑ i, (f i).n) := e0.trans s0.symm
  have he : ∀ i j, bk' (e ⟨i, j⟩) = i := by
    intro i j
    rw [← hs0, hLbk]
    simp [e, bk]
  obtain ⟨hEig, hb⟩ := hBlk hGT hGT2
  obtain ⟨ρ, hρ⟩ := hb (∑ i, (f i).n) R B D g.k blk lam hS r (fun i => (f i).n) bk' L.π e he hHom.2 l
  obtain ⟨h, -, hF⟩ := hXf (cl ρ)
  refine ⟨h, X.sa (cl ρ), hF, fun v z hz => (X.card _ v).2 z hz, ?_⟩
  have hmem : {v | X.sa (cl ρ) v = exteriorTensorEigenvalues l (t v.1)} ∈ 𝓕 := by
    filter_upwards [hA {ρ}] with p hp
    obtain ⟨s, hs, hp⟩ := hp
    have h1 := hp ρ (by simp)
    rw [← hψ p ρ, h1, hρ (L.α p ∘ s)]
    obtain ⟨σ, hσ⟩ := exists_block_perm (fun i => (f i).n) (s0.symm.trans s) (by
      intro x
      have h2 := hs (s0.symm x)
      rw [hLbk] at h2
      have h3 := hs0 (s0.symm x)
      rw [hLbk] at h3
      simp only [Equiv.apply_symm_apply] at h3
      simpa [bk, e0, h3] using h2.trans h3.symm)
    rw [← hEig.2 r (fun i => (f i).n) l (t p.1) |>.2.2 σ]
    congr 1
    funext i j
    have h4 := hσ i j
    simp only [Equiv.trans_apply] at h4
    have h5 : (L.α p ∘ s) (e ⟨i, j⟩) = α p (e0 ⟨i, σ i j⟩) := by
      rw [hLα]
      simp only [Function.comp, e, Equiv.trans_apply]
      exact congrArg (α p) h4
    rw [h5]
    exact dep (t p.1) ⟨i, σ i j⟩
  have := (h𝓕 _).1 hmem
  exact this

theorem small (hFI : AllR AnalyticInputsForForms) (h1 : Th1all) {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {r : ℕ}
    (f : Fin r → Form F) (S : Finset (Pl F))
    (t : Pl F → ∀ i, Fin (f i).n → ℂ) (hsat : ∀ v ∉ S, ∀ i, Sat v (f i).φ (Finset.univ.val.map (t v i)))
    (hu : ∀ v ∉ S, ∀ i j, ‖t v i j‖ = 1) (l : ∀ i, Dominant (f i).n)
    (𝓕 : Filter (Out F S)) (h𝓕 : ∀ A, A ∈ 𝓕 ↔ DirichletDensityZero (qo S) Aᶜ)
    (hN : ¬ 2 ≤ ∑ i, (f i).n) :
    ∃ (g : Form F) (c : Out F S → Multiset ℂ), Fam S g c ∧ IsUnitModulusFamily c ∧ DirichletDensityZero (qo S) {v | c v ≠ exteriorTensorEigenvalues l (t v.1)} := by
  have hemp : ∀ A : Set (Out F S), (∀ v, v ∉ A) → DirichletDensityZero (qo S) A := by
    intro A hA
    have := (h𝓕 Aᶜ).1 (mem_of_superset univ_mem fun v _ => hA v)
    rwa [compl_compl] at this
  have hr : r ≤ ∑ i, (f i).n := by
    calc r = ∑ i : Fin r, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => (f i).pos
  obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
  · obtain ⟨o, -, ho⟩ := (hFI F).2.2.1
    refine ⟨o, fun _ => {1}, fun v => ho v.1, ?_, ?_⟩
    · intro v z hz
      have : z = 1 := by simpa using hz
      simp [this]
    · apply hemp
      intro v hv
      exact hv (eigs_zero (fun i => (f i).n) l (t v.1)).symm
  · have hn : (f 0).n = 1 := by
      have := (f 0).pos
      simp at hN
      omega
    have hsub : Subsingleton (Fin (f 0).n) := by
      rw [hn]
      infer_instance
    have hth := h1 F (f 0) S (fun v => t v 0) (fun v hv => hsat v hv 0) (by
      intro β h0 hs
      exfalso
      apply h0
      funext i
      rw [Fintype.sum_subsingleton _ i] at hs
      exact hs)
    obtain ⟨-, -, P, a, hP, -, -, -, hExc, -, -⟩ := hth
    have key : ∀ v : Out F S, a (l 0) v.1 = eig (l 0) (t v.1 0) := fun v =>
      hExc v.1 v.2 (by
        rintro ⟨-, i, j, hij, -⟩
        exact hij (Subsingleton.elim _ _)) (l 0)
    refine ⟨P (l 0), fun v => a (l 0) v.1, fun v => (hP _).2 v.1 v.2, ?_, ?_⟩
    · intro v z hz
      have hz' : z ∈ a (l 0) v.1 := hz
      rw [key] at hz'
      obtain ⟨w, -, rfl⟩ := Multiset.mem_map.1 hz'
      simp [mon, hu v.1 v.2 0]
    · apply hemp
      intro v hv
      apply hv
      show a (l 0) v.1 = _
      rw [key]
      exact (eigs_one (fun i => (f i).n) l (t v.1)).symm

end ExteriorTensorFamilies

theorem endM2 : EndM2 := by
  intro hC hFI hB hX hUD hMu hRing hA3 hMuM hGA hME hUC hCL hGT hGT2 hBlk h1 F _ _ _ r f S t hsat hgen hu l
  obtain ⟨hPlc, hM1, -⟩ := (hFI F).2.2.2 S
  obtain ⟨𝓕, hbot, h𝓕, -⟩ := hMu hB _ _ hPlc hM1
  by_cases hN : 2 ≤ ∑ i, (f i).n
  · exact ExteriorTensorFamilies.big hFI hC hB hX hUD hRing hA3 hMuM hGA hME hUC hCL hGT hGT2 hBlk f S t hsat hgen hu l 𝓕 hbot h𝓕 hN
  · exact ExteriorTensorFamilies.small hFI h1 f S t hsat hu l 𝓕 h𝓕 hN

end SchurFunctorLifts
end
end
section
open NumberField Filter Topology Equiv
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
open RamanujanSelberg CyclicBaseChange
namespace FiniteRelationSeparation

theorem rel_of_fin {n : ℕ} (x : Fin n → ℂˣ) {i j : Fin n} (hij : x i ≠ x j) (h : IsOfFinOrder (x i / x j)) :
    ∃ β : W n, β ≠ 0 ∧ ∑ r, β r = 0 ∧ evC x (laurentMonomial₃ β) = 1 := by
  obtain ⟨m, hm, hp⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  have hne : i ≠ j := fun e => hij (by rw [e])
  refine ⟨(m : ℤ) • (er i - er j), ?_, ?_, ?_⟩
  · intro h0
    have := congrFun h0 i
    simp [er, hne] at this
    omega
  · simp [er, Pi.single_apply, ← Finset.mul_sum, Finset.sum_sub_distrib]
  · rw [evalUnits_monomial]
    have : (∏ r, x r ^ (((m : ℤ) • (er i - er j) : W n) r) : ℂˣ) = (x i / x j) ^ m := by
      have e : ∀ r, x r ^ (((m : ℤ) • (er i - er j) : W n) r) =
          (if r = i then x i ^ (m : ℤ) else 1) * (if r = j then (x j ^ (m : ℤ))⁻¹ else 1) := by
        intro r
        by_cases h1 : r = i
        · subst h1; simp [er, hne]
        · by_cases h2 : r = j
          · subst h2; simp [er, h1]
          · simp [er, h1, h2]
      simp only [e, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
      simp [div_eq_mul_inv, mul_pow]
    rw [this, hp]
    simp

theorem sep2_of_densityZero_torsion {n : ℕ} {ι : Type} {q : ι → ℝ} (α : ι → Fin n → ℂˣ) (𝓕 : Filter ι)
    (h𝓕 : ∀ A, A ∈ 𝓕 ↔ DirichletDensityZero q Aᶜ)
    (h : ∀ β : W n, ∑ i, β i = 0 → DirichletDensityZero q {p | IsOfFinOrder (evC (α p) (laurentMonomial₃ β)) ∧ evC (α p) (laurentMonomial₃ β) ≠ 1}) :
    EventuallyNoNontrivialRootOfUnity α 𝓕 := by
  intro β hs
  refine (h𝓕 _).2 ?_
  convert h β hs using 2
  ext p
  simp

theorem dnull_empty {ι : Type} (q : ι → ℝ) : DirichletDensityZero q (∅ : Set ι) := by
  unfold DirichletDensityZero CyclicBaseChange.A.Mean
  simp

end FiniteRelationSeparation

theorem coreOf : CoreOf := by
  intro hB hRing hUlt hA3 hMu hA1 hA3' hGA hME hUC hCL h9 hGT hGT2 ι q X n α π p₀ h2 hPlc hM1 hsa hI hD
  obtain ⟨R, B, _, D, L, cl, rfl, hψ, hrk, hmean⟩ := hRing hB ι q X n α π hPlc hM1 hsa
  obtain ⟨⟨φ, hφ⟩, hall⟩ := hA3 hUlt n R B D ι L (pure p₀) inferInstance hI
  obtain ⟨g⟩ := hGA n R B D h2 φ hφ
  obtain ⟨hHom, -⟩ := hall g
  obtain ⟨𝓕, -, h𝓕, hmu⟩ := hMu hB ι q hPlc hM1
  have hA : L.A3 g.k 𝓕 := hA3' hA1 n R B D ι L h2 g 𝓕 (FiniteRelationSeparation.sep2_of_densityZero_torsion L.α 𝓕 h𝓕 hD) hHom
  have hE := hME n R B D h2 g (hmu n R B D L g hHom hA hmean)
  have hU := hUC n R B D h2 g hE
  obtain ⟨blk, lam, hS, hb⟩ := hCL n R B D h2 g hE hU
  obtain rfl := hb ⟨L.π, L.hπ⟩
  refine ⟨R, B, _, D, L, cl, g.k, lam, hS, hHom, rfl, hψ, hrk, ?_⟩
  intro ρ l hl
  obtain ⟨z, -, -, -, h4⟩ := SatoTateDichotomy.loc9 L g.k h9 hUlt h2 lam hS hHom p₀
  rcases h4 with h4 | ⟨-, i, j, hij, hfin⟩
  · obtain ⟨-, -, hC, -⟩ := hGT2 hGT
    rw [h4, hl, (hC n l).1]
    unfold eig
    refine Multiset.map_congr rfl fun w _ => ?_
    exact ((hC n l).2.2.2.2.2 _).2 w
  · exfalso
    obtain ⟨β, h0, hs, he⟩ := FiniteRelationSeparation.rel_of_fin (L.α p₀) hij hfin
    exact (mem_pure.1 (hI β h0 hs)) he

theorem endF : IndependentIndexImplication := by
  intro hC hFI hB hX hUD hCore hStQ hPNT hPlN hDT hUlt h9 hGT hGT2 hSW hWD hWE F _ _ _ f S t h2 hsat hun v₀ hv₀ hind
  by_cases hcase : RootOfUnityRelationPositiveDensity S t
  · exact Or.inl hcase
  right
  have hFIF := hFI F
  have hC2 : C2 F := (hC F).1
  obtain ⟨hPlc, hM1, -⟩ := hFIF.2.2.2 S
  obtain ⟨X, hXf, hXa⟩ := hX.1 F hFIF hC2 S
  have hne : ∀ (v : Out F S) i, t v.1 i ≠ 0 := fun v i h => by
    have := hun v.1 v.2 i
    rw [h] at this
    simp at this
  obtain ⟨π, hπ⟩ := hXa f (fun v => Finset.univ.val.map (t v.1)) (fun v => hsat v.1 v.2) (by
    intro v z hz
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
    exact hun v.1 v.2 i)
  let α : Out F S → Fin f.n → ℂˣ := fun v i => Units.mk0 (t v.1 i) (hne v i)
  have hev : ∀ v (β : W f.n), evC (α v) (laurentMonomial₃ β) = mon (t v.1) β := fun v β => MonomialEvaluationIndependence.ev_mon _ _ β
  let p₀ : Out F S := ⟨v₀, hv₀⟩
  have hI : Indep α (pure p₀) := by
    intro β h0 hs
    refine mem_pure.2 ?_
    show evC (α p₀) (laurentMonomial₃ β) ≠ 1
    rw [hev]
    exact hind β h0 hs
  have hD : ∀ β : W f.n, ∑ i, β i = 0 →
      DirichletDensityZero (qo S) {p | IsOfFinOrder (evC (α p) (laurentMonomial₃ β)) ∧ evC (α p) (laurentMonomial₃ β) ≠ 1} := by
    intro β hs
    by_cases h0 : β = 0
    · subst h0
      convert FiniteRelationSeparation.dnull_empty (qo S) using 2
      ext p
      simp
    · have hz : upperDens {v | v ∉ S ∧ ∃ s : Equiv.Perm (Fin f.n), IsOfFinOrder (mon (t v ∘ s) β) ∧
          mon (t v ∘ s) β ≠ 1} = 0 := by
        by_contra hp
        exact hcase ⟨β, h0, hs, pos_iff_ne_zero.mpr hp⟩
      refine SatakeUnitModulus.densityZero_mono hPlc ?_ (((hUD F hB S hPlc hM1).1 _).1 hz)
      intro p hp
      refine ⟨p.2, 1, ?_⟩
      have hp' : IsOfFinOrder (mon (t p.1) β) ∧ mon (t p.1) β ≠ 1 := by
        simpa only [Set.mem_ofPred_eq, hev] using hp
      simpa using hp'
  obtain ⟨R, B, _, D, L, cl, k, lam, hS, hH, hLα, hψ, hrk, hlast⟩ :=
    hCore _ _ X f.n α π p₀ h2 hPlc hM1 (by intro p; rw [hπ]; simp [α]) hI hD
  have hα : ∀ v i, (L.α v i : ℂ) = t v.1 i := by
    intro v i
    rw [hLα]
    simp [α]
  refine hStQ hPNT hPlN hDT hUlt h9 hGT hGT2 hSW hWD hWE F hFIF f.n S t (fun l P => Sat v₀ P.φ (eig l (t v₀)))
    R B D L k lam h2 hun hS hH hα ?_
  intro ρ
  obtain ⟨h, hh, hF⟩ := hXf (cl ρ)
  refine ⟨h, by rw [hh, hrk], ?_, ?_, ?_⟩
  · intro v
    show Sat v.1 h.φ (L.ψ v ρ)
    rw [hψ]
    exact hF v
  · intro v z hz
    have hz' : z ∈ L.ψ v ρ := hz
    rw [hψ] at hz'
    exact (X.card _ v).2 z hz'
  · intro l hl
    have h1 : Sat v₀ h.φ (L.ψ p₀ ρ) := by
      rw [hψ]
      exact hF p₀
    rw [hlast ρ l hl] at h1
    have h3 : (fun i => ((α p₀ i : ℂˣ) : ℂ)) = t v₀ := by
      funext i
      simp [α, p₀]
    rw [h3] at h1
    exact h1

end SchurFunctorLifts
end
end
