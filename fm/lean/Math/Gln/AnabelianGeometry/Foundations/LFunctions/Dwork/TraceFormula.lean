import Gln.AnabelianGeometry.Foundations.Statements.UnramifiedCorrespondence.ArtinHasseSeries
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
open Classical MvPolynomial
namespace PadicSections.G.FunctionFieldLanglands.DworkTheory
variable {R : Type} [CommRing R] {M h : ℕ}
private def bx (v : Fin M → Fin h) : Fin M →₀ ℕ := Finsupp.equivFunOnFinite.symm fun a => (v a : ℕ)
private theorem boxExponent_injective₃ {u v : Fin M → Fin h} (e : bx u = bx v) : u = v := by
  ext a; exact DFunLike.congr_fun e a
private theorem pick {s : ℕ} (hs : 0 < s) (P : MvPolynomial (Fin M) R) (hP : ∀ a ∈ P.support, ∀ i, a i < s * h) (g : (Fin M →₀ ℕ) → R)
    (hg : ∀ a i, ¬ s ∣ a i → g a = 0) : ∑ a ∈ P.support, coeff a P * g a = ∑ v : Fin M → Fin h, coeff (s • bx v) P * g (s • bx v) := by
  symm
  refine Finset.sum_bij_ne_zero (fun v _ _ => s • bx v) (fun v _ h => CompatibilityTheory.MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul h))
    (fun u _ _ v _ _ e => boxExponent_injective₃ ((nsmul_right_inj hs.ne').1 e)) (fun a ha h0 => ?_) fun _ _ _ => rfl
  have hd : ∀ i, s ∣ a i := fun i => by
    by_contra hc; exact right_ne_zero_of_mul h0 (hg a i hc)
  have e : s • bx (fun i => (⟨a i / s, Nat.div_lt_of_lt_mul (hP a ha i)⟩ : Fin h)) = a := by
    ext i; exact Nat.mul_div_cancel' (hd i)
  exact ⟨_, Finset.mem_univ _, by rwa [e], e⟩
private theorem step {q : ℕ} (hq : 0 < q) (P G : MvPolynomial (Fin M) R) (hP : ∀ a ∈ P.support, ∀ i, a i < q * h) (m : Fin M →₀ ℕ) :
    coeff (q • m) (P * expand q G) = ∑ v : Fin M → Fin h, coeff (q • bx v) P * coeff m (monomial (bx v) 1 * G) := by
  have := pick hq P hP (fun a => coeff (q • m) (monomial a 1 * expand q G)) fun a i hi => by
    rw [CompatibilityTheory.MvPolynomial.coeff_monomial_mul']
    split_ifs with hl
    · rw [CompatibilityTheory.MvPolynomial.coeff_expand_of_not_dvd (i := i), mul_zero]
      intro hc
      exact hi ((Nat.dvd_sub_iff_right (hl i) (Dvd.intro _ rfl)).1 hc)
    · rfl
  simp only [← expand_monomial, ← map_mul, CompatibilityTheory.MvPolynomial.coeff_expand_smul _ hq.ne'] at this
  rw [← this]
  conv_lhs => rw [P.as_sum, Finset.sum_mul, CompatibilityTheory.MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← CompatibilityTheory.MvPolynomial.coeff_C_mul, ← mul_assoc, C_mul_monomial, mul_one]
private def gg (q : ℕ) (F : ℕ → MvPolynomial (Fin M) R) (n : ℕ) := ∏ i ∈ Finset.range n, expand (q ^ i) (F i)
private theorem expandProduct_succ (q : ℕ) (F : ℕ → MvPolynomial (Fin M) R) (n : ℕ) : gg q F (n + 1) = F 0 * expand q (gg q (fun i => F (i + 1)) n) := by
  simp only [gg, Finset.prod_range_succ', map_prod, ← expand_mul, pow_zero, expand_one_apply, mul_comm (F 0), pow_succ]
  simp only [mul_comm q]
private theorem sup (P Q : MvPolynomial (Fin M) R) (i : Fin M) {x y : ℕ} (h1 : ∀ a ∈ P.support, a i ≤ x) (h2 : ∀ a ∈ Q.support, a i ≤ y) :
    ∀ a ∈ (P * Q).support, a i ≤ x + y := fun a ha => by
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul _ _ ha)
  exact add_le_add (h1 b hb) (h2 c hc)
private theorem deg {q d : ℕ} (hq : 2 ≤ q) (i : Fin M) (n : ℕ) : ∀ F : ℕ → MvPolynomial (Fin M) R, (∀ j, ∀ a ∈ (F j).support, a i ≤ d) →
    ∀ a ∈ (gg q F n).support, a i ≤ d * (q ^ n - 1) := by
  induction n with
  | zero =>
    intro F _ a ha
    have : a = 0 := by simpa using support_monomial_subset (show a ∈ (monomial 0 (1 : R)).support from ha)
    simp [this]
  | succ n ih =>
    intro F hF a ha
    rw [expandProduct_succ] at ha
    refine (sup _ _ i (hF 0) (y := q * (d * (q ^ n - 1))) (fun b hb => ?_) a ha).trans ?_
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (support_expand_subset _ hb)
      exact Nat.mul_le_mul_left q (ih _ (fun j => hF _) c hc)
    · obtain ⟨k, hk⟩ : ∃ k, q ^ n = k + 1 := ⟨q ^ n - 1, by have := Nat.pow_pos (n := n) (by omega : 0 < q); omega⟩
      rw [pow_succ, hk, Nat.add_sub_cancel, show d + q * (d * k) = d * (1 + k * q) by ring, add_mul]
      exact Nat.mul_le_mul_left d (by omega)
private theorem ent {q : ℕ} (hq : 2 ≤ q) (n : ℕ) : ∀ F : ℕ → MvPolynomial (Fin M) R, (∀ j i, ∀ a ∈ (F j).support, a i < h) → ∀ u w : Fin M → Fin h,
    ((List.range n).map fun i => (Matrix.of fun u w : Fin M → Fin h => coeff (q • bx w) (monomial (bx u) 1 * F i))).prod u w =
      coeff (q ^ n • bx w) (monomial (bx u) 1 * gg q F n) := by
  induction n with
  | zero =>
    intro F _ u w
    simp only [gg, List.range_zero, List.map_nil, List.prod_nil, Finset.range_zero, Finset.prod_empty, mul_one, pow_zero, one_smul, CompatibilityTheory.MvPolynomial.coeff_monomial, Matrix.one_apply]
    exact if_congr ⟨fun e => e ▸ rfl, boxExponent_injective₃⟩ rfl rfl
  | succ n ih =>
    intro F hF u w
    rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map, Matrix.mul_apply, expandProduct_succ, ← mul_assoc, pow_succ', mul_smul, step (h := h) (by omega)]
    · exact Finset.sum_congr rfl fun v _ => congrArg _ (ih (fun i => F (i + 1)) (fun j => hF _) v w)
    · intro a ha i
      have := sup _ _ i (x := u i) (fun b hb => by rw [Finset.mem_singleton.1 (support_monomial_subset hb)]; rfl) (fun b hb => (hF 0 i b hb).le) a ha
      have := (u i).2
      nlinarith
theorem tr_holds : Tr := by
  intro R _ M q n h F μ hq hn hμ hF
  have hF' : ∀ j i, ∀ a ∈ (F j).support, a i < h := fun j i a ha => (monomial_le_degreeOf i ha).trans_lt (hF j i)
  have hQ : 1 < q ^ n := Nat.one_lt_pow (by omega) hq
  have e1 : ∀ i, (Matrix.of fun u w : Fin M → Fin h => if ∀ a, (u a : ℕ) ≤ q * w a then (F i).coeff (Finsupp.equivFunOnFinite.symm fun a => q * w a - u a) else 0) =
      Matrix.of fun u w : Fin M → Fin h => coeff (q • bx w) (monomial (bx u) 1 * F i) := fun i => by
    ext u w
    rw [Matrix.of_apply, Matrix.of_apply, CompatibilityTheory.MvPolynomial.coeff_monomial_mul', one_mul]
    refine if_congr Iff.rfl ?_ rfl
    congr 1; ext a; rfl
  have e2 : ∀ z : Fin M → R, ∏ i ∈ Finset.range n, eval (fun a => z a ^ q ^ i) (F i) = eval z (gg q F n) := fun z => by
    simp only [gg, map_prod, eval_expand]; rfl
  simp only [e1, e2, Matrix.trace, Matrix.diag]
  simp only [CompatibilityTheory.MvPolynomial.eval_eq']
  rw [Finset.sum_comm, Finset.mul_sum]
  simp only [← Finset.mul_sum]
  have e3 : ∀ a : Fin M →₀ ℕ, ∑ z ∈ Fintype.piFinset (fun _ : Fin M => μ), ∏ i, z i ^ a i = ∏ i, if (q ^ n - 1) ∣ a i then ((q ^ n - 1 : ℕ) : R) else 0 := fun a => by
    rw [← Finset.prod_univ_sum (fun _ => μ) fun i z => z ^ a i]; simp only [hμ]
  simp only [e3]
  rw [pick (h := h) (s := q ^ n - 1) (by omega) _ _ _ fun a i hi => Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun w _ => ?_
    have := ent hq n F hF' w w
    have e : q ^ n • bx w = bx w + (q ^ n - 1) • bx w := by rw [add_comm, ← succ_nsmul]; congr 1; omega
    rw [e, CompatibilityTheory.MvPolynomial.coeff_monomial_mul, one_mul] at this
    rw [← this, mul_comm]
    congr 1
    simp
  · intro a ha i
    have h1 := hF 0 i
    have := deg (d := h - 1) hq i n F (fun j a ha => by have := hF' j i a ha; omega) a ha
    exact this.trans_lt (by rw [mul_comm]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
end PadicSections.G.FunctionFieldLanglands.DworkTheory
