import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPartStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Module

private lemma generalized_eigenvector_mul_algHom {K A : Type} [Field K] [CommRing A] [Algebra K A] (g : A →ₐ[K] A) (α β : K) (m : ℕ) :
    ∀ (a b : ℕ) (x y : A), a + b = m → ((g.toLinearMap - α • (1 : End K A)) ^ a) x = 0 →
      ((g.toLinearMap - β • (1 : End K A)) ^ b) y = 0 → ((g.toLinearMap - (α * β) • (1 : End K A)) ^ m) (x * y) = 0 := by
  induction m with
  | zero =>
    intro a b x y h hx hy
    obtain rfl : a = 0 := by omega
    simp only [pow_zero, End.one_apply] at hx ⊢
    rw [hx, zero_mul]
  | succ m ih =>
    intro a b x y h hx hy
    rcases a with _ | a
    · simp only [pow_zero, End.one_apply] at hx
      rw [hx, zero_mul, map_zero]
    rcases b with _ | b
    · simp only [pow_zero, End.one_apply] at hy
      rw [hy, mul_zero, map_zero]
    have e : (g.toLinearMap - (α * β) • (1 : End K A)) (x * y) =
        (g.toLinearMap - α • (1 : End K A)) x * (g.toLinearMap - β • (1 : End K A)) y +
        β • ((g.toLinearMap - α • (1 : End K A)) x * y) + α • (x * (g.toLinearMap - β • (1 : End K A)) y) := by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, End.one_apply, AlgHom.toLinearMap_apply, map_mul]
      simp only [Algebra.smul_def, map_mul]
      ring
    have hy' : ((g.toLinearMap - β • (1 : End K A)) ^ (b + 1)) ((g.toLinearMap - β • (1 : End K A)) y) = 0 := by
      rw [← End.mul_apply, ← pow_succ, pow_succ', End.mul_apply, hy, map_zero]
    have hx1 := hx
    have hy1 := hy
    rw [pow_succ, End.mul_apply] at hx1 hy1
    rw [pow_succ, End.mul_apply, e, map_add, map_add, map_smul, map_smul, ih a (b + 1) _ _ (by omega) hx1 hy',
      ih a (b + 1) _ _ (by omega) hx1 hy, ih (a + 1) b _ _ (by omega) hx hy1]
    simp

open MvPolynomial in
private lemma exists_list_prod_roots_charpoly_of_aeval_eq_smul {K : Type} [Field K] [IsAlgClosed K] {d : ℕ} (M : Matrix (Fin d) (Fin d) K) (n : ℕ)
    (P : MvPolynomial (Fin d) K) (c : K) (hP : P.IsHomogeneous n) (h0 : P ≠ 0)
    (h : aeval (fun i => ∑ k, C (M i k) * X k) P = c • P) :
    ∃ s : List K, s.length = n ∧ s.prod = c ∧ ∀ α ∈ s, M.charpoly.IsRoot α := by
  set g : MvPolynomial (Fin d) K →ₐ[K] MvPolynomial (Fin d) K := aeval (fun i => ∑ k, C (M i k) * X k) with hg
  let S : ℕ → Set K := fun n => {c | ∃ s : List K, s.length = n ∧ s.prod = c ∧ ∀ α ∈ s, M.charpoly.IsRoot α}
  let T : ℕ → Submodule K (MvPolynomial (Fin d) K) := fun n => ⨆ c : S n, End.maxGenEigenspace g.toLinearMap c.1
  have hmul : ∀ a b, T a * T b ≤ T (a + b) := by
    intro a b
    simp only [T, Submodule.iSup_mul, Submodule.mul_iSup]
    refine iSup_le fun β => iSup_le fun α => ?_
    obtain ⟨α, s, h1, h2, h3⟩ := α
    obtain ⟨β, t, k1, k2, k3⟩ := β
    refine le_iSup_of_le ⟨α * β, s ++ t, by simp [h1, k1], by simp [h2, k2], fun x hx => ?_⟩ ?_
    · rcases List.mem_append.1 hx with hx | hx
      exacts [h3 x hx, k3 x hx]
    · refine Submodule.mul_le.2 fun x hx y hy => ?_
      rw [End.mem_maxGenEigenspace] at hx hy ⊢
      obtain ⟨i, hi⟩ := hx
      obtain ⟨j, hj⟩ := hy
      exact ⟨i + j, generalized_eigenvector_mul_algHom g α β _ i j x y rfl hi hj⟩
  let φ : (Fin d → K) →ₗ[K] MvPolynomial (Fin d) K := Fintype.linearCombination K X
  let N : End K (Fin d → K) := Matrix.toLin' M.transpose
  have hφ : ∀ v, g (φ v) = φ (N v) := by
    intro v
    simp only [φ, N, hg, Fintype.linearCombination_apply, map_sum, map_smul, aeval_X, Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [← smul_eq_C_mul, smul_smul, mul_comm]
  have hφ' : ∀ (α : K) (k : ℕ) v, ((g.toLinearMap - α • (1 : End K (MvPolynomial (Fin d) K))) ^ k) (φ v) =
      φ (((N - α • (1 : End K (Fin d → K))) ^ k) v) := by
    intro α k
    induction k with
    | zero => simp
    | succ k ih =>
      intro v
      rw [pow_succ, pow_succ, End.mul_apply, End.mul_apply, ← ih]
      simp [hφ]
  have h1 : ∀ v, φ v ∈ T 1 := by
    intro v
    have hv : v ∈ ⨆ α, N.maxGenEigenspace α := by rw [End.iSup_maxGenEigenspace_eq_top]; trivial
    refine Submodule.iSup_induction (motive := fun v => φ v ∈ T 1) _ hv (fun α v hv => ?_) (by simp)
      (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
    by_cases v0 : v = 0
    · simp [v0]
    have hα : M.charpoly.IsRoot α := by
      rw [← Matrix.charpoly_transpose, ← Matrix.charpoly_toLin', ← End.hasEigenvalue_iff_isRoot_charpoly]
      have : End.HasUnifEigenvalue N α ⊤ := fun hb => v0 (by
        have : v ∈ N.genEigenspace α ⊤ := hv
        rwa [hb] at this)
      exact (End.hasUnifEigenvalue_iff_hasUnifEigenvalue_one (by simp)).1 this
    refine Submodule.mem_iSup_of_mem (⟨α, [α], rfl, by simp, by simpa using hα⟩ : S 1) ?_
    rw [End.mem_maxGenEigenspace] at hv ⊢
    obtain ⟨k, hk⟩ := hv
    exact ⟨k, by rw [hφ', hk, map_zero]⟩
  have hT : ∀ n, homogeneousSubmodule (Fin d) K 1 ^ n ≤ T n := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, Submodule.one_le]
      refine Submodule.mem_iSup_of_mem (⟨1, [], rfl, rfl, by simp⟩ : S 0) ?_
      rw [End.mem_maxGenEigenspace]
      exact ⟨1, by simp⟩
    | succ n ih =>
      rw [pow_succ]
      refine le_trans (mul_le_mul' ih ?_) (hmul n 1)
      rw [homogeneousSubmodule_one_eq_span_X, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      simpa [φ] using h1 (Pi.single i 1)
  have hPT : P ∈ T n := hT n (by rw [homogeneousSubmodule_one_pow]; exact hP)
  by_contra hc
  have hd := End.independent_maxGenEigenspace (g.toLinearMap : End K _) c
  refine h0 (Submodule.disjoint_def.1 hd P ?_ ?_)
  · rw [End.mem_maxGenEigenspace]
    exact ⟨1, by simp [h]⟩
  · refine (iSup_le fun α => ?_ : T n ≤ _) hPT
    exact le_iSup₂_of_le α.1 (fun e => hc (e ▸ α.2)) le_rfl

open MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
section
variable {R : Type} [CommRing R] {d : ℕ} (γ : MvPowerSeries (Fin d) R →ₐ[R] MvPowerSeries (Fin d) R)
  (h0 : ∀ i, constantCoeff (γ (X i)) = 0)
include h0

private lemma homogeneousComponent_map_eq_aeval_linear_part (n : ℕ) (P : MvPolynomial (Fin d) R) (hP : P.IsHomogeneous n) :
    (n : ℕ∞) ≤ (γ P).order ∧ homogeneousComponent n (γ P) =
      (MvPolynomial.aeval (fun i => ∑ k, MvPolynomial.C (coeff (.single k 1) (γ (X i))) * MvPolynomial.X k) P :
        MvPolynomial (Fin d) R) := by
  have hadd : ∀ (n : ℕ) (x y : MvPowerSeries (Fin d) R), (n : ℕ∞) ≤ x.order → (n : ℕ∞) ≤ y.order →
      (n : ℕ∞) ≤ (x + y).order := fun n x y a b => (le_min a b).trans min_order_le_add
  have h1 : ∀ P ∈ MvPolynomial.homogeneousSubmodule (Fin d) R 1, ((1 : ℕ) : ℕ∞) ≤ (γ P).order ∧ homogeneousComponent 1 (γ P) =
      (MvPolynomial.aeval (fun i => ∑ k, MvPolynomial.C (coeff (.single k 1) (γ (X i))) * MvPolynomial.X k) P :
        MvPolynomial (Fin d) R) := by
    intro P hP
    rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X] at hP
    induction hP using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      refine ⟨by simpa using one_le_order_iff_constCoeff_eq_zero.2 (h0 i), ?_⟩
      ext e
      simp only [coeff_homogeneousComponent, MvPolynomial.aeval_X, MvPolynomial.coeff_coe, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_C_mul, MvPolynomial.coe_X, MvPolynomial.coeff_X]
      split_ifs with he
      · obtain ⟨k, rfl⟩ : e ∈ Set.range fun k => Finsupp.single k 1 := by
          rw [Finsupp.range_single_one]; exact he
        simp [Finsupp.single_left_inj]
      · refine (Finset.sum_eq_zero fun k _ => ?_).symm
        rw [if_neg, mul_zero]
        rintro rfl
        simp at he
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [MvPolynomial.coe_add, map_add, hx.2, hy.2]
      exact ⟨hadd _ _ _ hx.1 hy.1, trivial⟩
    | smul a x _ hx =>
      simp only [MvPolynomial.coe_smul, map_smul, hx.2]
      exact ⟨hx.1.trans le_order_smul, trivial⟩
  rw [← MvPolynomial.mem_homogeneousSubmodule, ← MvPolynomial.homogeneousSubmodule_one_pow] at hP
  induction hP using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    refine ⟨by simp, ?_⟩
    have : γ (C r) = C r := γ.commutes r
    ext e
    simp only [MvPolynomial.algebraMap_eq, MvPolynomial.coe_C, this, coeff_homogeneousComponent,
      MvPolynomial.aeval_C, coeff_C, Finsupp.degree_eq_zero_iff]
    split_ifs <;> rfl
  | add x y i _ _ hx hy =>
    simp only [MvPolynomial.coe_add, map_add, hx.2, hy.2]
    exact ⟨hadd _ _ _ hx.1 hy.1, trivial⟩
  | mem_mul m hm i x _ hx =>
    have := h1 m hm
    simp only [MvPolynomial.coe_mul, map_mul]
    rw [show i.succ = 1 + i by omega, homogeneousComponent_mul_of_le_order this.1 hx.1, this.2, hx.2]
    refine ⟨le_trans ?_ le_order_mul, rfl⟩
    rw [Nat.cast_add]
    exact add_le_add this.1 hx.1

private lemma le_order_map_of_le_order [TopologicalSpace R] [T2Space R] (hc : Continuous γ) (m : ℕ) (g : MvPowerSeries (Fin d) R)
    (hg : (m : ℕ∞) ≤ g.order) : (m : ℕ∞) ≤ (γ g).order := by
  refine nat_le_order fun e he => ?_
  have hs := ((WithPiTopology.hasSum_of_monomials_self g).map γ hc).map (coeff e) (WithPiTopology.continuous_coeff R e)
  refine hs.unique ?_
  convert hasSum_zero with k
  simp only [Function.comp]
  by_cases hk : k.degree < m
  · rw [coeff_of_lt_order (f := g) (lt_of_lt_of_le (by exact_mod_cast hk) hg)]
    simp
  · have := (homogeneousComponent_map_eq_aeval_linear_part γ h0 _ _ (MvPolynomial.isHomogeneous_monomial (d := k) (coeff k g) rfl)).1
    rw [MvPolynomial.coe_monomial] at this
    refine coeff_of_lt_order (lt_of_lt_of_le ?_ this)
    exact_mod_cast lt_of_lt_of_le he (not_lt.1 hk)

private lemma aeval_linearPart_eq_constantCoeff_mul [TopologicalSpace R] [T2Space R] (hc : Continuous γ) (f u : MvPowerSeries (Fin d) R) (hf : f ≠ 0)
    (hf0 : constantCoeff f = 0) (h : γ f = u * f) : ∃ (n : ℕ) (P : MvPolynomial (Fin d) R), n ≠ 0 ∧ P.IsHomogeneous n ∧ P ≠ 0 ∧
      MvPolynomial.aeval (fun i => ∑ k, MvPolynomial.C (coeff (.single k 1) (γ (X i))) * MvPolynomial.X k) P =
        MvPolynomial.C (constantCoeff u) * P := by
  have hn := ne_zero_iff_order_finite.1 hf
  set n := f.order.toNat
  let P := MvPolynomial.homogeneousComponent n (f.truncTotal (n + 1))
  have hP : (P : MvPowerSeries (Fin d) R) = homogeneousComponent n f := by
    ext e
    simp only [P, MvPolynomial.coeff_coe, MvPolynomial.coeff_homogeneousComponent, coeff_homogeneousComponent]
    split_ifs with he
    · exact coeff_truncTotal _ (by omega)
    · rfl
  have hH : P.IsHomogeneous n := MvPolynomial.homogeneousComponent_isHomogeneous _ _
  refine ⟨n, P, fun e => ?_, hH, fun e => ?_, ?_⟩
  · exact order_ne_zero_iff_constCoeff_eq_zero.2 hf0 (by rw [← hn, e]; rfl)
  · exact homogeneousComponent_of_order hn (by rw [← hP, e]; simp)
  have ho : ((n + 1 : ℕ) : ℕ∞) ≤ (f - P).order := by
    refine nat_le_order fun e he => ?_
    rw [map_sub, hP, coeff_homogeneousComponent]
    split_ifs with h'
    · simp
    · rw [coeff_of_lt_order, sub_zero]
      rw [← hn]
      exact_mod_cast (by omega)
  have h2 : homogeneousComponent n (γ (f - P)) = 0 :=
    homogeneousComponent_of_lt_order_eq_zero (lt_of_lt_of_le (by exact_mod_cast n.lt_succ_self) (le_order_map_of_le_order γ h0 hc _ _ ho))
  have h3 := homogeneousComponent_mul_of_le_order (f := u) (g := f) (p := 0) (q := n) (by simp) hn.le
  rw [map_sub, map_sub, (homogeneousComponent_map_eq_aeval_linear_part γ h0 n P hH).2, sub_eq_zero, h, ← zero_add n, h3, ← hP] at h2
  apply MvPolynomial.coe_injective
  rw [← h2, MvPolynomial.coe_mul, MvPolynomial.coe_C]
  congr 1
  ext e
  simp only [coeff_homogeneousComponent, coeff_C, Finsupp.degree_eq_zero_iff]
  split_ifs with he
  · rw [he, coeff_zero_eq_constantCoeff_apply]
  · rfl
end

theorem SY_holds₂ : LeadingForms := by
  intro p _ o d _ γ f u hc h0 hf hf0 h
  obtain ⟨n, P, hn, hP, P0, e⟩ := aeval_linearPart_eq_constantCoeff_mul γ h0 hc f u hf hf0 h
  obtain ⟨s, h1, h2, h3⟩ := exists_list_prod_roots_charpoly_of_aeval_eq_smul (Matrix.of fun i k => (coeff (.single k 1) (γ (X i))).1) n
    (MvPolynomial.map o.subtype P) (constantCoeff u).1 (hP.map _)
    (fun e => P0 (MvPolynomial.map_injective _ o.subtype_injective (by simpa using e))) (by
      have := congrArg (MvPolynomial.map o.subtype) e
      rw [map_mul, MvPolynomial.map_C, ← MvPolynomial.smul_eq_C_mul] at this
      refine Eq.trans ?_ this
      generalize P = Q
      induction Q using MvPolynomial.induction_on with
      | C a => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | mul_X a i ha => simp only [map_mul, ha]; simp)
  exact ⟨s, fun e => hn (by rw [← h1, e]; rfl), h2, h3⟩

theorem leadingForms_of_hypothesis (_r0 : R0) : LeadingForms := SY_holds₂

end ProPGrothendieck.MarkedExtensions₂.B
