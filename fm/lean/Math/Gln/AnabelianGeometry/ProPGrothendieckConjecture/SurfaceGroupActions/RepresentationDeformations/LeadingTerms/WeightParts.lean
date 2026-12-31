import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CocycleClause.SimilitudeLifting

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open Matrix Polynomial
attribute [local instance 100] LieRing.ofAssociativeRing
section
variable {K I : Type} [Field K]
theorem iterate_lie_eq_ad_pow {A : Type} [Ring A] [Algebra K A] (a : A) (n : ℕ) (t : A) : (fun t => ⁅a, t⁆)^[n] t = (LieAlgebra.ad K A a ^ n) t := by
  rw [Module.End.pow_apply]; rfl
theorem mem_of_eigenvector_add_mem_invariant {V : Type} [AddCommGroup V] [Module K V] (D : Module.End K V) (P : Submodule K V) (h : ∀ x ∈ P, D x ∈ P) (μ : K) (x r : V)
    (hx : D x = μ • x) (hr : r ∈ Submodule.span K {y | ∃ ν ≠ μ, D y = ν • y}) (hs : x + r ∈ P) : x ∈ P := by
  have h1 : ∃ q : K[X], aeval D q r = 0 ∧ q.eval μ ≠ 0 := by
    clear hs
    induction hr using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨ν, n, e⟩ := hy
      exact ⟨X - C ν, by simp [e], by simpa [sub_eq_zero] using n.symm⟩
    | zero => exact ⟨1, by simp, by simp⟩
    | add y z _ _ a b =>
      obtain ⟨q, q1, q2⟩ := a
      obtain ⟨s, s1, s2⟩ := b
      refine ⟨q * s, ?_, by simp [q2, s2]⟩
      rw [map_add]
      nth_rw 1 [mul_comm q s]
      simp [q1, s1]
    | smul c y _ a =>
      obtain ⟨q, q1, q2⟩ := a
      exact ⟨q, by simp [q1], q2⟩
  obtain ⟨q, q1, q2⟩ := h1
  have h2 : ∀ q : K[X], ∀ y ∈ P, aeval D q y ∈ P := fun q => by
    induction q using Polynomial.induction_on with
    | C c => intro y hy; simpa using P.smul_mem c hy
    | add a b ha hb => intro y hy; simpa using P.add_mem (ha y hy) (hb y hy)
    | monomial n c ih => intro y hy; simpa [pow_succ, ← mul_assoc] using ih _ (h y hy)
  have h3 := h2 q _ hs
  rw [map_add, q1, add_zero, Module.End.aeval_apply_of_mem_apply_eq_smul hx] at h3
  exact (P.smul_mem_iff q2).1 h3
def weightPartsHom (d : I → ℕ) : FreeAlgebra K I →ₐ[K] (FreeAlgebra K I)[X] := FreeAlgebra.lift K fun k => monomial (d k) (FreeAlgebra.ι K k)
theorem eval_one_weightPartsHom (d : I → ℕ) (t : FreeAlgebra K I) : (weightPartsHom d t).eval 1 = t := by
  induction t using FreeAlgebra.induction with
  | grade0 r => simp [Algebra.algebraMap_eq_smul_one]
  | grade1 k => simp [weightPartsHom]
  | mul a b ha hb =>
    rw [map_mul, eval, eval₂_mul_noncomm _ _ fun _ => Commute.one_right _]
    exact congrArg₂ _ ha hb
  | add a b ha hb => simp [ha, hb]
def torusScaling (d : I → ℕ) (c : K) : FreeAlgebra K I →ₐ[K] FreeAlgebra K I := FreeAlgebra.lift K fun k => c ^ (1 - d k : ℤ) • FreeAlgebra.ι K k
theorem torusScaling_generator (d : I → ℕ) (c : K) (k) : torusScaling d c (FreeAlgebra.ι K k) = c ^ (1 - d k : ℤ) • FreeAlgebra.ι K k := by simp [torusScaling]
theorem torusScaling_coeff_weightPartsHom (d : I → ℕ) {c : K} (hc : c ≠ 0) {n : ℕ} {t : FreeAlgebra K I} (ht : t ∈ Submodule.span K (Set.range (FreeAlgebra.ι K : I → _)) ^ n) (j : ℕ) :
    torusScaling d c ((weightPartsHom d t).coeff j) = c ^ (n - j : ℤ) • (weightPartsHom d t).coeff j := by
  induction ht using Submodule.pow_induction_on_left' generalizing j with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, coeff_smul, coeff_one]
    split_ifs with h <;> simp [h]
  | add x y i _ _ a b => simp [a, b]
  | mem_mul x hx i y _ ih =>
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨k, rfl⟩ := hz
      have : weightPartsHom d (FreeAlgebra.ι K k * y) = C (FreeAlgebra.ι K k) * (X ^ d k * weightPartsHom d y) := by
        simp [weightPartsHom, ← C_mul_X_pow_eq_monomial, mul_assoc]
      rw [this, coeff_C_mul, coeff_X_pow_mul']
      split_ifs with h
      · rw [map_mul, ih, torusScaling_generator, smul_mul_smul_comm, ← zpow_add₀ hc, Nat.cast_sub h]
        congr 2; push_cast; ring
      · simp
    | zero => simp
    | add u v _ _ a b => simp only [add_mul, map_add, coeff_add, a, b, smul_add]
    | smul e u _ a => simp only [smul_mul_assoc, map_smul, coeff_smul, a, smul_comm e]
theorem coeff_weightPartsHom_mem [Fintype I] [DecidableEq I] (d : I → ℕ) {c : K} (hc : c ≠ 0) (hi : ∀ z : ℤ, c ^ z = 1 → z = 0) (P : Submodule K (I → FreeAlgebra K I))
    (h : ∀ δ ∈ P, (fun i => c ^ (d i - 1 : ℤ) • torusScaling d c (δ i)) ∈ P)
    {n : ℕ} {δ} (hP : δ ∈ P) (hd : ∀ i, δ i ∈ Submodule.span K (Set.range (FreeAlgebra.ι K : I → _)) ^ n) (j : ℕ) :
    (fun i => (weightPartsHom d (δ i)).coeff (d i + j)) ∈ P := by
  let D : Module.End K (I → FreeAlgebra K I) := LinearMap.pi fun i => (c ^ (d i - 1 : ℤ) • (torusScaling d c).toLinearMap) ∘ₗ LinearMap.proj i
  have hD : ∀ δ i, D δ i = c ^ (d i - 1 : ℤ) • torusScaling d c (δ i) := fun _ _ => rfl
  refine mem_of_eigenvector_add_mem_invariant D P h (c ^ (n - 1 - j : ℤ)) _ (δ - fun i => (weightPartsHom d (δ i)).coeff (d i + j)) ?_ ?_ (by simpa using hP)
  · ext1 i
    rw [hD, torusScaling_coeff_weightPartsHom d hc (hd i), smul_smul, Pi.smul_apply, ← zpow_add₀ hc]
    congr 2; push_cast; ring
  · rw [← Finset.univ_sum_single (δ - _)]
    refine Submodule.sum_mem _ fun i _ => ?_
    have e : (δ - fun i => (weightPartsHom d (δ i)).coeff (d i + j)) i =
        ∑ l ∈ (Finset.range ((weightPartsHom d (δ i)).natDegree + d i + j + 1)).erase (d i + j), (weightPartsHom d (δ i)).coeff l := by
      rw [Finset.sum_erase_eq_sub (by simp), Pi.sub_apply]
      congr 1
      conv_lhs => rw [← eval_one_weightPartsHom d (δ i), eval_eq_sum_range' (n := (weightPartsHom d (δ i)).natDegree + d i + j + 1) (by omega)]
      simp
    rw [e, ← LinearMap.coe_single K, map_sum]
    refine Submodule.sum_mem _ fun l hl => Submodule.subset_span ⟨c ^ (d i - 1 + (n - l) : ℤ), fun e => ?_, ?_⟩
    · refine (Finset.mem_erase.1 hl).1 ?_
      have := hi _ (by rw [zpow_sub₀ hc, e, div_self (zpow_ne_zero _ hc)] : c ^ (d i - 1 + (n - l) - (n - 1 - j) : ℤ) = 1)
      omega
    · ext1 k
      rw [hD]
      by_cases c : k = i
      · subst c; simp [torusScaling_coeff_weightPartsHom d hc (hd k), smul_smul, zpow_add₀ hc]
      · simp [c]
theorem eq_zero_of_natCast_zpow_eq_one₂ [CharZero K] (N : ℕ) (hN : 1 < N) (z : ℤ) (h : (N : K) ^ z = 1) : z = 0 := by
  have : ((N : ℚ) ^ z : ℚ) = 1 := Rat.cast_injective (α := K) (by push_cast; exact h)
  exact (zpow_eq_one_iff_right₀ (by positivity) (by exact_mod_cast hN.ne')).1 this
end
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p}
theorem leadingTerm_zero₂ (m : ℕ) : IsHomogeneousLeadingTerm m (0 : X.I → GeneratorFreeAlgebra X) := ⟨⟨0, fun f _ i => by simp [ev]⟩, fun _ => Submodule.zero_mem _⟩
variable (X) in
def LeadingTermLinearity : Prop := ∀ m (δ δ' : X.I → GeneratorFreeAlgebra X) (c : ℚ_[p]), IsHomogeneousLeadingTerm m δ → IsHomogeneousLeadingTerm m δ' → IsHomogeneousLeadingTerm m (δ + c • δ')
variable (X) in
def LeadingTermSymplecticStability : Prop := ∃ η > 0, ∀ S ∈ symplecticGroup (Fin X.g) ℚ_[p], (∀ i k, ‖(S - 1) i k‖ ≤ η) → ∀ m (δ δ' : X.I → GeneratorFreeAlgebra X), IsHomogeneousLeadingTerm m δ →
    (∀ i, ∑ k, S i k • δ' k = FreeAlgebra.lift ℚ_[p] (fun j => (∑ k, S j k • FreeAlgebra.ι ℚ_[p] k : GeneratorFreeAlgebra X)) (δ i)) → IsHomogeneousLeadingTerm m δ'
def ncH (s1 : LeadingTermLinearity X) (m : ℕ) : Submodule ℚ_[p] (X.I → GeneratorFreeAlgebra X) where
  carrier := {δ | IsHomogeneousLeadingTerm m δ}
  add_mem' a b := by simpa using s1 m _ _ 1 a b
  zero_mem' := leadingTerm_zero₂ m
  smul_mem' c _ a := by simpa using s1 m _ _ c (leadingTerm_zero₂ m) a
def ncd {g : ℕ} (o : Fin g) : Fin g ⊕ Fin g → ℕ := Sum.elim (fun i => if i = o then 0 else 1) fun i => if i = o then 2 else 1
theorem exists_nat_norm_sub_one_le_and_inv (η : ℝ) (h : 0 < η) : ∃ N : ℕ, 1 < N ∧ ‖(N : ℚ_[p]) - 1‖ ≤ η ∧ ‖(N : ℚ_[p])⁻¹ - 1‖ ≤ η := by
  have h1 : Filter.Tendsto (fun n : ℕ => 1 + (p : ℚ_[p]) ^ n) Filter.atTop (nhds 1) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).const_add 1
  have h2 := h1.inv₀ one_ne_zero
  rw [inv_one] at h2
  obtain ⟨n, a, b⟩ := ((Metric.tendsto_nhds.1 h1 η h).and (Metric.tendsto_nhds.1 h2 η h)).exists
  rw [dist_eq_norm] at a b
  exact ⟨1 + p ^ n, by simpa using pow_pos (Fact.out : p.Prime).pos n, by exact_mod_cast a.le, by exact_mod_cast b.le⟩
theorem diagonal_zpow_mem_symplecticGroup {K : Type} [Field K] {g : ℕ} (o : Fin g) {c : K} (hc : c ≠ 0) : (diagonal fun k => c ^ (1 - ncd o k : ℤ)) ∈ symplecticGroup (Fin g) K := by
  rw [SymplecticGroup.mem_iff]
  ext i k
  rcases i with i | i <;> rcases k with k | k <;> simp [J, ncd, one_apply] <;> split_ifs <;> simp_all
theorem norm_diagonal_zpow_sub_one_le {K : Type} [NormedField K] {g : ℕ} (o : Fin g) {c : K} {η : ℝ} (e : 0 < η) (n2 : ‖c - 1‖ ≤ η) (n3 : ‖c⁻¹ - 1‖ ≤ η) (i k) :
    ‖((diagonal fun k => c ^ (1 - ncd o k : ℤ)) - 1 : Matrix _ _ K) i k‖ ≤ η := by
  by_cases c : i = k
  · subst c
    rcases i with i | i <;> simp [ncd] <;> split_ifs <;> simp [*, e.le]
  · simp [c, e.le]
theorem leadingTerm_coeff_weightPartsHom (s1 : LeadingTermLinearity X) (s4 : LeadingTermSymplecticStability X) (o : Fin X.g) {m : ℕ} {δ : X.I → GeneratorFreeAlgebra X} (h : IsHomogeneousLeadingTerm m δ) (j : ℕ) :
    IsHomogeneousLeadingTerm m fun i => (weightPartsHom (ncd o) (δ i)).coeff (ncd o i + j) := by
  obtain ⟨η, e, he⟩ := s4
  obtain ⟨N, n1, n2, n3⟩ := exists_nat_norm_sub_one_le_and_inv (p := p) η e
  have hc : (N : ℚ_[p]) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have h0 := he _ (diagonal_zpow_mem_symplecticGroup o hc) (norm_diagonal_zpow_sub_one_le o e n2 n3)
  simp only [diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h0
  have h1 : ∀ δ ∈ ncH s1 m, (fun i => (N : ℚ_[p]) ^ (ncd o i - 1 : ℤ) • torusScaling (ncd o) (N : ℚ_[p]) (δ i)) ∈ ncH s1 m := fun δ a => by
    refine h0 m δ _ a fun i => ?_
    rw [smul_smul, ← zpow_add₀ hc, sub_add_sub_cancel, sub_self, zpow_zero, one_smul, torusScaling]
  have h2 := coeff_weightPartsHom_mem (ncd o) hc (eq_zero_of_natCast_zpow_eq_one₂ N n1) (ncH s1 m) h1 (δ := δ) h h.2 j
  exact h2
end
end ProPGrothendieck.SurfaceGroupOuterActions.A
