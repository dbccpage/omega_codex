import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.LeadingTerms.AdjointTelescoping

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open Matrix FreeAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
section
variable {R : Type} [CommRing R] {g : ℕ} (o : Fin g) (x : Fin 3 → R) (r s : Fin g ⊕ Fin g → R)
def symplecticFormOffHandle : R := ∑ i ∈ Finset.univ.erase o, (r (.inl i) * s (.inr i) - r (.inr i) * s (.inl i))
def triangularConePoint (i : Fin g ⊕ Fin g) : Matrix (Fin 3) (Fin 3) R :=
  if i = .inl o then diagonal x else if i = .inr o then !![0, 0, -symplecticFormOffHandle o r s; 0, 0, 0; 0, 0, 0] else !![0, (x 0 - x 2) * r i, 0; 0, 0, s i; 0, 0, 0]
theorem triangularConePoint_inl : triangularConePoint o x r s (.inl o) = diagonal x := by simp [triangularConePoint]
theorem triangularConePoint_inr : triangularConePoint o x r s (.inr o) = !![0, 0, -symplecticFormOffHandle o r s; 0, 0, 0; 0, 0, 0] := by simp [triangularConePoint]
theorem triangularConePoint_of_ne {i : Fin g ⊕ Fin g} (h : i ≠ .inl o ∧ i ≠ .inr o) : triangularConePoint o x r s i = !![0, (x 0 - x 2) * r i, 0; 0, 0, s i; 0, 0, 0] := by simp [triangularConePoint, h.1, h.2]
theorem mu_triangularConePoint_self : mu (triangularConePoint o x r s) (triangularConePoint o x r s) = 0 := by
  have h : ∀ i ∈ Finset.univ.erase o, triangularConePoint o x r s (.inl i) * triangularConePoint o x r s (.inr i) - triangularConePoint o x r s (.inr i) * triangularConePoint o x r s (.inl i) =
      (r (.inl i) * s (.inr i) - r (.inr i) * s (.inl i)) • !![0, 0, x 0 - x 2; 0, 0, 0; 0, 0, 0] := by
    intro i hi
    have hi := Finset.ne_of_mem_erase hi
    rw [triangularConePoint_of_ne (i := .inl i) _ _ _ _ (by simpa using hi), triangularConePoint_of_ne (i := .inr i) _ _ _ _ (by simpa using hi)]
    ext k l; fin_cases k <;> fin_cases l <;> simp; ring
  rw [mu, ← Finset.add_sum_erase _ _ (Finset.mem_univ o), Finset.sum_congr rfl h, ← Finset.sum_smul, triangularConePoint_inl, triangularConePoint_inr]
  change _ + symplecticFormOffHandle o r s • _ = _
  clear h
  ext k l; fin_cases k <;> fin_cases l <;> simp [vecMul_diagonal]; ring
theorem triangularConePoint_word_apply_zero_two {u v : Fin g ⊕ Fin g} (hu : u ≠ .inl o ∧ u ≠ .inr o) (hv : v ≠ .inl o ∧ v ≠ .inr o) (i j k : ℕ) :
    (diagonal x ^ i * triangularConePoint o x r s u * diagonal x ^ j * triangularConePoint o x r s v * diagonal x ^ k) 0 2 = (x 0 - x 2) * (r u * s v * (x 0 ^ i * x 1 ^ j * x 2 ^ k)) := by
  rw [triangularConePoint_of_ne _ _ _ _ hu, triangularConePoint_of_ne _ _ _ _ hv, diagonal_pow, diagonal_pow, diagonal_pow, mul_diagonal, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [mul_diagonal, diagonal_mul]
  simp; ring
end
section
variable {K : Type} [Field K] {g : ℕ} (o : Fin g)
theorem lift_eq_zero_of_mem_span_mu {A : Type} [Ring A] [Algebra K A] (Y : Fin g ⊕ Fin g → A) (h : mu Y Y = 0) {t : FreeAlgebra K (Fin g ⊕ Fin g)}
    (ht : t ∈ TwoSidedIdeal.span {mu (ι K) (ι K)}) : FreeAlgebra.lift K Y t = 0 := by
  have : TwoSidedIdeal.span {mu (ι K) (ι K)} ≤ TwoSidedIdeal.ker (FreeAlgebra.lift K Y) := by
    rw [TwoSidedIdeal.span_le]
    rintro _ rfl
    simpa [TwoSidedIdeal.mem_ker, mu] using h
  exact (TwoSidedIdeal.mem_ker _).1 (this ht)
variable (K) in
def twoLetterOffHandleSpan : Submodule K (FreeAlgebra K (Fin g ⊕ Fin g)) := Submodule.span K {t | ∃ (i j k : ℕ) (u v : Fin g ⊕ Fin g), (u ≠ .inl o ∧ u ≠ .inr o) ∧ (v ≠ .inl o ∧ v ≠ .inr o) ∧
  t = ι K (.inl o) ^ i * ι K u * ι K (.inl o) ^ j * ι K v * ι K (.inl o) ^ k}
def polynomialToWords (u v : Fin g ⊕ Fin g) : MvPolynomial (Fin 3) K →ₗ[K] FreeAlgebra K (Fin g ⊕ Fin g) := (MvPolynomial.basisMonomials (Fin 3) K).constr K
  fun d => ι K (.inl o) ^ d 0 * ι K u * ι K (.inl o) ^ d 1 * ι K v * ι K (.inl o) ^ d 2
theorem polynomialToWords_monomial (u v : Fin g ⊕ Fin g) (i j k : ℕ) : polynomialToWords o u v (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j * MvPolynomial.X 2 ^ k) =
    ι K (.inl o) ^ i * ι K u * ι K (.inl o) ^ j * ι K v * ι K (.inl o) ^ k := by
  have : (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j * MvPolynomial.X 2 ^ k : MvPolynomial (Fin 3) K) =
      MvPolynomial.basisMonomials (Fin 3) K (Finsupp.single 0 i + Finsupp.single 1 j + Finsupp.single 2 k) := by
    simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul]
  rw [this, polynomialToWords, Module.Basis.constr_basis]
  simp
def ndR (u v : Fin g ⊕ Fin g) : FreeAlgebra K (Fin g ⊕ Fin g) →ₐ[K] Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) K) :=
  FreeAlgebra.lift K (triangularConePoint o MvPolynomial.X (Pi.single u 1) (Pi.single v 1))
theorem exists_eq_sum_polynomialToWords {t : FreeAlgebra K (Fin g ⊕ Fin g)} (ht : t ∈ twoLetterOffHandleSpan K o) : ∃ P : _ → _ → MvPolynomial (Fin 3) K,
    (∀ u v, ndR o u v t 0 2 = (MvPolynomial.X 0 - MvPolynomial.X 2) * P u v) ∧ t = ∑ u, ∑ v, polynomialToWords o u v (P u v) := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨i, j, k, u, v, hu, hv, rfl⟩ := ht
    refine ⟨fun u' v' => if u = u' then if v = v' then MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j * MvPolynomial.X 2 ^ k else 0 else 0, fun u' v' => ?_, ?_⟩
    · simp only [ndR, map_mul, map_pow, lift_ι_apply, triangularConePoint_inl, triangularConePoint_word_apply_zero_two _ _ _ _ hu hv, Pi.single_apply]
      split_ifs <;> simp
    · rw [Finset.sum_eq_single u (fun c _ h => by simp [h.symm]) (by simp), Finset.sum_eq_single v (fun c _ h => by simp [h.symm]) (by simp)]
      simp only [if_true, polynomialToWords_monomial]
  | zero => exact ⟨0, by simp, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨P, p1, p2⟩ := ha
    obtain ⟨Q, q1, q2⟩ := hb
    refine ⟨P + Q, fun u v => ?_, ?_⟩
    · simp only [map_add, Matrix.add_apply, p1, q1, Pi.add_apply, mul_add]
    · simp only [map_add, Pi.add_apply, Finset.sum_add_distrib, ← p2, ← q2]
  | smul c a _ ha =>
    obtain ⟨P, p1, p2⟩ := ha
    refine ⟨c • P, fun u v => ?_, ?_⟩
    · simp only [map_smul, Matrix.smul_apply, p1, Pi.smul_apply, mul_smul_comm]
    · simp only [map_smul, Pi.smul_apply, ← Finset.smul_sum, ← p2]
theorem pow_mul_mul_pow_sub_mem_span_mu (j : ℕ) : ∀ i : ℕ, ∃ t ∈ twoLetterOffHandleSpan K o, ι K (.inl o) ^ i * ι K (.inr o) * ι K (.inl o) ^ j - (ι K (.inl o) ^ (i + j) * ι K (.inr o) + t) ∈
    TwoSidedIdeal.span {mu (ι K : Fin g ⊕ Fin g → _) (ι K)} := by
  induction j with
  | zero => intro i; exact ⟨0, zero_mem _, by simp⟩
  | succ j ih =>
    intro i
    obtain ⟨t, ht, h⟩ := ih (i + 1)
    refine ⟨t + ι K (.inl o) ^ i * (∑ c ∈ Finset.univ.erase o, (ι K (.inl c) * ι K (.inr c) - ι K (.inr c) * ι K (.inl c))) * ι K (.inl o) ^ j, add_mem ht ?_, ?_⟩
    · rw [Finset.mul_sum, Finset.sum_mul]
      refine sum_mem fun c hc => ?_
      have hc := Finset.ne_of_mem_erase hc
      rw [mul_sub, sub_mul]
      exact sub_mem (Submodule.subset_span ⟨i, 0, j, .inl c, .inr c, by simpa using hc, by simpa using hc, by simp [mul_assoc]⟩)
        (Submodule.subset_span ⟨i, 0, j, .inr c, .inl c, by simpa using hc, by simpa using hc, by simp [mul_assoc]⟩)
    · convert TwoSidedIdeal.sub_mem _ h (TwoSidedIdeal.mul_mem_right _ _ (ι K (.inl o) ^ j) (TwoSidedIdeal.mul_mem_left _ (ι K (.inl o) ^ i) _
        (TwoSidedIdeal.subset_span (Set.mem_singleton _)))) using 1
      rw [mu, ← Finset.add_sum_erase _ _ (Finset.mem_univ o), show i + 1 + j = i + (j + 1) by omega, pow_succ _ i, pow_succ' _ j]
      noncomm_ring
theorem twoSidedIdeal_smul_mem {A : Type} [Ring A] [Algebra K A] (J : TwoSidedIdeal A) (c : K) {t : A} (h : t ∈ J) : c • t ∈ J := by
  rw [Algebra.smul_def]; exact J.mul_mem_left _ _ h
theorem mem_relation_ideal_of_commute_generator (hg : 2 ≤ g) (m : ℕ) {y : FreeAlgebra K (Fin g ⊕ Fin g)}
    (hy : y ∈ Submodule.span K ((fun f : Fin (m + 1) → Fin g ⊕ Fin g => ((List.ofFn f).map (ι K)).prod) '' {f | lengthSubWeight (.inl o) (.inr o) (List.ofFn f) = 2}))
    (h : ⁅ι K (.inl o : Fin g ⊕ Fin g), y⁆ ∈ TwoSidedIdeal.span {mu (ι K : Fin g ⊕ Fin g → _) (ι K)}) : y ∈ TwoSidedIdeal.span {mu (ι K : Fin g ⊕ Fin g → _) (ι K)} := by
  have h1 : ∃ (c : K), ∃ t ∈ twoLetterOffHandleSpan K o, y - (c • (ι K (.inl o) ^ m * ι K (.inr o)) + t) ∈ TwoSidedIdeal.span {mu (ι K : Fin g ⊕ Fin g → _) (ι K)} := by
    clear h
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨f, hf, rfl⟩ := hy
      rcases (list_prod_map_eq_pow_mul_cases _ _ (ι K) _).2.2 hf with ⟨i, j, e, p⟩ | p
      · obtain rfl : m = i + j := by rw [List.length_ofFn] at e; omega
        obtain ⟨t, ht, q⟩ := pow_mul_mul_pow_sub_mem_span_mu (K := K) o j i
        exact ⟨1, t, ht, by beta_reduce; rwa [p, one_smul]⟩
      · exact ⟨0, _, Submodule.subset_span p, by simp⟩
    | zero => exact ⟨0, 0, zero_mem _, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨c, t, ht, p⟩ := ha
      obtain ⟨d, s, hs, q⟩ := hb
      exact ⟨c + d, t + s, add_mem ht hs, by convert TwoSidedIdeal.add_mem _ p q using 1; module⟩
    | smul d a _ ha =>
      obtain ⟨c, t, ht, p⟩ := ha
      exact ⟨d * c, d • t, Submodule.smul_mem _ _ ht, by convert twoSidedIdeal_smul_mem _ d p using 1; module⟩
  obtain ⟨c, t, ht, p⟩ := h1
  obtain ⟨P, p1, p2⟩ := exists_eq_sum_polynomialToWords o ht
  have hx : (MvPolynomial.X 0 - MvPolynomial.X 2 : MvPolynomial (Fin 3) K) ≠ 0 := sub_ne_zero.2 fun e => by simpa using MvPolynomial.X_injective e
  have h2 : ∀ u v, c • (MvPolynomial.X 0 ^ m * -symplecticFormOffHandle o (Pi.single u 1) (Pi.single v 1)) + (MvPolynomial.X 0 - MvPolynomial.X 2) * P u v = 0 := by
    intro u v
    have e1 : ndR o u v _ = 0 := lift_eq_zero_of_mem_span_mu _ (mu_triangularConePoint_self _ _ _ _) h
    have e2 : ndR o u v _ = 0 := lift_eq_zero_of_mem_span_mu _ (mu_triangularConePoint_self _ _ _ _) p
    have ea : ndR (K := K) o u v (ι K (.inl o)) = diagonal MvPolynomial.X := by rw [ndR, lift_ι_apply, triangularConePoint_inl]
    have e3 : ndR o u v y 0 2 = 0 := by
      have := congrFun (congrFun e1 0) 2
      rw [Ring.lie_def, map_sub, map_mul, map_mul, ea, Matrix.sub_apply, diagonal_mul, mul_diagonal, mul_comm _ (MvPolynomial.X 2), ← sub_mul] at this
      exact (mul_eq_zero.1 this).resolve_left hx
    rw [map_sub, sub_eq_zero] at e2
    rw [e2, map_add, Matrix.add_apply, p1, map_smul, Matrix.smul_apply, map_mul, map_pow, ea, diagonal_pow, diagonal_mul, ndR, lift_ι_apply, triangularConePoint_inr] at e3
    simpa using e3
  have : Nontrivial (Fin g) := Fin.nontrivial_iff_two_le.2 hg
  obtain ⟨o', ho⟩ := exists_ne o
  have hc : c = 0 := by
    have e := congrArg (MvPolynomial.eval fun _ => (1 : K)) (h2 (.inl o') (.inr o'))
    have e' : symplecticFormOffHandle (R := MvPolynomial (Fin 3) K) o (Pi.single (.inl o') 1) (Pi.single (.inr o') 1) = 1 := by
      rw [symplecticFormOffHandle, Finset.sum_eq_single o' (fun c _ h => by simp [h]) (by simp [ho])]; simp
    simpa [e'] using e
  have hP : ∀ u v, P u v = 0 := fun u v => by simpa [hc, hx] using h2 u v
  simpa [hc, p2, hP] using p
end
end ProPGrothendieck.SurfaceGroupOuterActions.A
