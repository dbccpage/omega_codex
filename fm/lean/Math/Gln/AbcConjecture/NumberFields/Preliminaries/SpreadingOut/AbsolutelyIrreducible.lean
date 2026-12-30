module
public import Gln.AbcConjecture.NumberFields.Preliminaries.SpreadingOut.GenericEmpty
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.Nilpotent

@[expose] public section

namespace SmoothFamily

universe w

open MvPolynomial

section Factorisation

variable {A σ : Type*} [CommRing A] [Finite σ]

noncomputable def monomialsLE (σ : Type*) [Finite σ] (n : ℕ) : Finset (σ →₀ ℕ) :=
  (Finsupp.finite_of_degree_le (σ := σ) n).toFinset

lemma mem_monomialsLE {n : ℕ} {m : σ →₀ ℕ} :
    m ∈ monomialsLE σ n ↔ (m.sum fun _ e => e) ≤ n := by
  simp only [monomialsLE, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  rfl

abbrev FactorVars (σ : Type*) [Finite σ] (n : ℕ) : Type _ :=
  monomialsLE σ n ⊕ monomialsLE σ n

noncomputable def genericFactor (A σ : Type*) [CommRing A] [Finite σ] (n : ℕ)
    (side : monomialsLE σ n → FactorVars σ n) : MvPolynomial σ (MvPolynomial (FactorVars σ n) A) :=
  ∑ m : monomialsLE σ n, monomial (m : σ →₀ ℕ) (X (side m))

open Classical in
lemma coeff_genericFactor (n : ℕ) (side : monomialsLE σ n → FactorVars σ n) (m : σ →₀ ℕ) :
    (genericFactor A σ n side).coeff m = if h : m ∈ monomialsLE σ n then X (side ⟨m, h⟩) else 0 := by
  classical
  simp only [genericFactor, coeff_sum, coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨m, h⟩]
    · simp
    · intro b _ hb
      rw [ite_eq_right_iff]
      exact fun e => (hb (Subtype.ext e)).elim
    · simp
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [ite_eq_right_iff]
    rintro rfl
    exact (h b.2).elim

omit [Finite σ] in
lemma totalDegree_map_le' {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (p : MvPolynomial σ R) : (map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset f p)

lemma totalDegree_genericFactor_le (n : ℕ) (side : monomialsLE σ n → FactorVars σ n) :
    (genericFactor A σ n side).totalDegree ≤ n := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
  exact (totalDegree_monomial_le _ _).trans (mem_monomialsLE.1 m.2)

noncomputable def factorIdeal (F : MvPolynomial σ A) (n : ℕ) :
    Ideal (MvPolynomial (FactorVars σ n) A) :=
  Ideal.span (Set.range fun m =>
    (genericFactor A σ n Sum.inl * genericFactor A σ n Sum.inr - map C F).coeff m)

abbrev FactorAlgebra (F : MvPolynomial σ A) (n : ℕ) : Type _ :=
  MvPolynomial (FactorVars σ n) A ⧸ factorIdeal F n

lemma exists_factor_of_algHom {K : Type*} [CommRing K] [Algebra A K] (F : MvPolynomial σ A) (n : ℕ)
    (φ : FactorAlgebra F n →ₐ[A] K) :
    ∃ G H : MvPolynomial σ K, G * H = map (algebraMap A K) F ∧ G.totalDegree ≤ n ∧
      H.totalDegree ≤ n := by
  set ψ : MvPolynomial (FactorVars σ n) A →+* K :=
    (φ.comp (Ideal.Quotient.mkₐ A (factorIdeal F n))).toRingHom
  refine ⟨map ψ (genericFactor A σ n Sum.inl), map ψ (genericFactor A σ n Sum.inr), ?_,
    (totalDegree_map_le' _ _).trans (totalDegree_genericFactor_le _ _),
    (totalDegree_map_le' _ _).trans (totalDegree_genericFactor_le _ _)⟩
  have hψC : ψ.comp C = algebraMap A K := by
    ext a
    exact (φ.comp (Ideal.Quotient.mkₐ A (factorIdeal F n))).commutes a
  rw [← sub_eq_zero, ← map_mul, ← hψC, ← map_map, ← map_sub]
  ext m
  rw [coeff_map]
  have hm : (genericFactor A σ n Sum.inl * genericFactor A σ n Sum.inr - map C F).coeff m ∈
      factorIdeal F n := Ideal.subset_span ⟨m, rfl⟩
  change φ (Ideal.Quotient.mk _ _) = _
  rw [Ideal.Quotient.eq_zero_iff_mem.2 hm, map_zero]
  simp

lemma nonempty_algHom_of_factor {K : Type*} [CommRing K] [Algebra A K] (F : MvPolynomial σ A)
    (n : ℕ) (G H : MvPolynomial σ K) (hGH : G * H = map (algebraMap A K) F)
    (hG : G.totalDegree ≤ n) (hH : H.totalDegree ≤ n) :
    Nonempty (FactorAlgebra F n →ₐ[A] K) := by
  classical
  set ψ : MvPolynomial (FactorVars σ n) A →ₐ[A] K :=
    aeval (Sum.elim (fun m => G.coeff (m : σ →₀ ℕ)) (fun m => H.coeff (m : σ →₀ ℕ)))
  have key : ∀ (P : MvPolynomial σ K) (side : monomialsLE σ n → FactorVars σ n),
      P.totalDegree ≤ n → (∀ m, ψ (X (side m)) = P.coeff (m : σ →₀ ℕ)) →
      map ψ.toRingHom (genericFactor A σ n side) = P := by
    intro P side hP hside
    ext m
    rw [coeff_map, coeff_genericFactor]
    split_ifs with h
    · exact hside _
    · symm
      by_contra hne
      exact h (mem_monomialsLE.2 ((le_totalDegree (mem_support_iff.2 hne)).trans hP))
  have hGgen := key G Sum.inl hG fun m => by simp [ψ]
  have hHgen := key H Sum.inr hH fun m => by simp [ψ]
  have hψC : ψ.toRingHom.comp C = algebraMap A K := by
    ext a
    simp
  refine ⟨Ideal.Quotient.liftₐ _ ψ fun x hx => ?_⟩
  have hle : factorIdeal F n ≤ RingHom.ker ψ.toRingHom := by
    refine (Ideal.span_le (I := RingHom.ker ψ.toRingHom)).2 ?_
    rintro _ ⟨m, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, ← coeff_map, map_sub, map_mul, hGgen, hHgen, map_map,
      hψC, hGH, sub_self]
    simp
  exact hle hx

end Factorisation

lemma totalDegree_eq_zero_of_isUnit {K σ : Type*} [Field K] {P : MvPolynomial σ K}
    (h : IsUnit P) : P.totalDegree = 0 :=
  (isUnit_iff_totalDegree_of_isReduced.1 h).2

lemma not_isUnit_of_totalDegree_pos {K σ : Type*} [Field K] {P : MvPolynomial σ K}
    (h : 0 < P.totalDegree) : ¬IsUnit P := fun hu => by
  rw [totalDegree_eq_zero_of_isUnit hu] at h
  exact h.false

lemma isUnit_of_totalDegree_eq_zero {K σ : Type*} [Field K] {P : MvPolynomial σ K} (h0 : P ≠ 0)
    (h : P.totalDegree = 0) : IsUnit P := by
  rw [totalDegree_eq_zero_iff_eq_C] at h
  rw [h] at h0 ⊢
  exact (Ne.isUnit fun hc => h0 (by rw [hc, C_0])).map C

lemma totalDegree_map_eq {A σ K : Type*} [CommRing A] [Field K] (f : A →+* K)
    (F : MvPolynomial σ A) (m : σ →₀ ℕ) (hm : (m.sum fun _ e => e) = F.totalDegree)
    (hc : f (F.coeff m) ≠ 0) : (map f F).totalDegree = F.totalDegree :=
  le_antisymm (totalDegree_map_le' f F)
    (hm ▸ le_totalDegree (mem_support_iff.2 (by rwa [coeff_map])))

theorem exists_forall_irreducible_map {A σ : Type*} (Ω : Type*) [CommRing A] [Finite σ] [Field Ω]
    [IsAlgClosed Ω] [Algebra A Ω] [FaithfulSMul A Ω] (F : MvPolynomial σ A)
    (hF : Irreducible (MvPolynomial.map (algebraMap A Ω) F)) :
    ∃ a : A, a ≠ 0 ∧ ∀ (k : Type w) [Field k] [Algebra A k], algebraMap A k a ≠ 0 →
      Irreducible (MvPolynomial.map (algebraMap A k) F) := by
  classical
  have hinj := FaithfulSMul.algebraMap_injective A Ω
  set d := F.totalDegree with hd
  have hF0 : F ≠ 0 := by
    rintro rfl
    exact hF.ne_zero (map_zero _)
  obtain ⟨m, hmF, hm⟩ := Finset.exists_mem_eq_sup F.support (support_nonempty.2 hF0)
    (fun s => s.sum fun _ e => e)
  have hmd : (m.sum fun _ e => e) = d := hm.symm
  set c := F.coeff m
  have hc : c ≠ 0 := mem_support_iff.1 hmF
  have hcΩ : algebraMap A Ω c ≠ 0 := fun h => hc (hinj (by rw [h, map_zero]))
  have hdΩ : (map (algebraMap A Ω) F).totalDegree = d := totalDegree_map_eq _ F m hmd hcΩ
  have hd1 : 0 < d := by
    rw [← hdΩ, Nat.pos_iff_ne_zero]
    exact fun h => hF.not_isUnit (isUnit_of_totalDegree_eq_zero hF.ne_zero h)
  have hempty : IsEmpty (FactorAlgebra F (d - 1) →ₐ[A] Ω) := by
    refine ⟨fun φ => ?_⟩
    obtain ⟨G, H, hGH, hG, hH⟩ := exists_factor_of_algHom F (d - 1) φ
    have hG0 : G ≠ 0 := by rintro rfl; exact hF.ne_zero (by rw [← hGH, zero_mul])
    have hH0 : H ≠ 0 := by rintro rfl; exact hF.ne_zero (by rw [← hGH, mul_zero])
    have hsum := totalDegree_mul_of_isDomain hG0 hH0
    rw [hGH, hdΩ] at hsum
    rcases hF.isUnit_or_isUnit hGH.symm with hu | hu <;>
      · rw [totalDegree_eq_zero_of_isUnit hu] at hsum
        omega
  obtain ⟨a₁, ha₁, ha₁U⟩ := exists_algebraMap_eq_zero_of_isEmpty_algHom A
    (FactorAlgebra F (d - 1)) Ω hempty
  refine ⟨c * a₁, fun h => ?_, fun k _ _ hk => ?_⟩
  · have := congrArg (algebraMap A Ω) h
    rw [map_mul, map_zero] at this
    exact mul_ne_zero hcΩ (fun h' => ha₁ (hinj (by rw [h', map_zero]))) this
  rw [map_mul] at hk
  have hck : algebraMap A k c ≠ 0 := left_ne_zero_of_mul hk
  have ha₁k : algebraMap A k a₁ ≠ 0 := right_ne_zero_of_mul hk
  have hdk : (map (algebraMap A k) F).totalDegree = d := totalDegree_map_eq _ F m hmd hck
  have hP0 : map (algebraMap A k) F ≠ 0 := by
    intro h
    rw [h, totalDegree_zero] at hdk
    omega
  refine ⟨not_isUnit_of_totalDegree_pos (hdk ▸ hd1), fun G H hGH => ?_⟩
  by_contra hne
  rw [not_or] at hne
  have hG0 : G ≠ 0 := by rintro rfl; exact hP0 (by rw [hGH, zero_mul])
  have hH0 : H ≠ 0 := by rintro rfl; exact hP0 (by rw [hGH, mul_zero])
  have hsum := totalDegree_mul_of_isDomain hG0 hH0
  rw [← hGH, hdk] at hsum
  have hGpos : G.totalDegree ≠ 0 := fun h => hne.1 (isUnit_of_totalDegree_eq_zero hG0 h)
  have hHpos : H.totalDegree ≠ 0 := fun h => hne.2 (isUnit_of_totalDegree_eq_zero hH0 h)
  obtain ⟨φ⟩ := nonempty_algHom_of_factor F (d - 1) G H hGH.symm (by omega) (by omega)
  apply ha₁k
  rw [← φ.commutes, ha₁U, map_zero]

end SmoothFamily
