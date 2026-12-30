import Gln.ForMathlib.Elimination.Specialization.BoundedGenericPoints

open MvPolynomial Set

namespace Size

variable {k R ι κ : Type*} [Field k] [CommRing R] [IsDomain R] [Algebra k R] [Fintype ι]
  {σ : GrowthScale} {s n : ℕ} {S : Set k} {w : ι → R} (card : Fintype.card ι ≤ σ.dim s)

include card in
theorem exists_small_irreducible_relation {e : Option κ ≃ ι}
    (free : AlgebraicIndependent k (w ∘ e ∘ some))
    (small : w (e none) ∈ smallRoots (σ s) (algebraMap k R '' S ∪ range (w ∘ e ∘ some))) :
    ∃ Q : MvPolynomial ι k, Irreducible Q ∧ Q.totalDegree ≤ σ s ∧
      (∀ m, Q.coeff m ∈ factorCoeffs (σ (s + 5)) S) ∧ ∀ P, aeval w P = 0 ↔ Q ∣ P := by
  have others : range (w ∘ e ∘ some) ⊆ w '' {e none}ᶜ :=
    range_subset_iff.2 fun j ↦ ⟨e j, by simp, rfl⟩
  obtain ⟨P, hP, ne, root⟩ : ∃ P ∈ smallPolysOver (σ s) S ι, P ≠ 0 ∧ aeval w P = 0 :=
    hasSmallRelation_iff_exists_aeval_eq_zero.1
      (.of_mem_smallRoots (smallRoots_mono le_rfl (by gcongr) small))
  obtain ⟨Q, zero, prime⟩ :=
    (RingHom.ker_isPrime (aeval w)).exists_mem_prime_of_ne_bot fun bot ↦ ne (bot.le root)
  have minimal : ∀ P, aeval w P = 0 ↔ Q ∣ P := free.aeval_eq_zero_iff_dvd prime.irreducible zero
  obtain ⟨c, c_ne, degree, multiple⟩ :=
    exists_smul_coeff_mem_factorCoeffs card hP ne ((minimal P).1 root)
  have associated : Associated Q (c • Q) :=
    smul_eq_C_mul Q c ▸ associated_unit_mul_right _ _ (c_ne.isUnit.map C)
  exact ⟨c • Q, associated.irreducible prime.irreducible, degree, multiple,
    fun P ↦ (minimal P).trans associated.dvd_iff_dvd_left⟩

theorem sum_X_mul_C_mem_smallRoots (card : Fintype.card ι ≤ σ.dim (s + 1)) {u : κ → R}
    (small : ∀ i, w i ∈ smallRoots (σ s) (algebraMap k R '' S ∪ range u)) :
    ∑ i, X i * C (w i) ∈ smallRoots (σ (s + 14))
      (algebraMap k (MvPolynomial ι R) '' S ∪ range (Sum.elim X (C ∘ u))) := by
  set G := algebraMap k (MvPolynomial ι R) '' S ∪ range (Sum.elim X (C ∘ u))
  have constants : C '' (algebraMap k R '' S ∪ range u) ⊆ G := by
    rintro _ ⟨_, ⟨c, hc, rfl⟩ | ⟨j, rfl⟩, rfl⟩
    exacts [.inl ⟨c, hc, rfl⟩, .inr ⟨.inr j, rfl⟩]
  have coefficients (i) : C (w i) ∈ smallRoots (σ s) G :=
    smallRoots_mono le_rfl constants ((map_mem_smallRoots_iff (C_injective ..)).2 (small i))
  have form : ∑ i, X i * C (w i) ∈ smallPolyValues (σ (s + 3)) (G ∪ range (C ∘ w)) := by
    unfold G
    small
  exact mem_smallRoots_trans_range (by small) (mem_smallRoots_of_mem_smallPolyValues form)
    (by small)

variable [CharZero k] [Fintype κ] {u : κ → R} (hu : AlgebraicIndependent k u)
include hu

theorem sum_smul_pderiv_eq_zero_iff {x : Option (ι ⊕ κ) → MvPolynomial ι R}
    (hx : x = (·.elim (∑ i, X i * C (w i)) (Sum.elim X (C ∘ u)))) {Q : MvPolynomial _ k}
    (Q_ne : Q ≠ 0) (minimal : ∀ P, aeval x P = 0 ↔ Q ∣ P) (c : ι → k) :
    ∑ i, c i • pderiv (some (.inl i)) Q = 0 ↔ ∑ i, c i • w i = 0 := by
  classical
  have simple : aeval x (pderiv none Q) ≠ 0 := by
    subst hx
    exact (hu.sumElim_comp (algebraicIndependent_X ..)).aeval_pderiv_ne_zero Q_ne minimal
  have chain (i) : aeval x (pderiv none Q) * C (w i) + aeval x (pderiv (some (.inl i)) Q) = 0 :=
    let δ := (pderiv (R := R) i).restrictScalars k
    calc _ = ∑ o, aeval x (pderiv o Q) • δ (x o) := by simp [δ, hx, Pi.single_apply]
      _ = δ (aeval x Q) := (δ.map_aeval_eq_sum_pderiv x Q).symm
      _ = 0 := by simp [(minimal Q).2]
  set D := ∑ i, c i • pderiv (some (.inl i)) Q
  have value : aeval x D = -aeval x (pderiv none Q) * C (∑ i, c i • w i) := by
    simp [D, eq_neg_of_add_eq_zero_right (chain _), Finset.mul_sum, Algebra.smul_def, mul_left_comm]
  refine ⟨fun zero ↦ by simpa [zero, simple, -map_sum] using value, fun zero ↦ ?_⟩
  by_contra ne
  have lower (o) : (pderiv o Q).totalDegree ≤ Q.totalDegree - 1 := by
    obtain zero | ne := eq_or_ne (pderiv o Q) 0
    · simp [zero]
    · exact Nat.le_sub_one_of_lt (totalDegree_pderiv_lt ne)
  have dvd : Q ∣ D := (minimal D).1 (by simp [value, zero])
  have le : Q.totalDegree ≤ Q.totalDegree - 1 := (totalDegree_le_of_dvd_of_isDomain dvd ne).trans
    (totalDegree_finsetSum_le fun i _ ↦ (totalDegree_smul_le ..).trans (lower _))
  have pos : 0 < Q.totalDegree := (totalDegree_pderiv_lt (ne_zero_of_map simple)).pos
  omega

variable (few : Fintype.card κ ≤ σ.dim s)
include few

theorem hasSmallLinearRelations_smallRoots (le : n ≤ σ.dim s) :
    HasSmallLinearRelations n (smallPolyValues (σ (s + 19)) (factorCoeffs (σ (s + 19)) S))
      (smallRoots (σ s) (algebraMap k R '' S ∪ range u)) := by
  refine ⟨zero_mem_smallPolyValues, fun m hm v hv free c hc ↦ ?_⟩
  let w (o : Option (Fin m)) := o.elim (-∑ i, c i • v i) v
  let θ : MvPolynomial (Option (Fin m)) R := ∑ o, X o * C (w o)
  let y : Option (Fin m) ⊕ κ → MvPolynomial (Option (Fin m)) R := Sum.elim X (C ∘ u)
  have root : θ ∈ smallRoots (σ (s + 14)) (algebraMap k _ '' S ∪ range y) :=
    sum_X_mul_C_mem_smallRoots (by small) (Option.rec hc hv)
  let x (o : Option _) := o.elim θ y
  set U := factorCoeffs (σ (s + 19)) S
  obtain ⟨Q, irreducible, degree, coeff_mem : ∀ α, Q.coeff α ∈ U, minimal⟩ :=
    exists_small_irreducible_relation (w := x) (e := .refl _) (by small)
      (hu.sumElim_comp (algebraicIndependent_X ..)) root
  let D (o) := pderiv (some (.inl o)) Q
  have small (o) : D o ∈ smallPolysOver (σ (s + 17)) U _ := pderiv_mem_smallPolysOver
    (mem_smallPolysOver_of_support_subset (by small) degree subset_rfl coeff_mem) _
  have same : ∀ e : _ → k, ∑ o, e o • D o = 0 ↔ ∑ o, e o • w o = 0 :=
    sum_smul_pderiv_eq_zero_iff hu rfl irreducible.ne_zero minimal
  have D_free : LinearIndependent k (D ∘ some) := Fintype.linearIndependent_iff.2 fun e zero ↦
    Fintype.linearIndependent_iff.1 free e (by simpa [w] using (same (·.elim 0 e)).1 (by simpa))
  have first : -∑ i, c i • D (some i) = D none :=
    neg_eq_of_add_eq_zero_left (by simpa using (same (·.elim 1 c)).2 (by simp [w]))
  have cramer : HasSmallLinearRelations (σ (s + 17)) (smallPolyValues (σ (s + 19)) U)
      (smallPolysOver (σ (s + 17)) U (Option (Option (Fin m) ⊕ κ))) :=
    hasSmallLinearRelations_smallPolysOver (σ.two_mul_sq_le _)
  exact cramer.exists_mul_mem m (by small) _ (small <| some ·) D_free c (first ▸ small none)

theorem mem_span_of_sum_smul_eq_zero (hσ : σ.Absorbs id) {μ : Type*} [Fintype μ]
    (card : Fintype.card ι ≤ σ s) (card' : Fintype.card μ ≤ σ s) {v : ι → μ → R}
    (small : ∀ i a, v i a ∈ smallRoots (σ s) (algebraMap k R '' S ∪ range u))
    {c : ι → k} (zero : ∑ i, c i • v i = 0) :
    c ∈ Submodule.span k {e | (∀ i, e i ∈ smallRoots (σ (s + 53)) S) ∧ ∑ i, e i • v i = 0} := by
  let M (i) : MvPolynomial μ R := ∑ a, X a * C (v i a)
  have same (e : ι → k) : ∑ i, e i • v i = 0 ↔ ∑ i, e i • M i = 0 := by
    rw [← map_eq_zero_iff _ (linearIndependent_X μ R).fintypeLinearCombination_injective]
    simp [M, Fintype.linearCombination_apply, Finset.smul_sum, mul_comm (X _), C_mul']
  let G : Set (MvPolynomial μ R) := algebraMap k _ '' S ∪ range (Sum.elim X (C ∘ u))
  have forms (i) : M i ∈ smallRoots (σ (s + 14)) G :=
    sum_X_mul_C_mem_smallRoots (by small) (small i)
  have relations : HasSmallLinearRelations (σ s) (smallRoots (σ (s + 53)) S)
      (smallRoots (σ (s + 14)) G) :=
    (hasSmallLinearRelations_smallRoots (hu.sumElim_comp (algebraicIndependent_X ..)) (by small)
      (by small)).mono (smallPolyValues_factorCoeffs_subset hσ) subset_rfl
  simp only [same] at zero ⊢
  exact relations.mem_span (Nat.le_succ_of_le card) forms zero

theorem exists_sum_smul_eq_of_sum_smul_eq (hσ : σ.Absorbs id) {μ : Type*} [Fintype μ]
    (card : Fintype.card ι < σ s) (card' : Fintype.card μ ≤ σ s) {v : ι → μ → R} {b : μ → R}
    (small : ∀ i a, v i a ∈ smallRoots (σ s) (range u))
    (right : ∀ a, b a ∈ smallRoots (σ s) (range u)) {c : ι → k}
    (eq : ∀ a, ∑ i, c i • v i a = b a) :
    ∃ e : ι → k, (∀ i, e i ∈ smallRoots (σ (s + 63)) ∅) ∧ ∀ a, ∑ i, e i • v i a = b a := by
  have spanned := mem_span_of_sum_smul_eq_zero hu few hσ (by simpa) card' (v := Option.elim' b v)
    (S := ∅) (by simpa [Option.forall] using ⟨right, small⟩) (c := Option.elim' (-1) c)
    (by simp [funext_iff, eq])
  obtain ⟨e, ⟨he, zero⟩, ne : e none ≠ 0⟩ :=
    Submodule.exists_apply_ne_zero_of_mem_span spanned (.proj none) (by simp)
  refine ⟨fun i ↦ -e (some i) / e none, fun i ↦ by small, fun a ↦ smul_right_injective _ ne ?_⟩
  simpa [Finset.smul_sum, smul_smul, mul_div_cancel₀ _ ne, neg_eq_iff_add_eq_zero, add_comm]
    using congrFun zero a

end Size
