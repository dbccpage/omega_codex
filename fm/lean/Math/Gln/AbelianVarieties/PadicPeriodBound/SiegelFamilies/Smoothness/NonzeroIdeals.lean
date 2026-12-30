import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Smoothness.DerivationStableIdeals

open MvPolynomial Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.E
variable {L B κ : Type} [CommRing L] [CommRing B] [Algebra L B] [Fintype κ] {g : ℕ} {u : κ → B} {d : Fin g → B →+ B}

theorem eq_zero_of_pderiv_stable₂ [IsDomain L] [CharZero L] {τ : Type} (Z : Set (MvPolynomial τ L)) (h1 : ∀ Q ∈ Z, ∀ o, pderiv o Q ∈ Z)
    (h2 : ∀ c, C c ∈ Z → c = 0) : ∀ Q ∈ Z, Q = 0 := by
  have key : ∀ n, ∀ Q ∈ Z, (∀ m : τ →₀ ℕ, n ≤ m.degree → Q.coeff m = 0) → Q = 0 := by
    intro n
    induction n with
    | zero => exact fun Q _ h => MvPolynomial.ext _ _ fun m => h m (Nat.zero_le _)
    | succ n ih =>
      classical
      intro Q hQ h
      have e : Q = C (Q.coeff 0) := MvPolynomial.ext _ _ fun m => by
        rw [coeff_C]
        split_ifs with h0
        · rw [h0]
        obtain ⟨o, ho⟩ := Finsupp.ne_iff.1 h0
        have : (pderiv o Q).coeff (m - Finsupp.single o 1) = 0 := by
          rw [ih _ (h1 Q hQ o) fun m hm => by
            rw [coeff_pderiv, h _ (by rw [map_add, Finsupp.degree_single]; omega), zero_mul]]
          simp
        rw [coeff_pderiv, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero ho.symm))] at this
        exact (mul_eq_zero.1 this).resolve_right (Nat.cast_add_one_ne_zero _)
      rw [e, h2 (Q.coeff 0) (e ▸ hQ), map_zero]
  exact fun Q hQ => key (Q.totalDegree + 1) Q hQ fun m hm => coeff_eq_zero_of_totalDegree_lt hm

theorem minor {a : Fin g → κ → B} {s : B} (h : S1 a s) {P : Ideal B} (hP : P.IsPrime) (hs : s ∉ P) :
    ∃ p : Fin g → κ, det (of fun k l => a k (p l)) ∉ P := by
  classical
  obtain ⟨b, hb⟩ := h
  by_contra! hn
  refine hs (hP.mem_of_pow_mem g ?_)
  have e : of a * (of b)ᵀ = diagonal fun _ => s := by
    ext k l
    simp only [mul_apply, of_apply, transpose_apply, diagonal_apply, ← hb, mul_comm]
  have e2 : det (of a * (of b)ᵀ) = ∑ p : Fin g → κ, det (of fun k l => a k (p l)) * ∏ l, b l (p l) := by
    simp only [det_apply', mul_apply, Finset.prod_univ_sum, Finset.mul_sum, Fintype.piFinset_univ]
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul, of_apply, transpose_apply, Finset.prod_mul_distrib, mul_assoc]
  rw [e, det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e2
  rw [e2]
  exact sum_mem fun p _ => Ideal.mul_mem_right _ _ (hn p)

theorem cramer_det_mul_mem_ideal (M : Matrix (Fin g) (Fin g) B) {J : Ideal B} {x : Fin g → B} (h : ∀ k, ∑ l, x l * M k l ∈ J) (l) : M.det * x l ∈ J := by
  have : M.det * x l = (adjugate M *ᵥ (M *ᵥ x)) l := by rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]; rfl
  rw [this]
  change ∑ k, adjugate M l k * (M *ᵥ x) k ∈ J
  exact sum_mem fun k _ => Ideal.mul_mem_left _ _ (by simpa only [mulVec, dotProduct, mul_comm] using h k)

theorem meet [IsDomain L] [CharZero L] [IsDomain B] (hd : ∀ k, IsVerticalDerivation L (d k)) (h : ∀ P : Ideal B, P.IsPrime → (∀ l, algebraMap L B l ∈ P → l = 0) →
      ∃ t : Fin g → B, det (of fun k l => d k (t l)) ∉ P ∧ (AlgebraicIndependent L t → ∀ x : B, IsAlgebraic (Algebra.adjoin L (Set.range t)) x))
    {J : Ideal B} (h0 : J ≠ ⊥) (hJ : ∀ k, ∀ x ∈ J, d k x ∈ J) : ∃ l : L, l ≠ 0 ∧ algebraMap L B l ∈ J := by
  by_contra! hn
  obtain ⟨P, hP, h1, h2⟩ := J.exists_le_prime_disjoint ((nonZeroDivisors L).map (algebraMap L B)) (Set.disjoint_left.2 (by
    rintro _ a ⟨l, hl, rfl⟩
    exact hn l (nonZeroDivisors.ne_zero hl) a))
  have h3 : ∀ l, algebraMap L B l ∈ P → l = 0 := fun l a => by
    by_contra b
    exact Set.disjoint_left.1 h2 a ⟨l, mem_nonZeroDivisors_of_ne_zero b, rfl⟩
  obtain ⟨t, h4, h5⟩ := h P hP h3
  have h6 := eq_zero_of_pderiv_stable₂ {Q : MvPolynomial (Fin g) L | ∃ s, s ∉ P ∧ s * aeval t Q ∈ J} (fun Q ⟨s, a, b⟩ o => ?_) fun c ⟨s, a, b⟩ =>
    h3 c (by simpa using (hP.mem_or_mem (h1 b)).resolve_left a)
  · have h7 : ∀ Q : MvPolynomial (Fin g) L, aeval t Q ∈ J → Q = 0 := fun Q a => h6 Q ⟨1, (Ideal.ne_top_iff_one _).1 hP.ne_top, by rwa [one_mul]⟩
    obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    obtain ⟨⟨r, hr⟩, r0, c, e⟩ := (h5 (algebraicIndependent_iff.2 fun Q a => h7 Q (a ▸ J.zero_mem)) x).exists_nonzero_dvd
      (mem_nonZeroDivisors_of_ne_zero x0)
    have hr' := hr
    rw [Algebra.adjoin_range_eq_range_aeval] at hr'
    obtain ⟨Q, rfl⟩ := hr'
    have := h7 Q ((show aeval t Q = x * c from e) ▸ J.mul_mem_right c hx)
    subst this
    exact r0 (Subtype.ext (map_zero _))
  · refine ⟨det (of fun k l => d k (t l)) * (s * s), fun e => (hP.mem_or_mem e).elim h4 fun e => (hP.mem_or_mem e).elim a a, ?_⟩
    rw [mul_assoc]
    refine cramer_det_mul_mem_ideal _ (x := fun l => s * s * gr t Q l) (fun k => ?_) o
    simp only [of_apply, mul_assoc, ← Finset.mul_sum, (hd k).gr]
    convert sub_mem (J.mul_mem_left s (hJ k _ b)) (J.mul_mem_left (d k s) b) using 1
    rw [(hd k).1.mul]
    ring

variable (L) in
def GeneratorDependenceCondition (u : κ → B) (g : ℕ) : Prop := ∀ x : Option (Fin g) → κ, ¬AlgebraicIndependent L (u ∘ x)

theorem meet' [IsDomain L] [CharZero L] [IsDomain B] (hu : Function.Surjective (aeval (R := L) u)) (hd : ∀ k, IsVerticalDerivation L (d k)) (hD : GeneratorDependenceCondition L u g)
    {s : L} (s0 : s ≠ 0) (h1 : S1 (fun k j => d k (u j)) (algebraMap L B s))
    {J : Ideal B} (h0 : J ≠ ⊥) (hJ : ∀ k, ∀ x ∈ J, d k x ∈ J) : ∃ l : L, l ≠ 0 ∧ algebraMap L B l ∈ J := by
  refine meet hd (fun P hP h => ?_) h0 hJ
  obtain ⟨p, hp⟩ := minor h1 hP fun a => s0 (h s a)
  refine ⟨u ∘ p, hp, fun hi x => ?_⟩
  obtain ⟨f, rfl⟩ := hu x
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C]
    exact isAlgebraic_algebraMap (⟨_, Subalgebra.algebraMap_mem _ c⟩ : Algebra.adjoin L (Set.range (u ∘ p)))
  | add p q a b => rw [map_add]; exact a.add b
  | mul_X q j a =>
    rw [map_mul, aeval_X]
    refine a.mul (by_contra fun hn => hD (fun o => o.elim j p) ?_)
    convert (hi.option_iff_transcendental (u j)).2 hn using 1
    ext o
    cases o <;> rfl

omit [Fintype κ] in
theorem gr_rename [DecidableEq κ] {τ : Type} [Fintype τ] (x : τ → κ) (Q : MvPolynomial τ L) :
    gr u (rename x Q) = ∑ o, gr (u ∘ x) Q o • Pi.single (x o) 1 := by
  ext j
  have := chain (aeval (R := L) (u ∘ x)).toRingHom (((aeval (R := L) u).toRingHom.toAddMonoidHom.comp
      (pderiv j).toLinearMap.toAddMonoidHom).comp (rename x).toRingHom.toAddMonoidHom)
      (fun x y => by simp [aeval_rename]) (fun l => by simp) Q
  refine this.trans ?_
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun o _ => congrArg (gr (u ∘ x) Q o * ·) ?_
  change aeval u (pderiv j (rename x (X o))) = _
  rw [rename_X]
  by_cases h : x o = j
  · subst h; simp
  · simp [pderiv_X_of_ne h, Pi.single_eq_of_ne' h]

theorem J2_ne [IsDomain L] [CharZero L] [IsDomain B] [FaithfulSMul L B] (hu : Function.Surjective (aeval (R := L) u)) (hd : ∀ k, IsVerticalDerivation L (d k))
    (hD : GeneratorDependenceCondition L u g) {s : B} (s0 : s ≠ 0) (h1 : S1 (fun k j => d k (u j)) s) : (J2 hu fun k j => d k (u j)) ≠ ⊥ := by
  classical
  obtain ⟨p, hp⟩ := minor h1 Ideal.isPrime_bot s0
  have z : ∀ β : Fin g → B, (∀ k, ∑ l, β l * d k (u (p l)) = 0) → ∀ l, β l = 0 := fun β h l =>
    (mul_eq_zero.1 (cramer_det_mul_mem_ideal (J := ⊥) (of fun k l => d k (u (p l))) h l)).resolve_left hp
  let T := dI hu ⊔ Submodule.span B (Set.range fun l => (Pi.single (p l) 1 : κ → B))
  have h2 : ∀ j, ∃ α : B, α ≠ 0 ∧ α • (Pi.single j 1 : κ → B) ∈ T := fun j => by
    by_contra! hn
    refine hD (fun o => o.elim j p) (algebraicIndependent_iff.2 (eq_zero_of_pderiv_stable₂ _ (fun Q hQ o => ?_) fun c hc => ?_))
    · have hQ : aeval (u ∘ fun o : Option (Fin g) => o.elim j p) Q = 0 := hQ
      have a : gr (u ∘ fun o : Option (Fin g) => o.elim j p) Q none = 0 := by
        by_contra a
        refine hn _ a ?_
        have e := gr_rename (u := u) (fun o : Option (Fin g) => o.elim j p) Q
        rw [Fintype.sum_option] at e
        refine (eq_sub_of_add_eq e.symm).symm ▸ sub_mem (Submodule.mem_sup_left ⟨_, (aeval_rename _ _ _).trans hQ, rfl⟩)
          (Submodule.mem_sup_right (sum_mem fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)))
      cases o with
      | none => exact a
      | some l =>
        refine z (fun l => gr (u ∘ fun o : Option (Fin g) => o.elim j p) Q (some l)) (fun k => ?_) l
        have e := (hd k).gr (u := u ∘ fun o : Option (Fin g) => o.elim j p) Q
        rwa [Fintype.sum_option, a, zero_mul, zero_add, hQ, map_zero] at e
    · exact (FaithfulSMul.algebraMap_eq_zero_iff L B).1 ((aeval_C _ c).symm.trans hc)
  choose α a0 ha using h2
  refine (Submodule.ne_bot_iff _).2 ⟨∏ j, α j, fun c hc => ?_, Finset.prod_ne_zero_iff.2 fun j _ => a0 j⟩
  have h3 : (∏ j, α j) • c ∈ T := by
    rw [pi_eq_sum_univ' c, Finset.smul_sum]
    refine sum_mem fun j _ => ?_
    rw [smul_comm, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j), mul_smul]
    exact T.smul_mem _ (T.smul_mem _ (ha j))
  obtain ⟨_, ⟨f, hf, rfl⟩, w, hw, e⟩ := Submodule.mem_sup.1 h3
  obtain ⟨β, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hw
  have h4 := z β fun k => by
    have := congrArg (· ⬝ᵥ fun j => d k (u j)) e
    simp only [add_dotProduct, smul_dotProduct, sum_dotProduct, single_dotProduct, one_mul, smul_eq_mul] at this
    simp only [dotProduct, (hd k).gr, hc k, show aeval u f = 0 from hf, map_zero, zero_add, mul_zero] at this
    exact this
  exact ⟨f, hf, by simpa [h4] using e⟩

end MumfordTateTateForms.LG.LevelRing.E
