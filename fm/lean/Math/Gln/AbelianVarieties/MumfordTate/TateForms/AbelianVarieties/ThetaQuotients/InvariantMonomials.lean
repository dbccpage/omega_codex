import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaQuotients.Defs

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

variable {σ Λ R : Type} [Fintype σ] [AddCommGroup Λ] [CommRing R] {χ : σ → Λ → ℂ}

open MvPolynomial Finset

theorem character_apply_zero_eq_one (h : Chr χ) (s : σ) : χ s 0 = 1 := by
  have h1 := (h s 0 0).1
  rw [add_zero] at h1
  have hne : χ s 0 ≠ 0 := by
    intro h'
    have h2 := (h s 0 0).2
    rw [h'] at h2
    norm_num at h2
  exact mul_left_cancel₀ hne (h1.symm.trans (mul_one _).symm)

def MonomialCharacter₂ (h : Chr χ) (μ : σ → ℕ) : Multiplicative Λ →* ℂ where
  toFun a := ∏ s, χ s (Multiplicative.toAdd a) ^ μ s
  map_one' := by simp [character_apply_zero_eq_one h]
  map_mul' a b := by
    have hm : ∀ s a b, χ s (a + b) = χ s a * χ s b := fun s a b => (h s a b).1
    simp [hm, mul_pow, Finset.prod_mul_distrib]

open Classical in
theorem eval_eq_sum_invariant_monomials (h : Chr χ) (P : MvPolynomial σ R) (φ : R →+* ℂ) (v : σ → ℂ)
    (hP : ∀ a, P.eval₂ φ (fun s => χ s a * v s) = P.eval₂ φ v) :
    P.eval₂ φ v = ∑ μ ∈ P.support with (∀ a, ∏ s, χ s a ^ μ s = 1),
      φ (P.coeff μ) * ∏ s, v s ^ μ s := by
  set t : (σ →₀ ℕ) → ℂ := fun μ => φ (P.coeff μ) * ∏ s, v s ^ μ s with ht
  have key : ∀ a : Multiplicative Λ,
      ∑ μ ∈ P.support, t μ * MonomialCharacter₂ h (μ : σ →₀ ℕ) a = ∑ μ ∈ P.support, t μ := by
    intro a
    have := hP (Multiplicative.toAdd a)
    rw [eval₂_eq', eval₂_eq'] at this
    rw [← this]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [ht, MonomialCharacter₂, MonoidHom.coe_mk, OneHom.coe_mk, mul_pow, Finset.prod_mul_distrib]
    ring
  set S : Finset (Multiplicative Λ →* ℂ) := insert 1 (P.support.image fun μ => MonomialCharacter₂ h (μ : σ →₀ ℕ))
  let G : (Multiplicative Λ →* ℂ) → ℂ := fun ψ =>
    (∑ μ ∈ P.support with MonomialCharacter₂ h (μ : σ →₀ ℕ) = ψ, t μ) - if ψ = 1 then ∑ μ ∈ P.support, t μ else 0
  have hmap : ∀ μ ∈ P.support, MonomialCharacter₂ h (μ : σ →₀ ℕ) ∈ S := fun μ hμ =>
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hμ)
  have hG := linearIndependent_iff'.1 (linearIndependent_monoidHom (Multiplicative Λ) ℂ) S G
    (by
      funext a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, G, sub_mul,
        Finset.sum_sub_distrib, Finset.sum_mul]
      have e1 : ∑ ψ ∈ S, ∑ μ ∈ P.support with MonomialCharacter₂ h (μ : σ →₀ ℕ) = ψ, t μ * ψ a
          = ∑ μ ∈ P.support, t μ * MonomialCharacter₂ h (μ : σ →₀ ℕ) a := by
        rw [← Finset.sum_fiberwise_of_maps_to hmap]
        refine Finset.sum_congr rfl fun ψ _ => Finset.sum_congr rfl fun μ hμ => ?_
        rw [(Finset.mem_filter.1 hμ).2]
      rw [e1, key, Finset.sum_eq_single (1 : Multiplicative Λ →* ℂ)]
      · simp
      · intro b _ hb; simp [hb]
      · intro h1; exact absurd (Finset.mem_insert_self _ _) h1)
    1 (Finset.mem_insert_self _ _)
  simp only [G, if_true, sub_eq_zero] at hG
  rw [eval₂_eq', ← hG]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  refine Finset.filter_congr fun μ _ => ?_
  rw [DFunLike.ext_iff]
  constructor
  · intro hμ a
    have := hμ (Multiplicative.ofAdd a)
    simpa [MonomialCharacter₂] using this
  · intro hμ a
    simpa [MonomialCharacter₂] using hμ (Multiplicative.toAdd a)

def EighthPowerMonomial [DecidableEq σ] (h : Chr χ) (s : σ) : Inv χ :=
  ⟨Pi.single s 8, fun a => Finset.prod_eq_one fun t _ => by
    by_cases ht : t = s
    · subst ht; simpa using (h t a a).2
    · simp [Pi.single_apply, ht]⟩

open Classical in
def InvariantMonomialPolynomial [DecidableEq σ] (h : Chr χ) (c : Inv χ → ℤ) (m : σ → ℕ) : MvPolynomial (Inv χ) R :=
  (∏ s, (X (EighthPowerMonomial h s) - C ((c (EighthPowerMonomial h s) : ℤ) : R)) ^ (m s / 8)) *
    if h' : ∀ a, ∏ s, χ s a ^ ((⟨m s % 8, by omega⟩ : Fin 9) : ℕ) = 1 then
      (if ∀ s, m s % 8 = 0 then 1 else
        X (⟨fun s => (⟨m s % 8, by omega⟩ : Fin 9), h'⟩ : Inv χ) -
          C ((c ⟨fun s => (⟨m s % 8, by omega⟩ : Fin 9), h'⟩ : ℤ) : R))
    else 0

theorem totalDegree_X_sub_C_invariant_le (i : Inv χ) (k : ℤ) : (X i - C (k : R) : MvPolynomial (Inv χ) R).totalDegree ≤ 1 := by
  refine (totalDegree_sub _ _).trans ?_
  rw [totalDegree_C]
  have : (X i : MvPolynomial (Inv χ) R).totalDegree ≤ 1 := by
    rw [show (X i : MvPolynomial (Inv χ) R) = monomial (Finsupp.single i 1) 1 from rfl]
    exact (totalDegree_monomial_le _ _).trans (by simp)
  omega

theorem degree_invariantMonomialPolynomial [DecidableEq σ] (h : Chr χ) (c : Inv χ → ℤ) (m : σ → ℕ) :
    (InvariantMonomialPolynomial (R := R) h c m).totalDegree ≤ ∑ s, m s := by
  unfold InvariantMonomialPolynomial
  refine (totalDegree_mul _ _).trans ?_
  have h1 : (∏ s, (X (EighthPowerMonomial h s) - C ((c (EighthPowerMonomial h s) : ℤ) : R)) ^ (m s / 8)).totalDegree
      ≤ ∑ s, m s / 8 := by
    refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    refine (totalDegree_pow _ _).trans ?_
    have := totalDegree_X_sub_C_invariant_le (R := R) (EighthPowerMonomial h s) (c (EighthPowerMonomial h s))
    exact (Nat.mul_le_mul_left _ this).trans (mul_one _).le
  split_ifs with h' hz
  · rw [totalDegree_one, add_zero]
    exact h1.trans (Finset.sum_le_sum fun s _ => Nat.div_le_self _ _)
  · push_neg at hz
    obtain ⟨s0, hs0⟩ := hz
    refine le_trans (add_le_add h1 (totalDegree_X_sub_C_invariant_le _ _)) ?_
    have : ∑ s, (m s / 8 + if s = s0 then 1 else 0) ≤ ∑ s, m s := by
      refine Finset.sum_le_sum fun s _ => ?_
      split_ifs with hs
      · subst hs; omega
      · simp [Nat.div_le_self]
    simpa [Finset.sum_add_distrib] using this
  · rw [totalDegree_zero, add_zero]
    exact h1.trans (Finset.sum_le_sum fun s _ => Nat.div_le_self _ _)

theorem eval_X_sub_C_eq_invariant_monomial (c : Inv χ → ℤ) (φ : R →+* ℂ) (v : σ → ℂ) (ρ : Inv χ) :
    (X ρ - C ((c ρ : ℤ) : R)).eval₂ φ (mon c v) = ∏ s, v s ^ (ρ.1 s : ℕ) := by
  rw [eval₂_sub, eval₂_X, eval₂_C, map_intCast]
  simp only [mon, add_sub_cancel_right]

theorem eval_invariantMonomialPolynomial [DecidableEq σ] (h : Chr χ) (c : Inv χ → ℤ) (m : σ → ℕ)
    (hm : ∀ a, ∏ s, χ s a ^ m s = 1) (φ : R →+* ℂ) (v : σ → ℂ) :
    (InvariantMonomialPolynomial h c m).eval₂ φ (mon c v) = ∏ s, v s ^ m s := by
  have hmod : ∀ s a, χ s a ^ m s = χ s a ^ (m s % 8) := by
    intro s a
    conv_lhs => rw [← Nat.div_add_mod (m s) 8]
    rw [pow_add, pow_mul, (h s a a).2, one_pow, one_mul]
  have hv9 : ∀ s, ((⟨m s % 8, by omega⟩ : Fin 9) : ℕ) = m s % 8 := fun s => by
    rfl
  have hr : ∀ a, ∏ s, χ s a ^ ((⟨m s % 8, by omega⟩ : Fin 9) : ℕ) = 1 := by
    intro a
    show ∏ s, χ s a ^ (m s % 8) = 1
    simp_rw [← hmod]
    exact hm a
  have he8 : ∀ s, (X (EighthPowerMonomial h s) - C ((c (EighthPowerMonomial h s) : ℤ) : R)).eval₂ φ (mon c v) = v s ^ 8 := by
    intro s
    rw [eval₂_sub, eval₂_X, eval₂_C, map_intCast]
    simp only [mon, add_sub_cancel_right]
    rw [Fintype.prod_eq_single s (fun t ht => by simp [EighthPowerMonomial, Pi.single_apply, ht])]
    simp only [EighthPowerMonomial, Pi.single_eq_same]
    rfl
  unfold InvariantMonomialPolynomial
  rw [dif_pos hr, eval₂_mul, eval₂_prod]
  simp_rw [eval₂_pow, he8]
  have e : ∏ s, v s ^ m s = (∏ s, (v s ^ 8) ^ (m s / 8)) * ∏ s, v s ^ (m s % 8) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [e]
  congr 1
  split_ifs with hz
  · simp [hz]
  · exact (eval_X_sub_C_eq_invariant_monomial c φ v _).trans rfl

theorem inv_one (h : Chr χ) (c : Inv χ → ℤ) (P : MvPolynomial σ R) : ∃ P' : MvPolynomial (Inv χ) R, P'.totalDegree ≤ P.totalDegree ∧
    ∀ (φ : R →+* ℂ) (v : σ → ℂ), (∀ a, P.eval₂ φ (fun s => χ s a * v s) = P.eval₂ φ v) → P.eval₂ φ v = P'.eval₂ φ (mon c v) := by
  classical
  refine ⟨∑ μ ∈ P.support with (∀ a, ∏ s, χ s a ^ μ s = 1), C (P.coeff μ) * InvariantMonomialPolynomial h c ⇑μ, ?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun μ hμ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (degree_invariantMonomialPolynomial h c _).trans ?_
    have := le_totalDegree (Finset.mem_filter.1 hμ).1
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  · intro φ v hP
    rw [eval_eq_sum_invariant_monomials h P φ v hP, eval₂_sum]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [eval₂_mul, eval₂_C, eval_invariantMonomialPolynomial h c _ (Finset.mem_filter.1 hμ).2]

theorem inv_two (h : Chr χ) (c : Inv χ → ℤ) (P : MvPolynomial (σ ⊕ σ) R) : ∃ P' : MvPolynomial (Inv χ ⊕ Inv χ) R,
    ∀ (φ : R →+* ℂ) (v v' : σ → ℂ), (∀ a a', P.eval₂ φ (Sum.elim (fun s => χ s a * v s) fun s => χ s a' * v' s) = P.eval₂ φ (Sum.elim v v')) →
      P.eval₂ φ (Sum.elim v v') = P'.eval₂ φ (Sum.elim (mon c v) (mon c v')) := by
  classical
  let χ' : σ ⊕ σ → Λ × Λ → ℂ := fun t p => Sum.elim (fun s => χ s p.1) (fun s => χ s p.2) t
  have h' : Chr χ' := by
    intro t a b
    rcases t with s | s
    · exact ⟨(h s a.1 b.1).1, (h s a.1 a.1).2⟩
    · exact ⟨(h s a.2 b.2).1, (h s a.2 a.2).2⟩
  refine ⟨∑ μ ∈ P.support with (∀ p, ∏ t, χ' t p ^ μ t = 1), C (P.coeff μ) *
    (rename Sum.inl (InvariantMonomialPolynomial h c fun s => μ (Sum.inl s)) *
      rename Sum.inr (InvariantMonomialPolynomial h c fun s => μ (Sum.inr s))), ?_⟩
  intro φ v v' hP
  have hP' : ∀ p, P.eval₂ φ (fun t => χ' t p * Sum.elim v v' t) = P.eval₂ φ (Sum.elim v v') := by
    intro p
    rw [← hP p.1 p.2]
    congr 1
    funext t
    rcases t with s | s <;> rfl
  rw [eval_eq_sum_invariant_monomials h' P φ _ hP', eval₂_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have htr := (Finset.mem_filter.1 hμ).2
  have hl : ∀ a, ∏ s, χ s a ^ μ (Sum.inl s) = 1 := by
    intro a
    have := htr (a, 0)
    rw [Fintype.prod_sum_type] at this
    simpa [χ', character_apply_zero_eq_one h] using this
  have hr : ∀ a, ∏ s, χ s a ^ μ (Sum.inr s) = 1 := by
    intro a
    have := htr (0, a)
    rw [Fintype.prod_sum_type] at this
    simpa [χ', character_apply_zero_eq_one h] using this
  rw [eval₂_mul, eval₂_mul, eval₂_C, eval₂_rename, eval₂_rename, Sum.elim_comp_inl, Sum.elim_comp_inr,
    eval_invariantMonomialPolynomial h c _ hl, eval_invariantMonomialPolynomial h c _ hr, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]

end MumfordTateTateForms.LG
