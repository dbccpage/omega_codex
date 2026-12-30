import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Steps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Variation.Squarefree
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Variation.Roots
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Weight.Operations
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Weight.Cauchy
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Embeddings

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Continuation
open Polynomial ProP.Bound ProP.Bound.Approximate

structure IsSpread (D : ℕ) (Z : Finset ℂ) : Prop where
  card_le : Z.card ≤ D
  norm_le : ∀ a ∈ Z, ‖a‖ ≤ 2 ^ D
  le_norm_sub : ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → (2 ^ D : ℝ)⁻¹ ≤ ‖a - b‖

variable {D E n : ℕ} {Z : Finset ℂ} {B : ℝ} {s : Multiset ℂ} {f : ℂ → ℂ} {q : ℂ[X]}

theorem IsSpread.mono (h : IsSpread D Z) (k : D ≤ E) : IsSpread E Z :=
  have e : (2 : ℝ) ^ D ≤ 2 ^ E := pow_le_pow_right₀ one_le_two k
  ⟨h.1.trans k, fun a ha => (h.2 a ha).trans e, fun a ha b hb k =>
    (inv_anti₀ (by positivity) e).trans (h.3 a ha b hb k)⟩

theorem norm_prod_le_pow (hB : 1 ≤ B) (hs : s.card ≤ n) (h : ∀ a ∈ s, ‖f a‖ ≤ B) : ‖(s.map f).prod‖ ≤ B ^ n := by
  refine le_trans ?_ (pow_le_pow_right₀ hB hs)
  clear hs
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.forall_mem_cons] at h
    simpa [pow_succ'] using norm_mul_le_of_le h.1 (ih h.2)

theorem norm_prod_le_mul_pow (hB : 1 ≤ B) (hs : s.card ≤ n) (h : ∀ a ∈ s, ‖f a‖ ≤ B) {a} (ha : a ∈ s) :
    ‖(s.map f).prod‖ ≤ ‖f a‖ * B ^ n := by
  rw [← Multiset.prod_map_erase ha]
  exact norm_mul_le_of_le le_rfl
    (norm_prod_le_pow hB (Multiset.card_erase_le.trans hs) fun b hb => h b (Multiset.mem_of_mem_erase hb))

theorem isSpread_roots (hE : E ≠ 0) (hn : q.natDegree ≤ n) (hq : ∀ i, ‖q.coeff i‖ ≤ 2 ^ E)
    (hR : ‖resultantDeriv q‖ ≤ 2 ^ E) (h : 1 / 2 < ‖q.leadingCoeff * resultantDeriv q‖) :
    IsSpread (E * (5 * n ^ 2 + 7 * n + 4)) q.roots.toFinset := by
  have card := (card_roots' q).trans hn
  obtain ⟨B, e, h2⟩ : ∃ B : ℝ, 2 ^ E = B ∧ 2 ≤ B := ⟨_, rfl, le_self_pow₀ one_le_two hE⟩
  have h1 : 1 ≤ B := by linarith
  rw [e] at hq hR
  have hl : ‖q.leadingCoeff‖ ≤ B := hq _
  have low : 1 ≤ B * (‖q.leadingCoeff‖ * ‖resultantDeriv q‖) := by rw [← norm_mul]; nlinarith
  have root (a) (ha : a ∈ q.roots) : ‖a‖ ≤ B ^ 4 :=
    calc ‖a‖ ≤ B * (‖q.leadingCoeff‖ * ‖resultantDeriv q‖) * ‖a‖ := le_mul_of_one_le_left (norm_nonneg _) low
      _ = B * ‖resultantDeriv q‖ * ‖q.leadingCoeff * a‖ := by rw [norm_mul]; ring
      _ ≤ B * B * (B * B) := by grw [hR, norm_leadingCoeff_mul_le hq ha]; gcongr
      _ = _ := by ring
  have diff (a) (ha : a ∈ q.roots) (b) (hb : b ∈ q.roots.erase a) : ‖a - b‖ ≤ B ^ 5 := by
    grw [norm_sub_le, root a ha, root b (Multiset.mem_of_mem_erase hb), ← mul_two, pow_succ B 4]
    gcongr
  have der (a) (ha : a ∈ q.roots) : q.derivative.eval a = q.leadingCoeff * ((q.roots.erase a).map (a - ·)).prod := by
    conv_lhs => rw [(IsAlgClosed.splits q).eq_prod_roots]
    rw [derivative_C_mul, eval_C_mul, eval_multiset_prod_X_sub_C_derivative ha]
  refine ⟨(Multiset.toFinset_card_le _).trans (le_mul_of_one_le_of_le (by omega) (by omega)), ?_, ?_⟩ <;>
    simp only [Multiset.mem_toFinset, pow_mul, e]
  · exact fun a ha => (root a ha).trans (pow_le_pow_right₀ h1 (by omega))
  intro a ha b hb hab
  have h5 : 1 ≤ B ^ 5 := one_le_pow₀ h1
  have all := norm_prod_le_mul_pow (f := q.derivative.eval) (B := B * (B ^ 5) ^ n)
    (one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ h5)) card (fun a ha => by
      rw [der a ha]
      exact norm_mul_le_of_le hl (norm_prod_le_pow h5 (Multiset.card_erase_le.trans card) (diff a ha))) ha
  rw [resultantDeriv, resultant_eq_prod_eval _ _ _ (natDegree_derivative_le q) (IsAlgClosed.splits q)] at low
  grw [norm_mul, all, der a ha, norm_mul, norm_prod_le_mul_pow h5 (Multiset.card_erase_le.trans card) (diff a ha)
    ((Multiset.mem_erase_of_ne hab.symm).2 hb), norm_pow, hl, hl, hl,
    pow_le_pow_right₀ h1 (show q.natDegree - 1 ≤ n + 1 by omega)] at low
  exact (inv_le_iff_one_le_mul₀ (by positivity)).2 (low.trans_eq (by ring))

theorem transcendental_X_add_C {k : Type} [Field k] (b : k) : Transcendental k (X + C b) :=
  Polynomial.transcendental _ (by simp) (by simp)

variable {ι : Type} [Fintype ι] {t : ι → ℂ}

theorem exists_ringEquiv_mem (ht : AlgebraicIndependent ℚ t) {U : Set (ι → ℂ)} (hU : IsOpen U) {u} (hu : u ∈ U) :
    ∃ σ : ℂ ≃+* ℂ, FixesAlgebraic σ ∧ σ ∘ t ∈ U := by
  obtain ⟨b, hb, h⟩ := (dense_pi Set.univ fun (_ : ι) _ => dense_isAlgebraic).exists_mem_open
    (hU.preimage (continuous_const_add t)) ⟨u - t, by simpa⟩
  let k := algebraicClosure ℚ ℂ
  have : Countable k := (Algebraic.countable ℚ ℂ).mono fun _ => mem_algebraicClosure_iff.1
  have := (MvPolynomial.basisMonomials ι k).repr.injective.countable
  have h₁ : AlgebraicIndependent k t := ht.algebraicClosure
  have h₂ : AlgebraicIndependent k (t + b) := by
    have := h₁.polynomial_aeval_of_transcendental fun i =>
      transcendental_X_add_C (⟨b i, mem_algebraicClosure_iff.2 (hb i trivial)⟩ : k)
    simp only [aeval_add, aeval_X, aeval_C] at this
    exact this
  obtain ⟨σ, e⟩ := Forms.Prym.Embeddings.exists_conj (MvPolynomial.aeval (R := k) t).toRingHom
    (MvPolynomial.aeval (t + b)).toRingHom h₁ h₂
  refine ⟨σ, fun c hc => by simpa using e (.C ⟨c, mem_algebraicClosure_iff.2 hc⟩), ?_⟩
  rwa [show σ ∘ t = t + b from funext fun i => by simpa using e (.X i)]

theorem exists_lt_norm_aeval {P : MvPolynomial ι ℤ} (h : P ≠ 0) :
    ∃ u : ι → ℂ, ‖u‖ < 2 ∧ 1 / 2 < ‖MvPolynomial.aeval u P‖ := by
  obtain ⟨μ, hμ⟩ := MvPolynomial.ne_zero_iff.1 h
  by_contra! k
  have := Weight.norm_coeff_mul_pow_le (φ := algebraMap ℤ ℂ) (Q := P) zero_le_one (fun u hu => k u (by linarith)) μ
  rw [one_pow, eq_intCast, Complex.norm_intCast] at this
  linarith [show (1 : ℝ) ≤ |((P.coeff μ : ℤ) : ℝ)| from mod_cast Int.one_le_abs hμ]

theorem exists_punctures (m : ℕ) : ∃ f : ℕ[X], ∀ (D : ℕ) (t : Fin (m + 1) → ℂ) (P : MvPolynomial (Fin (m + 1)) ℤ),
    AlgebraicIndependent ℚ t → P ≠ 0 → SizeLE D P → ∃ (σ : ℂ ≃+* ℂ) (Z : Finset ℂ), FixesAlgebraic σ ∧
      IsSpread (f.eval D) Z ∧ ∀ z, z ∈ Z ↔ MvPolynomial.aeval (Matrix.vecCons z (Fin.tail (σ ∘ t))) P = 0 := by
  obtain ⟨f, hf⟩ := exists_squarefree (Fin m)
  refine ⟨(2 * (C (m + 2) * f) + 1) * (5 * X ^ 2 + 7 * X + 4), fun D t P ht h0 hP => ?_⟩
  have inj := (finSuccEquiv m).injective
  obtain ⟨Q, deg, hQ, hR, h0, zero⟩ := hf D _ ((map_ne_zero_iff _ (MvPolynomial.rename_injective _ inj)).2 h0)
    (sizeLE_rename hP inj)
  obtain ⟨u, hu⟩ := exists_lt_norm_aeval h0
  have c (P : MvPolynomial (Fin m) ℤ) : Continuous fun u : Fin m → ℂ => MvPolynomial.aeval u P := by
    simpa only [MvPolynomial.aeval_def, ← MvPolynomial.eval_map] using MvPolynomial.continuous_eval _
  have tail : Continuous fun u : Fin (m + 1) → ℂ => Fin.tail u := by fun_prop
  obtain ⟨σ, hσ, small, large⟩ := exists_ringEquiv_mem (u := Matrix.vecCons 0 u)
    (U := {u | ‖Fin.tail u‖ < 2 ∧ 1 / 2 < ‖MvPolynomial.aeval (Fin.tail u) (Q.leadingCoeff * resultantDeriv Q)‖}) ht
    ((isOpen_lt tail.norm continuous_const).and (isOpen_lt continuous_const ((c _).comp tail).norm)) hu
  let φ := (MvPolynomial.aeval (R := ℤ) (Fin.tail (σ ∘ t))).toRingHom
  have bound {P} (h : SizeLE (f.eval D) P) : ‖φ P‖ ≤ 2 ^ (2 * ((m + 2) * f.eval D) + 1) := by
    refine ((h.hasWeight (Fin.tail (σ ∘ t))).norm_map_le (.id ℂ)).trans
      (le_trans ?_ (pow_le_pow_right₀ one_le_two (Nat.le_succ _)))
    rw [pow_mul 2, Fintype.card_fin, RingHom.coe_id, Function.id_comp]
    gcongr
    linarith
  change _ < ‖φ _‖ at large
  have hl : φ Q.leadingCoeff ≠ 0 := fun h => by norm_num [h] at large
  have lead := leadingCoeff_map_of_leadingCoeff_ne_zero _ hl
  refine ⟨σ, (Q.map φ).roots.toFinset, hσ, ?_, fun z => ?_⟩
  · simpa using isSpread_roots (q := Q.map φ) (Nat.add_one_ne_zero _) (natDegree_map_le.trans deg)
      (fun i => coeff_map φ i ▸ bound (hQ i)) (resultantDeriv_map hl ▸ bound hR)
      (by rwa [lead, resultantDeriv_map hl, ← map_mul])
  rw [Multiset.mem_toFinset, mem_roots (leadingCoeff_ne_zero.1 (lead ▸ hl)), IsRoot, eval_map, zero,
    MvPolynomial.aeval_rename]
  congr! 3
  ext i
  induction i using Fin.cases <;> simp

theorem exists_eval_le_pow (f : ℕ[X]) : ∃ C : ℕ, ∀ D, 2 ≤ D → f.eval D ≤ D ^ (C + 1) := by
  refine ⟨f.eval 1 + f.natDegree, fun D hD => le_trans ?_ (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))⟩
  grw [pow_add, ← (Nat.lt_pow_self (n := f.eval 1) hD).le]
  simp only [eval_eq_sum_range, one_pow, mul_one, Finset.sum_mul]
  gcongr with i hi
  exact Finset.mem_range_succ_iff.1 hi

theorem exists_spread_equation (m k : ℕ) : ∃ C : ℕ, ∀ (D : ℕ) (t : Fin (m + 1) → ℂ) (G : Finset ℂ), 2 ≤ D →
    AlgebraicIndependent ℚ t → G.card ≤ k → (∀ c ∈ G, IsSmall t D c) →
    ∃ (σ : ℂ ≃+* ℂ) (Z : Finset ℂ) (Q : (MvPolynomial (Fin (m + 1)) ℤ)[X]), FixesAlgebraic σ ∧
      IsSpread (D ^ (C + 1)) Z ∧ Q.natDegree ^ G.card ≤ D ^ (C + 1) ∧ σ (t 0) ∉ Z ∧
      (∀ c ∈ G, Q.eval₂ (MvPolynomial.aeval (σ ∘ t)).toRingHom (σ c) = 0) ∧ ∀ z ∉ Z,
        letI q := Q.map (MvPolynomial.aeval (Matrix.vecCons z (Fin.tail (σ ∘ t)))).toRingHom
        q.Separable ∧ q.natDegree = Q.natDegree := by
  obtain ⟨⟨f, hf⟩, f', hf'⟩ := And.intro (exists_squarefree (Fin (m + 1))) (exists_punctures m)
  obtain ⟨e, he⟩ : ∃ e : ℕ[X], ∀ D, e.eval D = k * ((m + 3) * D) + 1 := ⟨C k * (C (m + 3) * X) + 1, by simp⟩
  obtain ⟨C, hC⟩ := exists_eval_le_pow ((f'.comp (C (m + 1 + 1) * f + f)).comp e + e ^ k)
  refine ⟨C, fun D t G hD ht hG small => ?_⟩
  choose P h0 size root using fun c : G => small c c.2
  obtain ⟨Q, deg, hQ, hR, h0, zero⟩ := hf (e.eval D) (∏ c, P c) (Finset.prod_ne_zero_iff.2 fun c _ => h0 c)
    (sizeLE_mono (sizeLE_prod _ size) (by grw [he, ← hG]; simp))
  obtain ⟨σ, Z, hσ, spread, hZ⟩ := hf' _ t _ ht h0 (sizeLE_mul (hQ _) hR)
  have comm (P : MvPolynomial (Fin (m + 1)) ℤ) : σ (MvPolynomial.aeval t P) = MvPolynomial.aeval (σ ∘ t) P :=
    MvPolynomial.comp_aeval_apply _ σ.toRingHom.toIntAlgHom P
  refine ⟨σ, Z, Q, hσ, spread.mono (le_trans (by simp) (hC D hD)), le_trans ?_ (hC D hD), fun h => ?_,
    fun c hc => ?_, fun z hz => ?_⟩
  · rw [eval_add, eval_pow]
    exact le_add_left (pow_le_pow deg (by simp [he]) hG)
  · rw [hZ, show Matrix.vecCons (σ (t 0)) _ = _ from Fin.cons_self_tail (σ ∘ t), ← comm, map_eq_zero] at h
    exact h0 ((ht.restrictScalars (algebraMap ℤ ℚ).injective_int).eq_zero_of_aeval_eq_zero _ h)
  · lift c to G using hc
    have : Q.eval₂ (MvPolynomial.aeval t).toRingHom c = 0 := by
      rw [zero, map_prod, Finset.prod_eq_zero_iff]
      exact ⟨c, Finset.mem_univ c, root c⟩
    simpa only [eval₂_eq_sum_range, map_sum, map_mul, map_pow, map_zero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      comm] using congrArg σ this
  rw [hZ, map_mul, mul_eq_zero, not_or] at hz
  exact ⟨(separable_map_iff hz.1).2 hz.2, natDegree_map_of_leadingCoeff_ne_zero _ hz.1⟩

end MainClauses.AnabelianReciprocity.ProP.Index.Continuation
