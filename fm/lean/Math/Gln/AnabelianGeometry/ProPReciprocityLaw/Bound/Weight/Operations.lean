import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Weight.Criterion
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Approximate.Size

set_option autoImplicit false

open MvPolynomial NumberField

namespace MainClauses.AnabelianReciprocity.ProP.Bound

variable {σ ι R : Type} [Fintype σ] [CommRing R] {t : σ → R} {H H' b : ℕ} {α β : R}

theorem hasWeight_self (t : σ → R) (i : σ) : HasWeight t 1 (t i) := by
  refine ⟨_, Polynomial.monic_X_sub_C (X i), by simp, fun u z hz => ?_⟩
  obtain rfl : z = u i := by simpa [sub_eq_zero] using hz
  linarith [norm_le_pi_norm u i]

theorem hasWeight_intCast {n : ℤ} (hn : |n| ≤ 2 ^ H) : HasWeight t H (n : R) := by
  rw [← map_intCast (aeval (R := ℤ) t)]
  refine hasWeight_aeval_of_norm_le (hasWeight_self t) _ fun r hr u _ => ?_
  rw [map_intCast, Complex.norm_intCast]
  exact le_trans (mod_cast hn) (pow_le_pow_left₀ zero_le_two hr H)

theorem hasWeight_natCast {n : ℕ} (hn : n ≤ 2 ^ H) : HasWeight t H (n : R) := by
  simpa using hasWeight_intCast (t := t) (H := H) (n := n) (by rw [Nat.abs_cast]; exact mod_cast hn)

theorem hasWeight_zero : HasWeight t H (0 : R) := by
  simpa using hasWeight_intCast (t := t) (H := H) (n := 0) (by simp)

theorem hasWeight_one : HasWeight t H (1 : R) := by
  simpa using hasWeight_natCast (t := t) H.one_le_two_pow

theorem hasWeight_prod {s : Finset ι} {f : ι → R} {w : ι → ℕ}
    (hf : ∀ i ∈ s, HasWeight t (w i) (f i)) : HasWeight t (∑ i ∈ s, w i) (∏ i ∈ s, f i) := by
  have := hasWeight_aeval_of_norm_le (H := ∑ i : s, w i) (fun i : s => hf i i.2) (∏ i, X i)
    fun r _ u hu => by
      simp only [map_prod, aeval_X, norm_prod, ← Finset.prod_pow_eq_pow_sum]
      gcongr with i
      exact hu i
  simpa only [map_prod, aeval_X, Finset.sum_coe_sort, Finset.prod_coe_sort] using this

theorem HasWeight.mul (hα : HasWeight t H α) (hβ : HasWeight t H' β) :
    HasWeight t (H + H') (α * β) := by
  simpa using hasWeight_prod (t := t) (s := .univ) (f := ![α, β]) (w := ![H, H']) (by simp [*])

theorem HasWeight.neg (hα : HasWeight t H α) : HasWeight t H (-α) := by
  simpa using hα.mul (hasWeight_intCast (H := 0) (n := -1) (by simp))

theorem HasWeight.pow (hα : HasWeight t H α) (n : ℕ) : HasWeight t (n * H) (α ^ n) := by
  simpa using hasWeight_prod (s := .range n) fun _ _ => hα

theorem hasWeight_sum {s : Finset ι} {f : ι → R} (hf : ∀ i ∈ s, HasWeight t H (f i))
    (hs : s.card ≤ 2 ^ b) : HasWeight t (H + b) (∑ i ∈ s, f i) := by
  have := hasWeight_aeval_of_norm_le (H := H + b) (fun i : s => hf i i.2) (∑ i, X i)
    fun r hr u hu => by
      simp only [map_sum, aeval_X]
      refine (norm_sum_le_of_le _ fun i _ => hu i).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul', pow_add]
      gcongr
      exact le_trans (mod_cast hs) (pow_le_pow_left₀ zero_le_two hr b)
  simpa only [map_sum, aeval_X, Finset.sum_coe_sort] using this

theorem HasWeight.add (hα : HasWeight t H α) (hβ : HasWeight t H β) :
    HasWeight t (H + 1) (α + β) := by
  simpa using hasWeight_sum (t := t) (H := H) (b := 1) (s := .univ) (f := ![α, β]) (by simp [*])
    le_rfl

theorem HasWeight.sub (hα : HasWeight t H α) (hβ : HasWeight t H β) :
    HasWeight t (H + 1) (α - β) :=
  sub_eq_add_neg α β ▸ hα.add hβ.neg

theorem hasWeight_det [Fintype ι] [DecidableEq ι] {M : Matrix ι ι R}
    (hM : ∀ i j, HasWeight t H (M i j)) :
    HasWeight t (Fintype.card ι * (H + Fintype.card ι)) M.det := by
  rw [Matrix.det_apply', mul_add]
  refine hasWeight_sum (fun π _ => ?_) ?_
  · simpa using (hasWeight_intCast (H := 0) (n := π.sign) (by simp)).mul
      (hasWeight_prod (s := .univ) fun i _ => hM (π i) i)
  · rw [Finset.card_univ, Fintype.card_perm, pow_mul]
    exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)

theorem SizeLE.hasWeight {P : MvPolynomial σ ℤ} (hP : SizeLE H P) (t : σ → R) :
    HasWeight t ((Fintype.card σ + 2) * H) (aeval t P) := by
  rw [aeval_def, eval₂_eq]
  refine (hasWeight_sum (H := H + H) (fun μ hμ => ?_) (Approximate.card_support_le hP)).mono
    (le_of_eq (by ring))
  refine (hasWeight_intCast (hP.2 μ)).mul
    ((hasWeight_prod fun i _ => (hasWeight_self t i).pow _).mono ?_)
  simpa [Finsupp.sum] using (le_totalDegree hμ).trans hP.1

theorem hasWeight_of_house {K : Type} [Field K] [NumberField K] (f : 𝓞 K →+* R) {c : 𝓞 K}
    (hc : ∀ φ : K →+* ℂ, ‖φ c‖ ≤ 2 ^ H) : HasWeight t H (f c) := by
  have he : ∀ {S : Type} [CommRing S] (g : MvPolynomial σ ℤ →+* S) (z : S),
      ((minpoly ℤ c).map C).eval₂ g z = (minpoly ℤ c).aeval z := fun g z => by
    rw [Polynomial.eval₂_map, Subsingleton.elim (g.comp C) (algebraMap ℤ _), Polynomial.aeval_def]
  refine ⟨_, (minpoly.monic c.isIntegral).map C, ?_, fun u z hz => ?_⟩
  · exact (he _ _).trans (minpoly.aeval_algHom ℤ f.toIntAlgHom c)
  obtain ⟨φ, rfl⟩ : z ∈ Set.range fun φ : K →+* ℂ => φ c := by
    rw [Embeddings.range_eval_eq_rootSet_minpoly, Polynomial.mem_rootSet]
    refine ⟨minpoly.ne_zero_of_finite _ _, ?_⟩
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions ℚ K c.isIntegral,
      Polynomial.aeval_map_algebraMap, ← he (eval₂Hom (Int.castRingHom ℂ) u)]
  exact (hc φ).trans (pow_le_pow_left₀ zero_le_two (by simp) H)

theorem Weight.sum_pow_mul_pow_lt {B x : ℝ} (hB : 0 < B) (hx : 2 * B ≤ x) (n : ℕ) :
    ∑ k : Fin n, B ^ (n - k) * x ^ (k : ℕ) < x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 : 0 < x ^ n := pow_pos (by linarith) n
    have : ∀ k : Fin n, n + 1 - k = n - k + 1 := fun k => by omega
    simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, this, pow_succ', mul_assoc, Fin.val_last,
      Nat.add_sub_cancel_left, ← Finset.mul_sum]
    nlinarith

theorem hasWeight_of_monic {P : Polynomial R} (hP : P.Monic) (hα : P.eval α = 0)
    (hc : ∀ k < P.natDegree, HasWeight t ((P.natDegree - k) * H) (P.coeff k)) :
    HasWeight t (H + 1) α := by
  refine hasWeight_of_root (fun k : Fin P.natDegree => hc k k.2)
    (Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt X)) ?_ fun r hr u hu z hz => ?_
  · rw [hP.as_sum, Finset.sum_range] at hα
    simpa [Polynomial.eval₂_finsetSum, Polynomial.eval_finsetSum] using hα
  by_contra! h
  have hB : 0 < r ^ H := by positivity
  refine (Weight.sum_pow_mul_pow_lt (x := ‖z‖) hB (by rw [pow_succ] at h; nlinarith)
    P.natDegree).not_ge ?_
  have e : z ^ P.natDegree + ∑ k, u k * z ^ (k : ℕ) = 0 := by
    simpa [Polynomial.eval₂_finsetSum] using hz
  rw [← norm_pow, eq_neg_of_add_eq_zero_left e, norm_neg]
  exact norm_sum_le_of_le _ fun k _ =>
    norm_mul_le_of_le ((hu k).trans_eq (pow_mul' _ _ _)) (norm_pow_le _ _)

theorem exists_hasWeight (hα : (eval₂Hom (Int.castRingHom R) t).IsIntegralElem α) :
    ∃ H, HasWeight t H α := by
  have hQ : ∀ Q, ∃ H, HasWeight t H (eval₂Hom (Int.castRingHom R) t Q) := fun Q => by
    induction Q using MvPolynomial.induction_on with
    | C n =>
      obtain ⟨H, h⟩ := pow_unbounded_of_one_lt |n| one_lt_two
      exact ⟨H, by rw [eval₂Hom_C]; exact hasWeight_intCast h.le⟩
    | add P Q hP hQ =>
      obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro hP hQ
      rw [map_add]
      exact ⟨_, (ha.mono (le_max_left a b)).add (hb.mono (le_max_right a b))⟩
    | mul_X P i hP =>
      rw [map_mul, eval₂Hom_X']
      exact ⟨_, hP.choose_spec.mul (hasWeight_self t i)⟩
  choose w hw using hQ
  obtain ⟨P, hP, h⟩ := hα
  refine ⟨(Finset.range P.natDegree).sup (w ∘ P.coeff) + 1,
    hasWeight_of_monic (hP.map _) ((Polynomial.eval_map _ _).trans h) fun k hk => ?_⟩
  rw [Polynomial.coeff_map]
  exact (hw _).mono ((Finset.le_sup (f := w ∘ P.coeff) (Finset.mem_range.2
    (hk.trans_le Polynomial.natDegree_map_le))).trans (Nat.le_mul_of_pos_left _ (by omega)))

end MainClauses.AnabelianReciprocity.ProP.Bound
