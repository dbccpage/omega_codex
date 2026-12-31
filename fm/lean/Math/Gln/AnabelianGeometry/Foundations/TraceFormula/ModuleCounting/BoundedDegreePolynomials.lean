import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.IdealOfRationalPoint
import Mathlib.Algebra.Polynomial.OfFn
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

structure DefinabilityHypotheses₂ (ka : Type) {K : Type} [Field ka] [Field K] [Algebra ka K] (C : CoordinateChart K) (S : ValuationSubringSet K) (T : Finset (P ka K)) : Prop where
  k1 : K1
  ok : IsAdmissibleCurveCoordinates C ka S
  hT : ∀ x, x ∈ T ↔ x.1 ∈ S
variable {C : CoordinateChart K} [Fact C.p.Prime] {S : ValuationSubringSet K} {T : Finset (P ka K)} {σ τ : Type}

theorem definable_and₂ (H : DefinabilityHypotheses₂ ka C S T) {Q Q'} (h : D1 ka C σ Q) (h' : D1 ka C σ Q') : D1 ka C σ fun X a => Q X a ∧ Q' X a := by
  obtain ⟨f, h1, h2⟩ := ((H.k1 ka K C S T H.ok H.hT σ Unit).1 _ _ h h').2
  exact ⟨f, h1, fun X ι a hX => by rw [h2 X ι a hX]; by_cases q : Q X a <;> by_cases q' : Q' X a <;> simp [q, q']⟩

theorem definable_forall_finset (H : DefinabilityHypotheses₂ ka C S T) {I : Type} {Q : I → _} (h : ∀ i, D1 ka C σ (Q i)) (s : Finset I) : D1 ka C σ fun X a => ∀ i ∈ s, Q i X a := by
  induction s using Finset.induction_on with
  | empty => exact d1_congr ((H.k1 ka K C S T H.ok H.hT σ Unit).2.2.2 _ polynomialFamily_zero).2.2.1 (by simp)
  | insert i s _ ih => exact d1_congr (definable_and₂ H (h i) ih) (by simp)

theorem definable_forall (H : DefinabilityHypotheses₂ ka C S T) {I : Type} [Fintype I] {Q : I → _} (h : ∀ i, D1 ka C σ (Q i)) : D1 ka C σ fun X a => ∀ i, Q i X a :=
  d1_congr (definable_forall_finset H h Finset.univ) (by simp)

theorem definable_exists_of_unique (H : DefinabilityHypotheses₂ ka C S T) [Fintype τ] {Q} (h : D1 ka C (σ ⊕ τ) Q)
    (u : ∀ X a z z', X.IsValidConstantExtension → Q X (Sum.elim a z) → Q X (Sum.elim a z') → z = z') : D1 ka C σ fun X a => ∃ z, Q X (Sum.elim a z) := by
  obtain ⟨f, h1, h2⟩ := (H.k1 ka K C S T H.ok H.hT σ τ).2.1 _ h
  refine ⟨f, h1, fun X ι a hX => ?_⟩
  rw [h2 X ι a hX]
  beta_reduce
  split_ifs with q
  · obtain ⟨z, hz⟩ := q
    rw [finsum_eq_single _ z fun y hy => if_neg fun e => hy (u X a _ _ hX e hz), if_pos hz]
  · exact finsum_eq_zero_of_forall_eq_zero fun z => if_neg fun e => q ⟨z, e⟩

theorem definableSet_padd (H : DefinabilityHypotheses₂ ka C S T) {f f' : (X : Ce ka K) → (σ → X.kb) → X.L} (h : IsPolynomialFamily₂ ka σ f) (h' : IsPolynomialFamily₂ ka σ f') : IsPolynomialFamily₂ ka σ fun X a => f X a + f' X a :=
  (((H.k1 ka K C S T H.ok H.hT σ Unit).2.2.2 _ h).1 _ h').1
theorem polynomialFamily_mul₂ (H : DefinabilityHypotheses₂ ka C S T) {f f' : (X : Ce ka K) → (σ → X.kb) → X.L} (h : IsPolynomialFamily₂ ka σ f) (h' : IsPolynomialFamily₂ ka σ f') : IsPolynomialFamily₂ ka σ fun X a => f X a * f' X a :=
  (((H.k1 ka K C S T H.ok H.hT σ Unit).2.2.2 _ h).1 _ h').2

theorem definableSet_pk (b : K) : IsPolynomialFamily₂ ka σ fun (X : Ce ka K) _ => algebraMap K X.L b := polyFamily_pc (polynomialFamily_aeval_smul 1 b) (by simp)

theorem polynomialFamily_sum₂ (H : DefinabilityHypotheses₂ ka C S T) {I : Type} (s : Finset I) {f : I → (X : Ce ka K) → (σ → X.kb) → X.L} (h : ∀ i, IsPolynomialFamily₂ ka σ (f i)) :
    IsPolynomialFamily₂ ka σ fun X a => ∑ i ∈ s, f i X a := by
  induction s using Finset.induction_on with
  | empty => exact polynomialFamily_zero
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using definableSet_padd H (h i) ih

theorem polynomialFamily_prod (H : DefinabilityHypotheses₂ ka C S T) {I : Type} (s : Finset I) {f : I → (X : Ce ka K) → (σ → X.kb) → X.L} (h : ∀ i, IsPolynomialFamily₂ ka σ (f i)) :
    IsPolynomialFamily₂ ka σ fun X a => ∏ i ∈ s, f i X a := by
  induction s using Finset.induction_on with
  | empty => exact polyFamily_pc (definableSet_pk (1 : K)) (by simp)
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using polynomialFamily_mul₂ H (h i) ih

theorem definable_eq_of_polynomial (H : DefinabilityHypotheses₂ ka C S T) {f f' : (X : Ce ka K) → (σ → X.kb) → X.L} (h : IsPolynomialFamily₂ ka σ f) (h' : IsPolynomialFamily₂ ka σ f') : D1 ka C σ fun X a => f X a = f' X a :=
  d1_congr ((H.k1 ka K C S T H.ok H.hT σ Unit).2.2.2 _ (definableSet_padd H h (polynomialFamily_mul₂ H (polynomialFamily_aeval_smul 1 (-1)) h'))).2.2.1 fun X a _ => by
    simp [add_neg_eq_zero]

theorem polynomialFamily_aeval_ofFn (H : DefinabilityHypotheses₂ ka C S T) {N : ℕ} (e : Fin N → σ) (t : K) :
    IsPolynomialFamily₂ ka σ fun (X : Ce ka K) a => aeval (algebraMap K X.L t) (ofFn N fun n => a (e n)) :=
  polyFamily_pc (polynomialFamily_sum₂ H Finset.univ fun n : Fin N => polynomialFamily_aeval_smul (MvPolynomial.X (e n)) (t ^ (n : ℕ))) fun X a _ => by
    simp [ofFn_eq_sum_monomial, aeval_monomial, Algebra.smul_def]

theorem polynomialFamily_coeff_ofFn {N : ℕ} (e : Fin N → σ) (m : ℕ) :
    IsPolynomialFamily₂ ka σ fun (X : Ce ka K) a => algebraMap X.kb X.L ((ofFn N fun n => a (e n)).coeff m) := by
  by_cases h : m < N
  · exact polyFamily_pc (polynomialFamily_aeval_smul (MvPolynomial.X (e ⟨m, h⟩)) 1) fun X a _ => by simp [ofFn_coeff_eq_val_of_lt _ h, Algebra.smul_def]
  · exact polyFamily_pc polynomialFamily_zero fun X a _ => by simp [ofFn_coeff_eq_zero_of_ge _ (not_lt.1 h)]

theorem definable_coeff_ofFn_eq_one (H : DefinabilityHypotheses₂ ka C S T) {N : ℕ} (e : Fin N → σ) (m : ℕ) :
    D1 ka C σ fun X a => (ofFn N fun n => a (e n)).coeff m = 1 :=
  d1_congr (definable_eq_of_polynomial H (polynomialFamily_coeff_ofFn e m) (definableSet_pk 1)) fun X a _ => by simp

theorem definable_degree_ofFn_lt (H : DefinabilityHypotheses₂ ka C S T) {N : ℕ} (e : Fin N → σ) (m : ℕ) :
    D1 ka C σ fun X a => (ofFn N fun n => a (e n)).degree < m :=
  d1_congr (definable_forall_finset H (fun i => definable_eq_of_polynomial H (polynomialFamily_coeff_ofFn e i) polynomialFamily_zero) (Finset.Ico m N)) fun X a _ => by
    simp only [degree_lt_iff_coeff_zero, map_eq_zero, Finset.mem_Ico]
    exact ⟨fun h i hi => (lt_or_ge i N).elim (fun l => h i ⟨hi, l⟩) (ofFn_coeff_eq_zero_of_ge _), fun h i hi => h i hi.1⟩

section
variable {F : Type} [Field F] {r : ℕ} {A : Matrix (Fin r) (Fin r) F[X]}
theorem hermiteForm_and_natDegree_iff (d : Fin r → ℕ) : (IsHermiteNormalForm₂ A ∧ ∀ i, (A i i).natDegree = d i) ↔
    ∀ i, (A i i).coeff (d i) = 1 ∧ ∀ j, (A i j).degree < (if j < i then 0 else if i < j then d i else d i + 1 : ℕ) := by
  rw [IsHermiteNormalForm₂, ← forall_and]
  refine forall_congr' fun i => ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h3 ▸ h1, fun j => ?_⟩, fun ⟨h1, h2⟩ => ?_⟩
  · have e := degree_eq_natDegree h1.ne_zero
    split_ifs with a b
    · rw [(h2 j).1 a]; simp
    · rw [← h3, ← e]; exact (h2 j).2 b
    · obtain rfl := le_antisymm (not_lt.1 a) (not_lt.1 b)
      rw [e, h3]; exact_mod_cast Nat.lt_succ_self _
  · have h0 : A i i ≠ 0 := fun e => by simp [e] at h1
    have h3 : (A i i).natDegree ≤ d i := Nat.lt_succ_iff.1 ((natDegree_lt_iff_degree_lt h0).2 (by simpa using h2 i))
    have h4 := natDegree_eq_of_le_of_coeff_ne_zero h3 (by simp [h1])
    refine ⟨⟨monic_of_natDegree_le_of_coeff_eq_one _ h3 h1, fun j => ⟨fun a => ?_, fun a => ?_⟩⟩, h4⟩
    · simpa [a] using h2 j
    · rw [degree_eq_natDegree h0, h4]; simpa [a, a.not_gt] using h2 j

theorem det_eq_prod_diag_of_hermiteForm (h : IsHermiteNormalForm₂ A) : A.det = ∏ i, A i i := det_of_upperTriangular fun i j e => ((h i).2 j).1 e

theorem degree_lt_of_hermiteForm_mulVec (h : IsHermiteNormalForm₂ A) {N : ℕ} {Y : Fin r → F[X]} (hy : ∀ i, ((A *ᵥ Y) i).degree < N) (j) : (Y j).degree < N := by
  have : Nonempty (Fin r) := ⟨j⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => (Y i).degree
  refine (hi j).trans_lt ?_
  by_cases h0 : Y i = 0
  · simp [h0]
  have h1 := (h i).1.ne_zero
  refine lt_of_le_of_lt ?_ (hy i)
  rw [mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), degree_add_eq_left_of_degree_lt]
  · exact degree_le_of_dvd (dvd_mul_left _ _) (mul_ne_zero h1 h0)
  · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (bot_lt_iff_ne_bot.2 (degree_ne_bot.2 (mul_ne_zero h1 h0)))).2 fun l hl => ?_)
    rw [degree_mul, degree_mul]
    refine (add_le_add le_rfl (hi l)).trans_lt (WithBot.add_lt_add_right (degree_ne_bot.2 h0) ?_)
    rcases (Finset.ne_of_mem_erase hl).lt_or_gt with a | a
    · rw [((h i).2 l).1 a]; exact bot_lt_iff_ne_bot.2 (degree_ne_bot.2 h1)
    · exact ((h i).2 l).2 a

theorem mulVec_injective_of_hermiteForm (h : IsHermiteNormalForm₂ A) {Y Y' : Fin r → F[X]} (e : A *ᵥ Y = A *ᵥ Y') : Y = Y' := funext fun j => by
  simpa [sub_eq_zero] using degree_lt_of_hermiteForm_mulVec h (N := 0) (Y := Y - Y') (fun i => by simp [mulVec_sub, e]) j

theorem exists_ofFn_eq_of_degree_lt {N : ℕ} {p : F[X]} (h : p.degree < N) : ∃ z, ofFn N z = p := ⟨fun n => p.coeff n, by
  ext m
  rcases lt_or_ge m N with a | a
  · rw [ofFn_coeff_eq_val_of_lt _ a]
  · rw [ofFn_coeff_eq_zero_of_ge _ a, (degree_lt_iff_coeff_zero _ _).1 h m a]⟩
end
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
