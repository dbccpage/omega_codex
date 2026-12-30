import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylIntegralMean.LocalMeanOne
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
open MeasureTheory Filter Topology Finset ArtinGaloisProofs.MatchedMeanOne
open ArtinGalois.BaseChangeLemmaOfInputs (snocInvProd)
open ArtinGalois.AutomorphicAnalyticInputs (weylNumeratorGL weylNumeratorSp)
open SymplecticTransfer (schur hc lastZ)
namespace ArtinSoluble.X.Fr.LocalMeanFunction
variable {n K m : ℕ} {y y' : Fin n → ℂ}

def VanishesFrom (K : ℕ) (y : Fin n → ℂ) : Prop := ∀ i : Fin n, K ≤ i → y i = 0

theorem sum_le_mul_of_eq_zero_of_le {f : Fin n → ℕ} {B : ℕ} (h : ∀ i : Fin n, K ≤ i → f i = 0) (le : ∀ i, f i ≤ B) : ∑ i, f i ≤ K * B := by
  rw [← sum_filter_of_ne (p := fun i : Fin n => i.1 < K) fun i _ k => not_le.1 (mt (h i) k)]
  exact (sum_le_card_nsmul _ _ B fun i _ => le i).trans (Nat.mul_le_mul_right _ (by simp [Fin.card_filter_val_lt]))

theorem hc_smul (t : ℂ) (k : ℤ) : hc (fun i => t * y i) k = t ^ k * hc y k := by
  cases k <;> simp [WhittakerFunctionals.hc_eq, WhittakerFunctionals.CompleteHomogeneousEval, Multiset.prod_map_mul, mul_sum]

theorem hc_tail (y : Fin (n + 1) → ℂ) (k : ℤ) : hc (Fin.tail y) k = hc y k - y 0 * hc y (k - 1) := by
  simp only [WhittakerFunctionals.hc_eq]
  obtain h | rfl | h := lt_trichotomy k 0
  · rw [if_neg h.not_ge, if_neg h.not_ge, if_neg (by omega)]; simp
  · simp [WhittakerFunctionals.completeHomogeneous_zero₂]
  rw [if_pos h.le, if_pos h.le, if_pos (by omega), show k.toNat = (k - 1).toNat + 1 by omega, WhittakerFunctionals.completeHomogeneous_succ y]
  simp <;> rfl

theorem VanishesFrom.rec' (h : VanishesFrom K y) (le : K ≤ n) (x : Fin m → ℂ) (z : ∀ k : ℤ, -K < k → k ≤ 0 → ∑ j : Fin m, hc y (k + j) * x j = 0) :
    ∀ k : ℤ, -K < k → ∑ j : Fin m, hc y (k + j) * x j = 0 := by
  induction K generalizing n with
  | zero =>
    rw [show y = fun i => 0 * y i from funext fun i => by simp [h i]]
    exact fun k _ => sum_eq_zero fun j _ => by rw [hc_smul, zero_zpow _ (by omega)]; simp
  | succ K ih =>
    obtain _ | n := n; · omega
    replace ih := ih (y := Fin.tail y) (fun i _ => h _ (by simpa)) (by omega)
    simp only [hc_tail, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum, add_sub_right_comm, sub_eq_zero] at ih
    replace ih := ih fun k _ _ => by rw [z, z, mul_zero] <;> omega
    intro k lt
    induction k with
    | succ k e => rw [ih _ (by omega), add_sub_cancel_right, e (by omega), mul_zero]
    | _ => exact z _ lt (by omega)

theorem nonneg (μ : UnitaryLift.Dom n) (i) : 0 ≤ μ.1 i := μ.2.2.trans (WhittakerFunctionals.lastEntry_le_of_antitone μ.2.1 i)

theorem VanishesFrom.schur (h : VanishesFrom K y) (μ : UnitaryLift.Dom n) {o : Fin n} (le : K ≤ o) (pos : 0 < μ.1 o) : schur μ.1 y = 0 := by
  by_cases l : lastZ μ.1 = 0; swap
  · rw [SymplecticTransfer.schur, prod_eq_zero (mem_univ o) (h o le), zero_zpow _ l, zero_mul]
  obtain ⟨x, ne, e⟩ := Matrix.exists_mulVec_eq_zero_iff.2 (Matrix.det_eq_zero_of_row_eq_zero
    (A := .of fun i j : Fin n => if i < o then hc y (-(i : ℤ) + j) else if o < i then hc y (μ.1 i - lastZ μ.1 - i + j) else 0) o (by simp))
  refine mul_eq_zero_of_right _ (Matrix.exists_mulVec_eq_zero_iff.1 ⟨x, ne, funext fun i => ?_⟩)
  obtain lt | ge := lt_or_ge o i
  · simpa [Matrix.mulVec, lt, lt.not_gt] using congrFun e i
  refine VanishesFrom.rec' (K := o) (fun i k => h i (le.trans k)) o.2.le x (fun k lt k0 => ?_) (μ.1 i - lastZ μ.1 - i) (by have := μ.2.1 ge; omega)
  obtain ⟨i, io, rfl⟩ : ∃ i < o, k = -(i : ℤ) := ⟨⟨k.natAbs, by omega⟩, show k.natAbs < o.1 by omega, by dsimp only; omega⟩
  simpa [Matrix.mulVec, dotProduct, io] using congrFun e i

def size (μ : UnitaryLift.Dom n) : ℕ := ∑ i, (μ.1 i).toNat

theorem VanishesFrom.size (h : VanishesFrom K y) {μ : UnitaryLift.Dom n} {B : ℕ} (le : ∀ i, μ.1 i ≤ B) (ne : SymplecticTransfer.schur μ.1 y ≠ 0) : size μ ≤ K * B :=
  sum_le_mul_of_eq_zero_of_le (fun _ k => Int.toNat_eq_zero.2 (not_lt.1 (mt (h.schur μ k) ne))) fun i => Int.toNat_le.2 (le i)

theorem schur_smul {t : ℂ} (h : t ≠ 0) (μ : UnitaryLift.Dom n) : schur μ.1 (fun i => t * y i) = t ^ size μ * schur μ.1 y := by
  have e (f : Fin n → ℤ) (s) : ∏ i ∈ s, t ^ f i = t ^ ∑ i ∈ s, f i := by induction s using Finset.induction <;> simp [*, zpow_add₀]
  simp only [schur, hc_smul, Matrix.det_apply', Matrix.of_apply, prod_mul_distrib, mul_zpow, ← prod_zpow, e, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  have : (size μ : ℤ) = ∑ _ : Fin n, lastZ μ.1 + ∑ i, (μ.1 (σ i) - lastZ μ.1 - σ i + i) := by
    simp [size, nonneg, sum_add_distrib, Equiv.sum_comp σ μ.1, Equiv.sum_comp σ fun i : Fin n => (i : ℤ)]
  rw [← zpow_natCast t, this, zpow_add₀ h]; ring

theorem finite_box (n B : ℕ) : {μ : UnitaryLift.Dom n | ∀ i, μ.1 i ≤ B}.Finite :=
  ((Set.finite_Icc (0 : Fin n → ℤ) fun _ => B).preimage Subtype.val_injective.injOn).subset fun μ h => ⟨nonneg μ, h⟩

theorem summable_schur (h : ∀ i, ‖y i‖ < 1) (N : ℕ) : ∀ᶠ ρ : ℝ in 𝓝 1, Summable fun μ : UnitaryLift.Dom n => (∏ i, ρ ^ μ.1 i) ^ N * ‖schur μ.1 y‖ := by
  obtain ⟨r, lt, r1⟩ := exists_between ((pi_norm_lt_iff one_pos).2 h)
  obtain ⟨C, -, bd⟩ := schur_bd_y n (norm_nonneg y) lt r1.le
  have := (norm_nonneg y).trans_lt lt
  filter_upwards [lt_mem_nhds one_pos, (((continuous_pow N).tendsto (1 : ℝ)).mul_const r).eventually_lt_const (u := 1) (by simpa)] with ρ _ k
  refine ((summable_dom n (by positivity) k).mul_left C).of_nonneg_of_le (fun _ => by positivity) fun μ => ?_
  grw [bd μ y (norm_le_pi_norm y)]
  simp only [mul_zpow, prod_mul_distrib, ← prod_pow, zpow_pow_comm]; exact (mul_left_comm ..).le

theorem integ {F : (Fin m → ℝ) → ℂ} (h : Continuous F) : Integrable F (nu m) := by
  rw [nu, ← Measure.restrict_pi_pi]
  exact (h.integrableOn_Icc (μ := volume) (a := 0) (b := 1)).mono_set fun x k => ⟨fun i => (k i trivial).1.le, fun i => (k i trivial).2⟩

theorem integral_series {J : Type} [Countable J] {G : J → (Fin m → ℝ) → ℂ} {W f : _ → ℂ} {s : J → ℂ} {F : Set J} {B : J → ℝ} (fin : F.Finite)
    (z : ∀ p ∉ F, ∫ θ, G p θ * W θ ∂nu m = 0) (h : ∀ θ, HasSum (fun p => G p θ * s p) (f θ)) (cG : ∀ p, Continuous (G p)) (cW : Continuous W)
    (le : ∀ p θ, ‖G p θ‖ ≤ B p) (sm : Summable fun p => B p * ‖s p‖) :
    ∫ θ, f θ * W θ ∂nu m = ∑ p ∈ fin.toFinset, (∫ θ, G p θ * W θ ∂nu m) * s p := by
  refine (hasSum_integral_of_dominated_convergence (fun p θ => B p * ‖s p‖ * ‖W θ‖) (fun p => (integ (by fun_prop)).1)
    (fun p => .of_forall fun θ => by grw [norm_mul, norm_mul, le]) (.of_forall fun _ => sm.mul_right _)
    (by simp only [tsum_mul_right]; exact (integ cW).norm.const_mul _) (.of_forall fun θ => (h θ).mul_right (W θ))).unique ?_
  simp only [mul_right_comm _ (s _), integral_mul_const]
  exact hasSum_sum_of_ne_finset_zero fun p k => by rw [z p (by simpa using k), zero_mul]

def PolyOn (D : ℕ) (U : ℂ → Prop) (f : ℂ → ℂ) : Prop := ∃ P : Polynomial ℂ, P.natDegree ≤ D ∧ ∀ t ≠ 0, U t → f t = P.eval t

theorem polyOn_of {J : Type} {F : Set J} (fin : F.Finite) {D : ℕ} {U : ℂ → Prop} {f : ℂ → ℂ} (c s : J → ℂ) (d : J → ℕ) (deg : ∀ p ∈ F, s p ≠ 0 → d p ≤ D)
    (e : ∀ t : ℂ, t ≠ 0 → U t → f t = ∑ p ∈ fin.toFinset, c p * (t ^ d p * s p)) : PolyOn D U f := by
  refine ⟨∑ p ∈ fin.toFinset, .monomial (d p) (c p * s p), Polynomial.natDegree_sum_le_of_forall_le _ _ fun p k => ?_, fun t a b => ?_⟩
  · by_cases z : s p = 0
    exacts [by simp [z], (Polynomial.natDegree_monomial_le _).trans (deg p (by simpa using k) z)]
  simp only [e t a b, Polynomial.eval_finsetSum, Polynomial.eval_monomial, mul_assoc, mul_comm (t ^ _)]

def laurentSum (c : Fin (K + 1) × Fin (K + 1) → ℂ) (x : ℂ) : ℂ := ∑ k, c k * x ^ (k.1 - k.2 : ℤ)

theorem VanishesFrom.exists_prod_eq_laurentSum (h : VanishesFrom K y) (h' : VanishesFrom K y') : ∃ c, ∀ x ≠ 0, (∏ i, (1 - x * y i)) * ∏ i, (1 - x⁻¹ * y' i) = laurentSum (K := K) c x := by
  have k {y : Fin n → ℂ} (h : VanishesFrom K y) : ∃ c : ℕ → ℂ, ∀ x, ∏ i, (1 - x * y i) = ∑ k ∈ range (K + 1), c k * x ^ k := by
    have d : (∏ i, (1 - .C (y i) * .X) : Polynomial ℂ).natDegree ≤ K * 1 :=
      (Polynomial.natDegree_prod_le _ _).trans (sum_le_mul_of_eq_zero_of_le (fun i k => by simp [h i k]) fun i => by compute_degree)
    rw [mul_one] at d
    exact ⟨_, fun x => .trans (by simp [Polynomial.eval_prod, mul_comm x]) (Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le d) x)⟩
  obtain ⟨⟨c, e⟩, d, f⟩ := And.intro (k h) (k h')
  refine ⟨fun k => c k.1 * d k.2, fun x ne => ?_⟩
  rw [e, f, sum_range, sum_range, sum_mul_sum, LocalMeanFunction.laurentSum, Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp only [zpow_sub₀ ne, zpow_natCast]; ring

variable (c : Fin (K + 1) × Fin (K + 1) → ℂ)

theorem continuous_snocInvProd_zpow (j) (k : ℤ) : Continuous fun θ => snocInvProd (n := n) (ep θ) j ^ k := ((continuous_apply j).comp (continuous_snocInvProd_torusExp n)).zpow₀ k fun θ => .inl (snocInvProd_torusExp_ne_zero θ j)
theorem continuous_expAngle_zpow (j : Fin n) (k : ℤ) : Continuous fun θ => ep θ j ^ k := ((continuous_apply j).comp continuous_torusExp).zpow₀ k fun θ => .inl (torusExp_ne_zero θ j)
theorem continuous_laurent₂ {x : (Fin m → ℝ) → ℂ} (h : ∀ k : ℤ, Continuous (x · ^ k)) : Continuous fun θ => laurentSum c (x θ) :=
  continuous_finsetSum _ fun _ _ => (h _).const_mul _

def wSU (θ : Fin (2 * n) → ℝ) : ℂ := (‖weylNumeratorGL 0 (snocInvProd (ep θ))‖ ^ 2 : ℝ) * ∏ j, laurentSum c (snocInvProd (ep θ) j)
def wSp (θ : Fin n → ℝ) : ℂ := (‖weylNumeratorSp 0 (ep θ)‖ ^ 2 : ℝ) * ∏ j, laurentSum c (ep θ j)

theorem integral_schur_eq_zero {l : Fin (2 * n + 1) → ℤ} (h : Antitone l) (a b) (lt : l b + 2 * K < l a) : ∫ θ, schur l (snocInvProd (ep θ)) * wSU c θ ∂nu _ = 0 := by
  obtain ⟨u, v, _⟩ : ∃ u v : Fin (2 * n + 1), u.1 = 0 ∧ v.1 = 2 * n ∧ l a ≤ l u ∧ l v ≤ l b := ⟨0, .last _, rfl, rfl, h (Fin.zero_le a), h (Fin.le_last b)⟩
  simp only [wSU, ofReal_norm_sq_eq_mul_conj, ← mul_assoc, schur_mul_alternantA_zero _ h _ (snocInvProd_torusExp_ne_zero _)]
  simp only [alternantA_mul_conj_eq_sum, laurentSum, Fintype.prod_sum]
  simp only [← Fintype.sum_prod_type', sum_mul_sum, prod_mul_distrib]
  have e (θ) (u v : ℂ) (f g : Fin (2 * n + 1) → ℤ) : (u * ∏ j, snocInvProd (ep θ) j ^ f j) * (v * ∏ j, snocInvProd (ep θ) j ^ g j) = u * v * ∏ j, snocInvProd (ep θ) j ^ (f j + g j) := by
    simp only [zpow_add₀ (snocInvProd_torusExp_ne_zero _ _), prod_mul_distrib]; ring
  simp only [e]
  rw [integral_finsetSum _ fun _ _ => (monoSU_int _).const_mul _]
  refine sum_eq_zero fun ⟨⟨σ, τ⟩, k⟩ _ => ?_
  rw [integral_const_mul, int_monoSU, if_neg, mul_zero]
  intro q
  obtain ⟨z, q⟩ : ∃ z : ℤ, ∀ j, l (σ j) + (2 * n + 1 : ℕ) - 1 - σ j - (0 + (2 * n + 1 : ℕ) - 1 - τ j) + ((k j).1 - (k j).2) = z := ⟨_, Fin.lastCases rfl q⟩
  obtain ⟨u, rfl⟩ := σ.surjective u; obtain ⟨v, rfl⟩ := σ.surjective v
  have := q u; have := q v; omega

theorem integral_symplecticCharacter_eq_zero (μ : UnitaryLift.Dom n) (a) (lt : K < μ.1 a) : ∫ θ, UnitaryLift.symplecticCharacter μ.1 (UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ)) * wSp c θ ∂nu n = 0 := by
  have e θ : UnitaryLift.symplecticCharacter μ.1 (UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ)) * weylNumeratorSp 0 (ep θ) = weylNumeratorSp μ.1 (ep θ) := by rw [← symplecticAlternant_eq, ← symplecticAlternant_eq]; exact UnitaryLift.symplecticWeylCharacterFormula_holds₂ n μ.1 _ μ.2.1 μ.2.2
  simp only [wSp, ofReal_norm_sq_eq_mul_conj, ← mul_assoc, e]
  simp only [alternantC_mul_conj_eq_sum]
  simp only [← Fintype.sum_prod_type', sum_mul, mul_assoc, ← prod_mul_distrib]
  rw [integral_finsetSum]; swap
  · exact fun _ _ => ((integ (continuous_finsetProd _ fun j _ =>
      (((continuous_expAngle_zpow j _).sub (continuous_expAngle_zpow j _)).mul ((continuous_expAngle_zpow j _).sub (continuous_expAngle_zpow j _))).mul (continuous_laurent₂ c (continuous_expAngle_zpow j)))).const_mul _).const_mul _
  have z (u v : ℤ) (h : 0 ≤ v) (k : v + K < u) : ∫ θ in Set.Ioc (0 : ℝ) 1, (fun x => gC u v x * laurentSum c x) (Complex.exp (2 * Real.pi * .I * θ)) = 0 := by
    have e {x : ℂ} (ne : x ≠ 0) : gC u v x * laurentSum c x = ∑ p : (Fin (K + 1) × Fin (K + 1)) × Bool × Bool, (if p.2.1 = p.2.2 then -c p.1 else c p.1) *
        x ^ (cond p.2.1 u (-u) + cond p.2.2 v (-v) + (p.1.1 - p.1.2)) := by
      rw [Fintype.sum_prod_type, laurentSum, mul_sum]
      exact sum_congr rfl fun _ _ => by simp [Fintype.sum_prod_type, gC, zpow_add₀ ne]; ring
    simp only [e (Complex.exp_ne_zero _)]
    rw [integral_finsetSum _ fun _ _ => (cont_circ _).integrableOn_Ioc.const_mul _]
    exact sum_eq_zero fun ⟨k, s, t⟩ _ => by rw [integral_const_mul, circ_int]; exact mul_eq_zero_of_right _ (if_neg (by cases s <;> cases t <;> dsimp <;> (first | (simp at *; (omega)) | (simp_all; (omega)) | (push_cast at *; (omega)) | (dsimp only at *; (omega)) | (norm_num at *; (omega)) | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim))))
  refine sum_eq_zero fun ⟨σ, τ⟩ _ => ?_
  obtain ⟨u, _⟩ : ∃ u, (σ u).1 = 0 := ⟨σ.symm ⟨0, a.pos⟩, by simp⟩
  have := μ.2.1 (show σ u ≤ a by omega)
  rw [integral_const_mul, integral_const_mul, int_prod fun j x => gC (μ.1 (σ j) + n - σ j) (0 + n - τ j) x * laurentSum c x,
    prod_eq_zero (mem_univ u) (z _ _ (by omega) (by omega)), mul_zero, mul_zero]

theorem polynomialOnRay_specialUnitary (h : VanishesFrom K y) (h' : VanishesFrom K y') : PolyOn (K * (2 * K) + K * (2 * K)) (fun t => (∀ i, ‖t * y i‖ < 1) ∧ ∀ i, ‖t * y' i‖ < 1) fun t =>
    ∫ θ, (∏ i, ∏ j, (1 - t * y i * (t * y' j))) / ((∏ a, ∏ i, (1 - snocInvProd (ep θ) a * (t * y i))) * ∏ a, ∏ i, (1 - (snocInvProd (ep θ) a)⁻¹ * (t * y' i))) *
      wSU c θ ∂nu (2 * n) := by
  have fin := (finite_box n (2 * K)).prod (finite_box n (2 * K))
  refine polyOn_of fin (fun p => ∫ θ, schur (UnitaryLift.mix p.1.1 p.2.1) (snocInvProd (ep θ)) * wSU c θ ∂nu _) (fun p => schur p.1.1 y * schur p.2.1 y') _
    (fun p k ne => add_le_add (h.size k.1 (left_ne_zero_of_mul ne)) (h'.size k.2 (right_ne_zero_of_mul ne))) fun t ne lt => ?_
  obtain ⟨ρ, ρ1, s, s'⟩ := ((summable_schur lt.1 1).and (summable_schur lt.2 (2 * n + 1))).exists_gt
  obtain ⟨C, -, bd⟩ := schur_mix_bd n ρ1
  simp only [pow_add, mul_mul_mul_comm (t ^ _), ← schur_smul ne]
  refine integral_series fin (fun p k => ?_) (fun θ => ?_) (fun p => continuous_iff_continuousAt.2 fun θ =>
    (WhittakerFunctionals.schur_cont _ (snocInvProd_torusExp_ne_zero θ)).comp (f := fun θ => snocInvProd (ep θ)) (continuous_snocInvProd_torusExp n).continuousAt)
    ((continuous_normSq_alternant_snocInvProd n).mul (continuous_finsetProd _ fun j _ => continuous_laurent₂ c (continuous_snocInvProd_zpow j))) (fun p θ => bd p.1 p.2 _ (norm_snocInvProd_torusExp θ))
    (((s.mul_of_nonneg s' (fun _ => by dsimp; positivity) fun _ => by dsimp; positivity).mul_left C).congr fun _ => by rw [norm_mul]; ring)
  · obtain ⟨i, k⟩ | ⟨i, k⟩ := (not_and_or.1 k).imp not_forall.1 not_forall.1
    · exact integral_schur_eq_zero c (UnitaryLift.KoikeCauchyDeterminant.mix_anti _ _) ⟨i, by omega⟩ ⟨n, by omega⟩ (by simpa [UnitaryLift.mix] using k)
    have : ¬ 2 * n - i < n ∧ 2 * n - i ≠ n ∧ 2 * n - (2 * n - i) = i := by omega
    exact integral_schur_eq_zero c (UnitaryLift.KoikeCauchyDeterminant.mix_anti _ _) ⟨n, by omega⟩ ⟨2 * n - i, by omega⟩ (by simpa [UnitaryLift.mix, this] using k)
  · exact (UnitaryLift.stKoike n _ (t * y ·) (t * y' ·) (snocInvProd_torusExp_ne_zero θ) fun a i => by simpa [norm_snocInvProd_torusExp] using And.intro (lt.1 i) (lt.2 i)).congr_fun fun _ => (mul_assoc ..).symm

theorem polynomialOnRay_symplectic (h : VanishesFrom K y) : PolyOn (K * K) (fun t => ∀ i, ‖t * y i‖ < 1) fun t =>
    ∫ θ, (∏ i, ∏ j ∈ Ioi i, (1 - t * y i * (t * y j))) / (∏ a, ∏ i, (1 - UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ) a * (t * y i))) * wSp c θ ∂nu n := by
  refine polyOn_of (finite_box n K) (fun μ => ∫ θ, UnitaryLift.symplecticCharacter μ.1 (UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ)) * wSp c θ ∂nu n) _ _ (fun _ => h.size) fun t ne lt => ?_
  obtain ⟨ρ, ρ1, s⟩ := (summable_schur lt 1).exists_gt
  obtain ⟨C, -, bd⟩ := symplecticCharacter_bd n ρ1
  simp only [← schur_smul ne]
  exact integral_series _ (fun μ k => (not_forall.1 k).elim fun a k => integral_symplecticCharacter_eq_zero c μ a (not_le.1 k))
    (fun θ => UnitaryLift.symplecticCauchyIdentity_holds n (symplecticTorusUnits θ) (t * y ·) fun a i => by simpa [norm_symplecticEigenvalues] using lt i) (fun μ => (cont_symplecticCharacter μ.1).comp (cont_symplecticEigenvalues n))
    ((Complex.continuous_ofReal.comp ((continuous_alternantC_zero n).norm.pow 2)).mul (continuous_finsetProd _ fun j _ => continuous_laurent₂ c (continuous_expAngle_zpow j)))
    (fun μ θ => bd μ _ fun a => (norm_symplecticEigenvalues θ a).le) ((s.mul_left C).congr fun _ => by ring)

end ArtinSoluble.X.Fr.LocalMeanFunction
