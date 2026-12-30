import Gln.ForMathlib.Group.Dickson
import Gln.GaussianModel.AbcAndZeta.Corollaries.SerreUniformity.Conjugates
import Gln.GaussianModel.AbcAndZeta.Corollaries.SerreUniformity.Hyperplanes
import Gln.GaussianModel.AbcAndZeta.Corollaries.SerreUniformity.LeadingCoefficient
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open UpperHalfPlane Function Real Modular NumberField IsDedekindDomain AbsoluteValue
open scoped Matrix.Module MatrixGroups LaurentSeries

namespace SerreUniformityTheory

variable {p n : ℕ} [Fact p.Prime] {O : ValuationSubring ℂ}

namespace SmallImagePoint

variable (S : SmallImagePoint p)

def HasCommonMultipleOfHeightLE (Y : ValuationSubring ℂ → Set ℂ) (a : ℝ) : Prop :=
  ∃ η ≠ 0, IsIntegral ℚ η ∧ absLogHeight₁ η ≤ 10 ^ 40 * S.referenceHeight * a ∧
    ∀ ⦃O : ValuationSubring ℂ⦄, O.valuation S.badModulus = 1 → ∀ ⦃s : Finset ℂ⦄, ↑s ⊆ Y O →
      O.valuation η ≤ ∏ y ∈ s, O.valuation (modularLambda S.P - y)

variable {S} in
theorem HasCommonMultipleOfHeightLE.of_cover {ι : Type} [Fintype ι] {Y : ι → _} {a : ι → ℝ}
    (h : ∀ i, S.HasCommonMultipleOfHeightLE (Y i) (a i)) {Z : ValuationSubring ℂ → Set ℂ} {A : ℝ}
    (covers : ∀ O, O.valuation S.badModulus = 1 → ∀ y ∈ Z O, ∃ i, y ∈ Y i O)
    (le : ∑ i, a i ≤ A) : S.HasCommonMultipleOfHeightLE Z A := by
  choose η ne_zero algebraic height_le divides using h
  refine ⟨∏ i, η i, Finset.prod_ne_zero_iff.2 fun i _ ↦ ne_zero i, .prod _ fun i _ ↦ algebraic i,
    ?height, fun O unit s subset ↦ ?divides⟩
  case height =>
    lift η to ι → algebraicClosure ℚ ℂ using algebraic
    calc _ ≤ ∑ i, absLogHeight₁ (η i : ℂ) := by
          simpa only [← SubmonoidClass.coe_finsetProd, absLogHeight₁_coe] using
            Finset.apply_prod_le_sum_apply _ (f := η) absLogHeight₁ (by simp) absLogHeight₁_mul_le
      _ ≤ _ := by
          grw [Finset.sum_le_sum fun i _ ↦ height_le i, ← Finset.mul_sum, le]
          positivity [S.referenceHeight_nonneg]
  case divides =>
    classical
    rw [_root_.map_prod]
    obtain rfl | ⟨y, hy⟩ := s.eq_empty_or_nonempty
    · exact Finset.prod_le_one' fun i _ ↦ divides i unit (s := ∅) (by simp)
    have := (covers O unit y (subset hy)).nonempty
    choose! index mem using covers O unit
    rw [← s.prod_fiberwise index]
    exact Finset.prod_le_prod' fun i _ ↦ divides i unit fun y hy ↦ by grind

section Leading

variable (Q : S.conjugates) {ψ : MatMod p} {G : HeckeRelation n ψ} {f}
  (hf : G.HasHeckeDivisor Q f) {μ : ℕ} (order_eq : orderAt (f 1) S.P = μ)
include hf order_eq

theorem valuation_taylorCoeff_le_prod (unit : O.valuation S.badModulus = 1) {s : Finset ℂ} {m : ℕ}
    (zeros : ∀ y ∈ s, y ≠ modularLambda S.P ∧
      ∃ X R, modularLambda R = y ∧ S.IsCongruentIsogeny Q O X R ∧ m ≤ orderAt (f 1) R) :
    O.valuation (taylorCoeff μ (f 1) S.P) ≤
      (∏ y ∈ s, O.valuation (modularLambda S.P - y)) ^ m := by
  have inv_mem : (1 / p : ℂ) ∈ O := O.mem_of_valuation_le_one _ <| by
    simp [O.valuation.map_natCast_eq_one_of_dvd S.dvd_badModulus unit]
  have integral : ⇑(f 1) ∈ modularFunctions S.badModulus O :=
    hf.mem_modularFunctions S.dvd_badModulus (S.jInvariant_conjugate_mem Q unit) inv_mem
  refine valuation_taylorCoeff_le S.two_dvd_badModulus (S.valuation_six_mul_badModulus unit)
    (S.jInvariant_mem unit) integral (zeros := fun y hy ↦ ?_) S.nonCM order_eq.ge
    (notMem := fun mem ↦ (zeros _ mem).1 rfl)
  obtain ⟨-, X, R, lam_eq, image, le⟩ := zeros y hy
  exact ⟨R, lam_eq, (S.nonCM_conjugate Q).of_isIsogeny image.isIsogeny, image.isCongruent, le⟩

theorem pow_mul_taylorCoeff_mem {s : ℂ} (hs : s ∈ O) (hP : s * jInvariant S.P ∈ O)
    (hQ : s * jInvariant Q ∈ O) (s_le : s * (↑S.badModulus)⁻¹ ∈ O) :
    s ^ (103682 * G.N + 3 * μ) * taylorCoeff μ (f 1) S.P ∈ O := by
  by_cases unit : O.valuation S.badModulus = 1
  ·
    exact mul_mem (pow_mem hs _) <| O.mem_of_valuation_le_one _ <| by
      simpa using S.valuation_taylorCoeff_le_prod Q hf order_eq unit (s := ∅) (m := 0)
  have le_m : O.valuation s ≤ O.valuation S.badModulus := by
    simpa [← O.valuation_le_one_iff, mul_inv_le_iff₀, zero_lt_iff, NeZero.ne] using s_le
  have pow_le : O.valuation s ^ μ ≤ O.valuation μ.factorial := by
    grw [le_m, O.valuation.pow_le_map_factorial unit]
  have level : s / p ∈ O := by
    simpa [Nat.cast_div_charZero S.dvd_badModulus, div_eq_mul_inv, mul_assoc, NeZero.ne] using
      mul_mem s_le (natCast_mem O (S.badModulus / p))
  obtain ⟨k, hk⟩ : ∃ k, 103680 * G.N = k := exists_eq'
  let c := s ^ k * s ^ G.N
  have derivative : s ^ (G.N + 2 * μ) * (c * invariantDeriv^[μ] (f 1) S.P) ∈ O :=
    pow_mul_iterate_invariantDeriv_mem (regularFunctions_le_weightZeroForms hf.mem)
      (by simpa only [c, mul_smul, hk] using hf.series_smul_mem_coeffSubring hs hQ level)
      hf.poleOrderLE hs hP level
  have factorial : s ^ μ / μ.factorial ∈ O :=
    O.mem_of_valuation_le_one _ (by simpa using div_le_one_of_le₀ pow_le zero_le)
  rw [show 103682 * G.N + 3 * μ = k + 2 * G.N + 3 * μ by omega]
  convert mul_mem derivative factorial using 1
  unfold taylorCoeff c
  ring

theorem isIntegral_taylorCoeff_and_height_le : IsIntegral ℚ (taylorCoeff μ (f 1) S.P) ∧
    absLogHeight₁ (taylorCoeff μ (f 1) S.P) ≤ 10 ^ 33 * (μ + G.N) * S.referenceHeight := by
  obtain ⟨σ, hσ⟩ := S.isConjugate Q
  have hP := S.isIntegral.isAlgebraic
  let y := ![jInvariant S.P, jInvariant Q, (↑S.badModulus)⁻¹, 1]
  let C := 10 ^ 30 * (μ + G.N)
  set ξ := taylorCoeff μ (f 1) S.P
  have hy : ∀ i, IsAlgebraic ℚ (y i) := by
    simpa [y, Fin.forall_fin_succ, hP, ← hσ, (isAlgebraic_natCast _).inv, isAlgebraic_one] using
      hP.algHom (σ : ℂ →+* ℂ).toRatAlgHom
  obtain ⟨algebraic, height_le⟩ :
      IsAlgebraic ℚ ξ ∧ absLogHeight₁ ξ ≤ C * absLogHeight y + C * (1 + log p) ^ 2 := by
    refine isAlgebraic_and_absLogHeight₁_le hy (i := 3) rfl
      (by positivity) (fun O s clears ↦ ?finite)
      fun ρ l le ↦ ?infinite
    case finite =>
      have hs : s ∈ O := by simpa [y] using clears 3
      rw [← pow_sub_mul_pow s (show 103682 * G.N + 3 * μ ≤ C by omega), mul_assoc]
      exact mul_mem (pow_mem hs _)
        (S.pow_mul_taylorCoeff_mem Q hf order_eq hs (clears 0) (clears 1) (clears 2))
    case infinite =>
      grw [hf.norm_conj_taylorCoeff_le S.nonCM order_eq ρ (le 1) (le 0), mul_add]
      norm_num [C]
  refine ⟨algebraic.isIntegral, ?_⟩
  have y_le : absLogHeight y ≤ 2 * absLogHeight₁ (jInvariant S.P) + log S.badModulus := by
    let x (i) : algebraicClosure ℚ ℂ := ⟨y i, (hy i).isIntegral⟩
    simpa [← absLogHeight_coe, ← absLogHeight₁_coe, x, y, Fin.sum_univ_four, ← hσ,
      absLogHeight₁_natCast, two_mul]
      using (absLogHeight_le_affineLogHeight x).trans (affineLogHeight_le_sum x)
  have size_le : absLogHeight y + (1 + log p) ^ 2 ≤ 1000 * S.referenceHeight := by
    rw [referenceHeight]
    linarith [show 0 ≤ (1 + log p) ^ 2 by positivity, log_natCast_nonneg S.badModulus,
      absLogHeight₁_nonneg (jInvariant S.P)]
  calc absLogHeight₁ ξ ≤ C * (1000 * S.referenceHeight) := by grw [height_le, ← mul_add, size_le]
    _ = _ := by
        simp [C]
        ring

end Leading

def isogenousValues (Q : S.conjugates) (V : Submodule (ZMod p) (MatMod p)) (d : ℕ)
    (O : ValuationSubring ℂ) : Set ℂ :=
  {y | y ≠ modularLambda S.P ∧ ∃ X R, modularLambda R = y ∧
    S.IsCongruentIsogeny Q O X R ∧ X.det ≤ d ∧ reduce p X ∈ V}

theorem exists_mem_lineTransporter (Q : S.conjugates) :
    ∃ v ≠ (0 : Fin 2 → GaloisField p 2), ∃ T : Finset _, T.card ≤ 12 ∧
      ∀ O X R, S.IsCongruentIsogeny Q O X R → ∃ w ∈ T, reduce p X ∈ lineTransporter p v w := by
  obtain ⟨u, hu, T, card_le, covers⟩ :=
    Dickson.exists_line_orbit_card_le (by grind [S.five_le]) S.not_ker_det_le
  obtain ⟨A, hA⟩ := exists_isGaloisMatrix (S.isConjugate Q).choose_spec p
  refine ⟨A • u, mt (det_eq_zero_of_smul_eq_zero hu) hA.isUnit_det.ne_zero, T, card_le,
    fun O X R image ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := image.exists_isGaloisMatrix
  have fixes : IsGaloisMatrix _ S.P S.P (reduce p X * A) :=
    hA.trans (by simpa only [mapMatrix_reduce] using hσ.of_dvd S.nonCM S.dvd_badModulus)
  simpa [lineTransporter, mul_smul] using covers _ ⟨(_, .mk'' _ fixes.isUnit_det), fixes, rfl⟩

section

variable {c k : ℕ} (hc : 0 < c) (hk : 0 < k) (le_p : (k * c) ^ 4 ≤ p)
include hc hk le_p

theorem hasCommonMultipleOfHeightLE_isogenousValues (Q : S.conjugates)
    {v w : Fin 2 → GaloisField p 2}
    (hv : v ≠ 0) {V} (le : V ≤ lineTransporter p v w) {W : ℕ} (hW : 1 ≤ W)
    (of_mem : S.IsIsogenousConjugate Q → reduce p (S.isogenyGenerator Q) ∈ V →
      (k * c) ^ 2 ≤ W ^ 2 * S.isogenyDegree Q)
    (of_le : S.IsIsogenousConjugate Q → p ≤ S.isogenyDegree Q →
      (k * c) ^ 6 ≤ W ^ 2 * S.isogenyDegree Q) :
    S.HasCommonMultipleOfHeightLE (S.isogenousValues Q V (c ^ 2)) (W / k) := by
  obtain ⟨ψ, hψ, contains, orthogonal, parallel⟩ :=
    exists_orthogonal hv le (reduce p (S.isogenyGenerator Q))
  have hn : 1 ≤ k * c := mul_pos hk hc
  obtain ⟨G⟩ := nonempty_heckeRelation hn le_p hψ
  obtain ⟨f, hf⟩ := G.exists_hasHeckeDivisor (S.nonCM_conjugate Q)
  obtain ⟨μ, order_eq, μ_le⟩ : ∃ μ : ℕ, orderAt (f 1) S.P = μ ∧ μ ≤ G.N / 50 * (18 * W : ℝ) :=
    hf.exists_orderAt_le_of_sum_isogenyWeight_le (by positivity) (S.generatesIsogenies Q)
      fun (linked : S.IsIsogenousConjugate Q) ↦
        sum_isogenyWeight_multiples_le hn le_p hψ hW linked.isogenyDegree_ne_zero.bot_lt
          linked.coe_isogenyDegree (of_mem linked ∘ orthogonal)
          (of_le linked ∘ linked.le_isogenyDegree ∘ parallel) _
  have pos : 0 < G.L * k := mul_pos (by grind [G.N_pos, G.N_eq]) hk
  obtain ⟨η, hη⟩ : ∃ η, η ^ (G.L * k) = taylorCoeff μ (f 1) S.P :=
    IsAlgClosed.exists_pow_nat_eq _ pos
  obtain ⟨algebraic, height_le⟩ := hη ▸ S.isIntegral_taylorCoeff_and_height_le Q hf order_eq
  have ne_zero : η ^ (G.L * k) ≠ 0 := by
    simp [hη, taylorCoeff_eq_zero_iff (f 1).mdifferentiable S.nonCM, order_eq]
  have order_le : (μ + G.N : ℝ) ≤ (G.L * k : ℕ) * (10 ^ 7 * (W / k)) := by
    grw [μ_le, G.N_eq, Nat.cast_mul G.L]
    field_simp
    norm_cast
    linarith [Nat.le_mul_of_pos_right G.L hW]
  have root_le : absLogHeight₁ η ≤ 10 ^ 40 * S.referenceHeight * (W / k) := by
    refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 pos)
    grw [← absLogHeight₁_pow, height_le, order_le]
    · exact le_of_eq (by ring)
    · exact S.referenceHeight_nonneg
  refine ⟨η, ne_zero_pow pos.ne' ne_zero, algebraic.of_pow pos, root_le,
    fun O unit s subset ↦ ?_⟩
  rw [← pow_le_pow_iff_left₀ zero_le zero_le pos.ne', ← map_pow, hη]
  refine S.valuation_taylorCoeff_le_prod Q hf order_eq unit fun y hy ↦ ?_
  obtain ⟨ne, X, R, lam_eq, image, det_le, mem⟩ := subset hy
  exact ⟨ne, X, R, lam_eq, image,
    hf.mul_le_orderAt image.isIsogeny (contains _ mem) (by grw [det_le]; simp [mul_pow])⟩

theorem hasCommonMultipleOfHeightLE_congruentValues {a : ℝ} (ha : 0 ≤ a)
    (special : ∀ Q, S.HasSmallIsogeny Q → ∀ v ≠ 0, ∀ w : Fin 2 → GaloisField p 2,
      S.HasCommonMultipleOfHeightLE (S.isogenousValues Q (lineTransporter p v w) (c ^ 2)) a) :
    S.HasCommonMultipleOfHeightLE (S.congruentValues · (c ^ 2))
      (12 * (Module.finrank ℚ S.lambdaField / k + S.smallIsogenyCount * a)) := by
  classical
  choose v hv T card_le covers using S.exists_mem_lineTransporter
  let cost (Q) : ℝ := if S.HasSmallIsogeny Q then a else 1 / k
  have each (Q w) :
      S.HasCommonMultipleOfHeightLE (S.isogenousValues Q (lineTransporter p (v Q) w) (c ^ 2))
        (cost Q) := by
    by_cases hQ : S.HasSmallIsogeny Q
    · simpa [cost, hQ] using special Q hQ _ (hv Q) w
    have large (linked : S.IsIsogenousConjugate Q) {i} (hi : i ≤ 6) :
        (k * c) ^ i ≤ 1 ^ 2 * S.isogenyDegree Q := by
      have ge : p ^ 3 ≤ S.isogenyDegree Q ^ 2 := le_of_not_ge fun small ↦ hQ ⟨linked, small⟩
      grw [← le_p, ← pow_mul, pow_mul _ 6 2, Nat.pow_le_pow_iff_left two_ne_zero] at ge
      simpa using (Nat.pow_le_pow_right (mul_pos hk hc) hi).trans ge
    simpa [cost, hQ] using S.hasCommonMultipleOfHeightLE_isogenousValues hc hk le_p Q
      (hv Q) le_rfl le_rfl
      (fun linked _ ↦ large linked (by norm_num)) fun linked _ ↦ large linked le_rfl
  refine .of_cover (fun i : Σ Q, T Q ↦ each i.1 i.2) ?cover ?total
  case cover =>
    rintro O - _ ⟨ne, Q, X, R, rfl, image, det_le⟩
    obtain ⟨w, hw, mem⟩ := covers Q O X R image
    exact ⟨⟨Q, w, hw⟩, ne, X, R, rfl, image, det_le, mem⟩
  case total =>
    calc _ = ∑ Q, (T Q).card * cost Q := by simp [Fintype.sum_sigma]
      _ ≤ ∑ Q, 12 * (1 / k + if S.HasSmallIsogeny Q then a else 0) := by
          unfold cost
          gcongr with Q
          · exact mod_cast card_le Q
          · split_ifs <;> simp
      _ = 12 * (S.conjugates.card / k + S.smallIsogenyCount * a : ℝ) := by
          simp [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite, smallIsogenyCount,
            div_eq_mul_inv]
      _ ≤ _ := by grw [S.card_conjugates_le S.map_legendreJ_lambda]

end

variable {S} in
open IntermediateField in
theorem HasCommonMultipleOfHeightLE.primeAverage_le {Y a}
    (multiple : S.HasCommonMultipleOfHeightLE Y a)
    {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {b : HeightOneSpectrum (𝓞 K) → ℝ}
    (finite : b.HasFiniteSupport) {κ : ℝ} (hκ : 0 ≤ κ)
    (b_le : ∀ w, b w ≤ κ * w.ord (w.residueChar : K))
    (divides : ∀ w (O : ValuationSubring ℂ),
      O.comap (algebraMap K ℂ) = (w.valuation K).valuationSubring → O.valuation S.badModulus = 1 →
      0 < b w → ∃ (c : K) (s : Finset ℂ), b w ≤ w.ord c ∧ ↑s ⊆ Y O ∧
        ∏ y ∈ s, O.valuation (modularLambda S.P - y) ≤ O.valuation (algebraMap K ℂ c)) :
    primeAverage b ≤ 10 ^ 40 * S.referenceHeight * a + κ * log S.badModulus := by
  obtain ⟨η, ne_zero, algebraic, height_le, η_le⟩ := multiple
  let L := K⟮η⟯
  have : FiniteDimensional K L := adjoin.finiteDimensional algebraic.tower_top
  have : NumberField L := .of_module_finite K L
  let x : L := AdjoinSimple.gen K η
  suffices excess_le :
      primeAverage (fun w ↦ b w - κ * w.ord (S.badModulus : K)) ≤ absLogHeight₁ x by
    rw [primeAverage_sub, primeAverage_const_mul, primeAverage_ord_natCast,
      ← absLogHeight₁_map L.val] at excess_le
    exact sub_le_iff_le_add.1 (excess_le.trans height_le)
  refine primeAverage_le_absLogHeight₁ (by fun_prop) fun Q pos ↦ ?_
  set v := Q.under (𝓞 K)
  have good : ¬v.residueChar ∣ S.badModulus := fun bad ↦ pos.not_ge <| sub_nonpos.2 <| by
    grw [b_le, v.ord_natCast_le_of_dvd (NeZero.ne _) bad]
  simp only [v.ord_natCast_of_not_dvd good, Int.cast_zero, mul_zero, sub_zero] at pos ⊢
  obtain ⟨O, hO⟩ := Q.exists_valuationSubring_comap_eq (algebraMap L ℂ)
  have below := congr(($hO).comap (algebraMap K L)).trans Q.comap_valuationSubring
  have unit := (valuation_natCast_eq_one_iff below).2 good
  obtain ⟨c, s, le_ord, subset, prod_le⟩ := divides v O below unit pos
  have le : O.valuation η ≤ O.valuation (algebraMap K ℂ c) := (η_le unit subset).trans prod_le
  have c_ne : algebraMap K L c ≠ 0 := by
    rintro zero
    simp [(map_eq_zero _).1 zero, ne_zero] at le
  have ord_le : Q.ord (algebraMap K L c) ≤ Q.ord x := by
    rw [Q.le_ord_iff (Subtype.coe_ne_coe.1 ne_zero), ← Q.valuation_eq_exp_neg_ord c_ne]
    exact (Q.valuation_le_iff_of_comap_eq hO).1 le
  calc Q.asIdeal.ramificationIdx (𝓞 K) * b v ≤ Q.ord (algebraMap K L c) := by
        grw [le_ord, Q.ord_algebraMap, Int.cast_mul, Int.cast_natCast]
    _ ≤ Q.ord x := mod_cast ord_le

end SmallImagePoint

end SerreUniformityTheory
