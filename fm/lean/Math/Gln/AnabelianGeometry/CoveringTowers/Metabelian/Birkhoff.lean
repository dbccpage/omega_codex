import Gln.AnabelianGeometry.CoveringTowers.Algebra.PowerSeries
import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Charts
import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Vanishing

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Metabelian.Bundle

open MvPowerSeries

theorem exists_factorization {ι κ R : Type} [CommRing R] [Fintype κ] [DecidableEq κ] (E : Subring R)
    (S : Fin 3 → Set R) (h0 : ∀ k, 0 ∈ S k) (hS : ∀ k, S k ⊆ E)
    (hE : ∀ z ∈ E, ∃ f : Fin 3 → R, (∀ k, f k ∈ S k) ∧ z = f 0 + f 1 + f 2)
    {θ : Matrix κ κ (MvPowerSeries ι R)} (hθ : θ ∈ withCoeffsIn E) (h1 : Vanishes 1 θ) :
    ∃ P : Fin 3 → Matrix κ κ (MvPowerSeries ι R), (∀ k, Vanishes 1 (P k)) ∧
      (∀ k a b d, coeff d (P k a b) ∈ S k) ∧ (1 + θ) * (1 - P 0) = (1 + P 1) * (1 + P 2) := by
  classical
  have (z : R) : ∃ f : Fin 3 → R, (∀ k, f k ∈ S k) ∧ (z ∈ E → z = f 0 + f 1 + f 2) := by
    by_cases hz : z ∈ E
    · exact (hE z hz).imp fun _ h => ⟨h.1, fun _ => h.2⟩
    · exact ⟨0, h0, fun h => (hz h).elim⟩
  choose π hπ hsum using this
  obtain ⟨P, hP⟩ : ∃ P : Matrix κ κ (MvPowerSeries ι R) → Fin 3 → Matrix κ κ (MvPowerSeries ι R),
      ∀ M k a b d, coeff d (P M k a b) = if d = 0 then 0 else π (coeff d (M a b)) k :=
    ⟨fun M k a b d => if d = 0 then 0 else π (coeff d (M a b)) k, fun _ _ _ _ _ => rfl⟩
  have P1 (M k) : Vanishes 1 (P M k) := fun a b => mem_orderIdeal_one.2 (by simpa using hP M k a b 0)
  have PS (M k a b d) : coeff d (P M k a b) ∈ S k := by
    rw [hP]; split_ifs; exacts [h0 k, hπ _ k]
  have PE (M k) : P M k ∈ withCoeffsIn E := fun a b d => hS k (PS M k a b d)
  obtain ⟨M, hM⟩ := exists_fixedPoint (fun M => θ - θ * P M 0 - P M 1 * P M 2) fun j M N h => by
    have e (k) : Vanishes j (P M k - P N k) := vanishes_sub_iff.2 fun a b d hd => by
      rw [hP, hP, vanishes_sub_iff.1 h a b d hd]
    exact (((h1.mul' (e 0)).add ((e 1).mul (P1 M 2))).add ((P1 N 1).mul' (e 2))).neg.of_eq
      (by noncomm_ring)
  have ME : M ∈ withCoeffsIn E :=
    hM ▸ sub_mem (sub_mem hθ (mul_mem hθ (PE M 0))) (mul_mem (PE M 1) (PE M 2))
  have M1 : Vanishes 1 M := ((h1.sub (h1.mul_right _)).sub ((P1 M 1).mul_right _)).of_eq hM.symm
  have e : M = P M 0 + P M 1 + P M 2 := by
    ext a b d
    simp only [Matrix.add_apply, map_add, hP]
    split_ifs with hd
    · simpa [hd] using mem_orderIdeal_one.1 (M1 a b)
    · exact hsum _ (ME a b d)
  exact ⟨P M, P1 M, PS M, by linear_combination (norm := noncomm_ring) hM.trans e⟩

variable {p n : ℕ} [Fact p.Prime]

theorem algebraMap_monomial_ne_zero (i j : ℕ) :
    algebraMap (Plane p) (PlaneField p) (X 0 ^ i * X 1 ^ j) ≠ 0 := by
  rw [map_mul, map_pow, map_pow]
  exact mul_ne_zero (pow_ne_zero _ (algebraMap_X_ne_zero 0)) (pow_ne_zero _ (algebraMap_X_ne_zero 1))

theorem smul_mem_away {f : Plane p} (c : ℤ_[p]) {z : PlaneField p} (h : z ∈ away f) : c • z ∈ away f :=
  ((away f).restrictScalars ℤ_[p]).smul_mem h c

theorem smul_eq_algebraMap_mul (c : ℤ_[p]) (z : PlaneField p) :
    c • z = algebraMap (Plane p) _ (C c) * z := by
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℤ_[p] (Plane p)]; rfl

theorem extend_negation_smul (c : ℤ_[p]) (z : PlaneField p) :
    extend (negation p) (c • z) = c • extend (negation p) z := by
  have : negation p (C c) = C c := by
    ext d
    rw [negation_apply, coeff_rescale, coeff_C]
    split_ifs with h <;> simp [h]
  simp [smul_eq_algebraMap_mul, this]

theorem extend_negation_monomial (i j : ℕ) :
    extend (negation p) (algebraMap (Plane p) _ (X 0 ^ (i + 1) * X 1 ^ (j + 1)))⁻¹ =
      ((-1) ^ (i + j) * algebraMap (Plane p) _ (X 0 ^ (i + 1) * X 1 ^ (j + 1)))⁻¹ := by
  simp only [map_inv₀, map_mul, map_pow, extend_algebraMap, negation_X, map_neg, inv_inj]
  ring

def evenAway (f : Plane p) : Subring (PlaneField p) :=
  (away f).toSubring ⊓ (extend (negation p)).eqLocus (.id _)

theorem mem_evenAway {f : Plane p} {z : PlaneField p} :
    z ∈ evenAway f ↔ z ∈ away f ∧ extend (negation p) z = z := Iff.rfl

theorem mem_evenAway_of_mem_polar {z : PlaneField p} (h : z ∈ polar p) : z ∈ evenAway (X 0 * X 1) := by
  induction h using Submodule.span_induction with
  | mem z h =>
    obtain ⟨i, j, h, rfl⟩ := h
    refine mem_evenAway.2 ⟨?_, by rw [extend_negation_monomial, h.neg_one_pow, one_mul]⟩
    simp only [map_mul, map_pow, mul_inv, ← inv_pow]
    exact mul_mem (pow_mem (away_mono (dvd_mul_right _ _) (inv_mem_away _)) _)
      (pow_mem (away_mono (dvd_mul_left _ _) (inv_mem_away _)) _)
  | zero => exact zero_mem _
  | add _ _ _ _ h h' => exact add_mem h h'
  | smul c z _ h =>
    rw [mem_evenAway] at h ⊢
    exact ⟨smul_mem_away c h.1, by rw [extend_negation_smul, h.2]⟩

theorem exists_eq_add_polar (hp : p ≠ 2) {z : PlaneField p} (hz : z ∈ evenAway (X 0 * X 1)) :
    ∃ a ∈ evenAway (X 0), ∃ b ∈ evenAway (X 1), ∃ c ∈ polar p, z = a + b + c := by
  let S : AddSubgroup (PlaneField p) :=
    (evenAway (X 0)).toAddSubgroup ⊔ (evenAway (X 1)).toAddSubgroup ⊔ (polar p).toAddSubgroup
  let t : PlaneField p →+ PlaneField p := .id _ + (extend (negation p)).toAddMonoidHom
  have ht (z) : t z = z + extend (negation p) z := rfl
  have x0 := algebraMap_X_ne_zero (p := p) 0
  have x1 := algebraMap_X_ne_zero (p := p) 1
  have chart (k : Fin 2) (i : ℕ) (f : Plane p) :
      t (algebraMap _ _ f * (algebraMap (Plane p) _ (X k ^ i))⁻¹) ∈ evenAway (X k) := by
    have h := mul_mem ((away (X k)).algebraMap_mem f) (pow_mem (inv_mem_away (X k)) i)
    rw [inv_pow, ← map_pow] at h
    exact mem_evenAway.2 ⟨add_mem h (away_mono (by simp) (extend_mem_away (negation p) h)),
      by rw [ht, map_add, extend_negation_extend_negation, add_comm]⟩
  have key (i j : ℕ) (f : Plane p) :
      t (algebraMap _ _ f * (algebraMap (Plane p) _ (X 0 ^ i * X 1 ^ j))⁻¹) ∈ S := by
    induction i generalizing j f with
    | zero =>
      rw [pow_zero, one_mul]
      exact AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_right (chart 1 j f))
    | succ i hi =>
    induction j generalizing f with
    | zero =>
      rw [pow_zero, mul_one]
      exact AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_left (chart 0 _ f))
    | succ j hj =>
    obtain ⟨g, hg⟩ := Ideal.mem_span_range_iff_exists_fun.1
      (show f - C (constantCoeff f) ∈ Ideal.span (Set.range X) by
        rw [RegularLocal.span_X_eq_ker_constantCoeff]; simp)
    rw [Fin.sum_univ_two, eq_sub_iff_add_eq] at hg
    generalize constantCoeff f = c at hg
    have : t (c • (algebraMap (Plane p) _ (X 0 ^ (i + 1) * X 1 ^ (j + 1)))⁻¹) ∈ polar p := by
      rw [ht, extend_negation_smul, extend_negation_monomial, ← smul_add]
      refine Submodule.smul_mem _ _ ?_
      rcases Nat.even_or_odd (i + j) with h | h
      · rw [h.neg_one_pow, one_mul]
        refine add_mem ?_ ?_ <;> exact Submodule.subset_span ⟨i, j, h, rfl⟩
      · rw [h.neg_one_pow, neg_one_mul, inv_neg, add_neg_cancel]
        exact zero_mem _
    have := S.add_mem (S.add_mem (hi (j + 1) (g 0)) (hj (g 1))) (AddSubgroup.mem_sup_right this)
    rw [← map_add, ← map_add] at this
    convert this using 2
    simp only [← hg, smul_eq_algebraMap_mul, map_add, map_mul, map_pow]
    field_simp
    ring
  obtain ⟨c, hc⟩ := (isUnit_two hp).exists_right_inv
  obtain ⟨hz, he⟩ := mem_evenAway.1 hz
  obtain ⟨k, f, hf⟩ := smul_mem_away c hz
  have h := key k k f
  rw [← hf, mul_pow, mul_comm _ (c • z), mul_inv_cancel_right₀ (by simp [x0, x1]), ht,
    extend_negation_smul, he, ← add_smul, ← two_mul, hc, one_smul] at h
  obtain ⟨y, hy, c, hc, rfl⟩ := AddSubgroup.mem_sup.1 h
  obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.1 hy
  exact ⟨a, ha, b, hb, c, hc, rfl⟩

theorem IsGauge.vanishes_sub_one {f : Plane p} {Θ : Matrix (Index n) (Index n) (Ambient p n)}
    (h : IsGauge f 1 Θ) : Vanishes 1 (Θ - 1) := by
  rw [vanishes_one_iff, Matrix.map_sub _ (map_sub _), h.const,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _), sub_self]

theorem exists_isPolar (hp : p ≠ 2) {Θ : Matrix (Index n) (Index n) (Ambient p n)}
    (h : IsGauge (X 0 * X 1) 1 Θ) (he : Θ.map (map (extend (negation p))) = Θ) :
    ∃ (Θ' : Matrix (Index n) (Index n) (Ambient p n)) (g : Fin 2 → Matrix (Index n) (Index n) (Ambient p n)),
      IsGauge (X 0 * X 1) 1 Θ' ∧ IsPolar Θ' ∧ (∀ k, IsGauge (X k) 1 (g k)) ∧ Θ * g 0 = g 1 * Θ' := by
  have hΘ : Θ ∈ withCoeffsIn (evenAway (X 0 * X 1)) := fun a b d =>
    mem_evenAway.2 ⟨h.mem a b d, congrArg (fun M => coeff d (M a b)) he⟩
  obtain ⟨P, P1, PS, e⟩ := exists_factorization (evenAway (p := p) (X 0 * X 1))
    ![evenAway (p := p) (X 0), evenAway (p := p) (X 1), polar p] (fun k => by fin_cases k <;> simp)
    (fun k z hz => by
      fin_cases k
      exacts [⟨away_mono (dvd_mul_right _ _) hz.1, hz.2⟩, ⟨away_mono (dvd_mul_left _ _) hz.1, hz.2⟩,
        mem_evenAway_of_mem_polar hz])
    (fun z hz => by
      obtain ⟨a, ha, b, hb, c, hc, e⟩ := exists_eq_add_polar hp hz
      exact ⟨![a, b, c], fun k => by fin_cases k; exacts [ha, hb, hc], e⟩)
    (sub_mem hΘ (one_mem _)) h.vanishes_sub_one
  have gauge {f : Plane p} {M : Matrix (Index n) (Index n) (Ambient p n)} (h1 : Vanishes 1 M)
      (hM : M ∈ withCoeffsIn (evenAway f)) : IsGauge f 1 (1 + M) :=
    ⟨fun a b d => (Subring.add_mem _ (one_mem _) hM a b d).1, by
      rw [Matrix.map_add _ (map_add _), vanishes_one_iff.1 h1, Matrix.map_one _ (map_zero _) (map_one _),
        Matrix.map_one _ (map_zero _) (map_one _), add_zero]⟩
  refine ⟨1 + P 2, ![1 + -P 0, 1 + P 1], gauge (P1 2) fun a b d => mem_evenAway_of_mem_polar (PS 2 a b d),
    fun a b d hd => ?_, Fin.forall_fin_two.2 ⟨gauge (P1 0).neg (Subring.neg_mem _ (PS 0)),
      gauge (P1 1) (PS 1)⟩, by simpa [sub_eq_add_neg] using e⟩
  simpa [Matrix.one_apply, apply_ite (coeff d), coeff_one, hd] using PS 2 a b d

end MainClauses.AnabelianReciprocity.Tower.Metabelian.Bundle
