import Gln.AnabelianGeometry.PadicSection.Covers.SmoothModels.DegreeGauss

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Covers.Model.Degree
open IsLocalRing Polynomial Module Forms
open scoped IntermediateField

namespace Ramification

section Fields
variable {K F ι : Type} [Field K] [Field F] [Algebra K F] [Fintype ι]

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem card_le_finrank {t : F} [FiniteDimensional K⟮t⟯ F] (x : ι → F)
    (hx : ∀ q : ι → K[X], ∑ i, aeval t (q i) * x i = 0 → ∀ i, aeval t (q i) = 0) :
    Fintype.card ι ≤ finrank K⟮t⟯ F := by
  refine LinearIndependent.fintype_card_le_finrank (b := x)
    ((LinearIndependent.iff_fractionRing (Algebra.adjoin K {t}) K⟮t⟯).1 ?_)
  refine Fintype.linearIndependent_iff.2 fun c hc i => Subtype.ext ?_
  choose q hq using fun i => Algebra.adjoin_mem_exists_aeval K t (c i).2
  exact (hq i).symm.trans (hx q (by simp only [hq]; exact hc) i)

theorem eq_zero_of_sum_eq_zero (v : ValuationSubring F) {x : ι → F} (hx : ∑ i, x i = 0)
    (h : ∀ i j, x i ≠ 0 → x j ≠ 0 → v.valuation (x i) = v.valuation (x j) → i = j) (i : ι) :
    x i = 0 := by
  classical
  by_contra hi
  have : Nonempty ι := ⟨i⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun i => v.valuation (x i)
  have h0 := (v.valuation.pos_iff.2 hi).trans_le (hj i)
  have := v.valuation.map_sum_eq_of_lt (f := x) (Finset.mem_univ j) fun k hk =>
    (hj k).lt_of_ne fun e => by
      simp [h k j (v.valuation.pos_iff.1 (e ▸ h0)) (v.valuation.pos_iff.1 h0) e] at hk
  exact h0.ne' (by rw [← this, hx, map_zero])

theorem exists_absoluteValue {v : ValuationSubring F} {π : F} (h0 : 0 < v.valuation π)
    (h1 : v.valuation π < 1) (h : ∀ a ≠ 0, ∃ m : ℤ, v.valuation a = v.valuation π ^ m) {ρ : ℝ}
    (ρ0 : 0 < ρ) (ρ1 : ρ < 1) :
    ∃ abs : AbsoluteValue F ℝ, ∀ a (m : ℤ), v.valuation a = v.valuation π ^ m → abs a = ρ ^ m := by
  classical
  choose! ord hord using h
  obtain ⟨f, f0, hf⟩ : ∃ f : F → ℝ, f 0 = 0 ∧
      ∀ a (m : ℤ), v.valuation a = v.valuation π ^ m → f a = ρ ^ m := by
    refine ⟨fun a => if a = 0 then 0 else ρ ^ ord a, by simp, fun a m e => ?_⟩
    have ha := v.valuation.pos_iff.1 (e ▸ zpow_pos h0 m)
    simp [ha, zpow_right_injective₀ h0 h1.ne ((hord a ha).symm.trans e)]
  have pos (a) (ha : a ≠ 0) : 0 < f a := hf a _ (hord a ha) ▸ zpow_pos ρ0 _
  have nonneg (a) : 0 ≤ f a := (eq_or_ne a 0).elim (· ▸ f0.ge) fun ha => (pos a ha).le
  have mono {a b} (le : v.valuation a ≤ v.valuation b) : f a ≤ f b := by
    rcases eq_or_ne a 0 with rfl | ha
    · exact f0 ▸ nonneg b
    have hb := v.valuation.pos_iff.1 ((v.valuation.pos_iff.2 ha).trans_le le)
    rw [hord a ha, hord b hb, zpow_le_zpow_iff_right_of_lt_one₀ h0 h1] at le
    rwa [hf a _ (hord a ha), hf b _ (hord b hb), zpow_le_zpow_iff_right_of_lt_one₀ ρ0 ρ1]
  refine ⟨⟨⟨f, fun a b => ?_⟩, nonneg, fun a => ⟨not_imp_not.1 fun ha => (pos a ha).ne', (· ▸ f0)⟩,
    fun a b => ?_⟩, hf⟩
  · rcases eq_or_ne a 0 with rfl | ha
    · simp [f0]
    rcases eq_or_ne b 0 with rfl | hb
    · simp [f0]
    rw [hf a _ (hord a ha), hf b _ (hord b hb), ← zpow_add₀ ρ0.ne']
    exact hf _ _ (by rw [map_mul, hord a ha, hord b hb, zpow_add₀ h0.ne'])
  · rcases v.valuation.map_add' a b with le | le
    exacts [le_add_of_le_of_nonneg (mono le) (nonneg b), le_add_of_nonneg_of_le (nonneg a) (mono le)]

theorem eq_zero_of_sum_mul_algebraMap {p : ℕ} [Algebra (ZMod p) K] {x : F} (hx : Transcendental K x)
    {b : ι → K} (hb : LinearIndependent (ZMod p) b) {c : ι → F} (hc : ∀ i, c i ∈ Subring.closure {x})
    (h : ∑ i, c i * algebraMap K F (b i) = 0) (i : ι) : c i = 0 := by
  let φ : (ZMod p)[X] →+* F := (aeval x).toRingHom.comp (mapRingHom (algebraMap (ZMod p) K))
  choose P hP using fun i => (Subring.closure_le (t := φ.range)).2
    (Set.singleton_subset_iff.2 ⟨X, by simp [φ]⟩) (hc i)
  have := transcendental_iff.1 hx (∑ i, (P i).map (algebraMap (ZMod p) K) * C (b i))
    (by simpa [← hP, φ] using h)
  rw [← hP, show P i = 0 from Polynomial.ext fun n => Fintype.linearIndependent_iff.1 hb
    (fun i => (P i).coeff n) (by simpa [Algebra.smul_def] using congrArg (coeff · n) this) i, map_zero]

theorem finite_of_card_le {n : ℕ}
    (h : ∀ s : Finset F, LinearIndependent K (fun i : s => (i : F)) → s.card ≤ n) :
    FiniteDimensional K F :=
  rank_lt_aleph0_iff.1 ((rank_le h).trans_lt Cardinal.natCast_lt_aleph0)

theorem transcendental_primeClosure (p : ℕ) [Fact p.Prime] [CharP F p] {x : F}
    (hx : ¬ IsIntegral ℤ x) : Transcendental (primeClosure F) x := by
  have := Subfield.fintypeBot F p
  exact Transcendental.extendScalars (R := (⊥ : Subfield F)) (S := primeClosure F)
    fun h => hx (isIntegral_trans (A := (⊥ : Subfield F)) x h.isIntegral)

theorem finite_of_mul_card_le (p : ℕ) [Fact p.Prime] {κ R : Type} [Field κ] [Field R] [Algebra κ R]
    [CharP R p] {x : R} (hx : Transcendental κ x) {e n : ℕ} (he : e ≠ 0)
    (h : ∀ (ι : Type) [Fintype ι] (y : ι → R), (∀ c : ι → R, (∀ i, c i ∈ Subring.closure {x}) →
      ∑ i, c i * y i = 0 → ∀ i, c i = 0) → e * Fintype.card ι ≤ n) :
    FiniteDimensional κ⟮x⟯ R ∧ ∃ r, Nat.card κ = p ^ r ∧ e * r * finrank κ⟮x⟯ R ≤ n := by
  have := (algebraMap κ R).charP (algebraMap κ R).injective p
  let := ZMod.algebra κ p
  have key {I J : Type} [Fintype I] [Fintype J] {b : I → κ} {w : J → R}
      (hb : LinearIndependent (ZMod p) b) (hw : LinearIndependent κ⟮x⟯ w) :
      e * Fintype.card I * Fintype.card J ≤ n := by
    rw [mul_assoc, ← Fintype.card_prod]
    refine h _ (fun i => algebraMap κ R (b i.1) * w i.2) fun c hc h0 ⟨i, j⟩ => ?_
    simp only [Fintype.sum_prod_type_right, ← mul_assoc, ← Finset.sum_mul] at h0
    have hm (i) : c i ∈ κ⟮x⟯ := (Subring.closure_le (t := κ⟮x⟯.toSubring)).2
      (IntermediateField.subset_adjoin _ _) (hc i)
    exact eq_zero_of_sum_mul_algebraMap hx hb (fun i => hc (i, j)) (congrArg Subtype.val
      (Fintype.linearIndependent_iff.1 hw (fun j => ⟨∑ i, c (i, j) * algebraMap κ R (b i),
        sum_mem fun i _ => mul_mem (hm _) (IntermediateField.algebraMap_mem _ _)⟩) h0 j)) i
  have le (a : ℕ) := Nat.le_mul_of_pos_left a (Nat.pos_of_ne_zero he)
  have : FiniteDimensional (ZMod p) κ := finite_of_card_le (n := n) fun s hs => (le _).trans <| by
    simpa using key hs (w := fun _ : Unit => 1) (linearIndependent_unique_iff.2 one_ne_zero)
  have : FiniteDimensional κ⟮x⟯ R := finite_of_card_le (n := n) fun s hs => (le _).trans <| by
    simpa using key (b := fun _ : Unit => 1) (linearIndependent_unique_iff.2 one_ne_zero) hs
  refine ⟨this, finrank (ZMod p) κ, by rw [natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod], ?_⟩
  simpa using key (finBasis (ZMod p) κ).linearIndependent (finBasis κ⟮x⟯ R).linearIndependent

end Fields

variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra ℚ_[p] F] {v : ValuationSubring F}
  {t : v} (h : IsGauss p t.1 v) {ι : Type} [Fintype ι]

theorem valuation_eq_one {u : v} (hu : residue v u ≠ 0) : v.valuation u.1 = 1 :=
  (v.valuation_eq_one_iff u).1 ((residue_ne_zero_iff_isUnit u).1 hu)

variable (p v) in
theorem valuation_prime_pos : 0 < v.valuation (p : F) := by
  rw [v.valuation.pos_iff, ← map_natCast (algebraMap ℚ_[p] F), _root_.map_ne_zero]
  exact Nat.cast_ne_zero.2 hp.out.ne_zero

include h

theorem valuation_prime_lt_one : v.valuation (p : F) < 1 := by
  have := charP_residueField h
  exact (v.valuation_lt_one_iff (p : v)).1 ((residue_eq_zero_iff _).1 (by simp))

theorem valuation_algebraMap {c : ℚ_[p]} (hc : c ≠ 0) :
    v.valuation (algebraMap ℚ_[p] F c) = v.valuation (p : F) ^ c.valuation := by
  have key {a b : ℚ_[p]} (hb : b ≠ 0) (e : ‖a‖ = ‖b‖) :
      v.valuation (algebraMap _ F a) ≤ v.valuation (algebraMap _ F b) :=
    (v.valuation_le_iff _ _).2 ⟨⟨_, (h.padic (a / b)).2 (by simp [e, hb])⟩, by simp [hb]⟩
  have e : ‖c‖ = ‖(p : ℚ_[p]) ^ c.valuation‖ := by
    rw [Padic.norm_p_zpow, Padic.norm_eq_zpow_neg_valuation hc]
  simpa using (key (zpow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)) e).antisymm (key hc e.symm)

theorem exists_valuation_sum {x : ι → v}
    (hx : ∀ c : ι → ResidueField v, (∀ i, c i ∈ Subring.closure {residue v t}) →
      ∑ i, c i * residue v (x i) = 0 → ∀ i, c i = 0) {q : ι → ℚ_[p][X]} {i : ι}
    (hi : aeval t.1 (q i) ≠ 0) :
    ∃ m : ℤ, v.valuation (∑ i, aeval t.1 (q i) * x i) = v.valuation (p : F) ^ m := by
  choose c u hq hu0 hu using fun i => exists_aeval_eq_mul h (q i)
  have : Nonempty ι := ⟨i⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun i => ‖c i‖
  have hc : c j ≠ 0 := fun e => hi (by simp [hq, show c i = 0 by simpa [e] using hj i])
  let a (i) : ℤ_[p] := ⟨c i / c j, by rw [norm_div]; exact div_le_one_of_le₀ (hj i) (norm_nonneg _)⟩
  let b (i) : v := ⟨algebraMap ℚ_[p] F (a i), (h.padic _).2 (a i).2⟩
  have hb : b j = 1 := Subtype.ext (by simp [a, b, hc])
  have hsum : residue v (∑ i, b i * u i * x i) ≠ 0 := fun e => hu0 j <| by
    rw [← hx (fun i => residue v (b i * u i)) (fun i => ?_) (by simpa only [map_sum, map_mul] using e) j,
      hb, one_mul]
    rw [map_mul, residue_algebraMap h]
    exact mul_mem (natCast_mem _ _) (hu i)
  refine ⟨(c j).valuation, ?_⟩
  rw [← valuation_algebraMap h hc, ← mul_one (v.valuation (algebraMap _ F _)), ← valuation_eq_one hsum,
    ← map_mul, AddSubmonoidClass.coe_finsetSum, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [hq, ← mul_div_cancel₀ (c i) hc, map_mul, mul_assoc, mul_assoc, mul_assoc]
  rfl

variable [FiniteDimensional ℚ_[p]⟮t.1⟯ F]

theorem exists_valuation_pow {a : F} (ha : a ≠ 0) :
    ∃ m : ℤ, v.valuation a ^ (finrank ℚ_[p]⟮t.1⟯ F).factorial = v.valuation (p : F) ^ m := by
  have p0 := (valuation_prime_pos p v).ne'
  have a0 := (v.valuation.pos_iff.2 ha).ne'
  have value {q : ℚ_[p][X]} (hq : aeval t.1 q ≠ 0) :
      ∃ m : ℤ, v.valuation (aeval t.1 q) = v.valuation (p : F) ^ m := by
    obtain ⟨c, u, e, hu, -⟩ := exists_aeval_eq_mul h q
    rw [e, map_mul, valuation_eq_one hu, mul_one]
    exact ⟨_, valuation_algebraMap h fun h0 => hq (by simp [e, h0])⟩
  by_contra hne
  refine absurd (card_le_finrank (K := ℚ_[p]) (t := t.1)
    (fun i : Fin (finrank ℚ_[p]⟮t.1⟯ F + 1) => a ^ i.1) fun q hq i => ?_) (by simp)
  refine (mul_eq_zero_iff_right (pow_ne_zero _ ha)).1 (eq_zero_of_sum_eq_zero v hq ?_ i)
  refine fun i j hi hj e => Fin.ext (by_contra fun hij => hne ?_)
  obtain ⟨m, hm⟩ := value (left_ne_zero_of_mul hi)
  obtain ⟨n, hn⟩ := value (left_ne_zero_of_mul hj)
  obtain ⟨d, hd⟩ : (i - j : ℤ) ∣ (finrank ℚ_[p]⟮t.1⟯ F).factorial :=
    Int.dvd_natCast.2 (Nat.dvd_factorial (by omega) (by omega))
  refine ⟨(n - m) * d, ?_⟩
  rw [← zpow_natCast, hd, zpow_mul, zpow_mul, zpow_sub₀ a0, zpow_sub₀ p0]
  congr 1
  rw [div_eq_div_iff (zpow_ne_zero _ a0) (zpow_ne_zero _ p0), mul_comm]
  simpa only [map_mul, map_pow, hm, hn, zpow_natCast] using e

theorem exists_uniformizer : ∃ (π : F) (e : ℕ), e ≠ 0 ∧ 0 < v.valuation π ∧ v.valuation π < 1 ∧
    v.valuation π ^ e = v.valuation (p : F) ∧ ∀ a ≠ 0, ∃ m : ℤ, v.valuation a = v.valuation π ^ m := by
  have p0 := valuation_prime_pos p v
  have p1 := valuation_prime_lt_one h
  obtain ⟨N, hN, hpow⟩ : ∃ N ≠ 0, ∀ a ≠ 0, ∃ m : ℤ, v.valuation a ^ N = v.valuation (p : F) ^ m :=
    ⟨_, Nat.factorial_ne_zero _, fun _ => exists_valuation_pow h⟩
  let S : AddSubgroup ℤ :=
    { carrier := {m | ∃ a, v.valuation a ^ N = v.valuation (p : F) ^ m}
      zero_mem' := ⟨1, by simp⟩
      add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a * b, by rw [map_mul, mul_pow, ha, hb, zpow_add₀ p0.ne']⟩
      neg_mem' := fun ⟨a, ha⟩ => ⟨a⁻¹, by simp [ha]⟩ }
  obtain ⟨g, hg⟩ : ∃ g : ℕ, ∀ m, m ∈ S ↔ (g : ℤ) ∣ m := by
    obtain ⟨g, hg⟩ := Int.subgroup_cyclic S
    exact ⟨g.natAbs, fun m => by
      rw [hg, ← AddSubgroup.zmultiples_eq_closure, Int.mem_zmultiples_iff, Int.natAbs_dvd]⟩
  obtain ⟨π, hπ⟩ := (hg g).2 dvd_rfl
  obtain ⟨e, he⟩ := Int.natCast_dvd_natCast.1 ((hg N).1 ⟨p, (zpow_natCast _ _).symm⟩)
  have e0 : e ≠ 0 := right_ne_zero_of_mul (he ▸ hN)
  have inj {x y : v.ValueGroup} (e : x ^ N = y ^ N) : x = y := (pow_left_inj₀ zero_le zero_le hN).1 e
  have hπe : v.valuation π ^ e = v.valuation (p : F) :=
    inj (by rw [pow_right_comm, hπ, zpow_natCast, ← pow_mul, ← he])
  refine ⟨π, e, e0, zero_lt_iff.2 (ne_zero_pow e0 (hπe ▸ p0.ne')),
    (pow_lt_one_iff e0).1 (hπe ▸ p1), hπe, fun a ha => ?_⟩
  obtain ⟨m, hm⟩ := hpow a ha
  obtain ⟨m, rfl⟩ := (hg m).1 ⟨a, hm⟩
  exact ⟨m, inj (by rw [hm, zpow_mul, ← hπ, ← zpow_natCast, zpow_comm, zpow_natCast])⟩

variable {π : F} {e : ℕ} (h0 : 0 < v.valuation π) (h1 : v.valuation π < 1)
  (he : v.valuation π ^ e = v.valuation (p : F))
include h0 h1 he

theorem mul_card_le {y : ι → ResidueField v}
    (hy : ∀ c : ι → ResidueField v, (∀ i, c i ∈ Subring.closure {residue v t}) →
      ∑ i, c i * y i = 0 → ∀ i, c i = 0) : e * Fintype.card ι ≤ finrank ℚ_[p]⟮t.1⟯ F := by
  obtain ⟨x, rfl⟩ := (residue_surjective (R := v)).comp_left y
  refine le_trans (by simp) (card_le_finrank (fun i : Fin e × ι => x i.2 * π ^ i.1.1) fun q hq => ?_)
  simp only [Fintype.sum_prod_type, ← mul_assoc, ← Finset.sum_mul] at hq
  have value {j i} (hi : aeval t.1 (q (j, i)) ≠ 0) : ∃ m : ℤ,
      v.valuation ((∑ i, aeval t.1 (q (j, i)) * x i) * π ^ j.1) = v.valuation π ^ (e * m + j.1) := by
    refine (exists_valuation_sum h (x := x) hy (q := fun i => q (j, i)) hi).imp fun m hm => ?_
    rw [map_mul, hm, map_pow, zpow_add₀ h0.ne', zpow_mul, zpow_natCast, zpow_natCast, he]
  have zero := eq_zero_of_sum_eq_zero v hq fun j k hj hk hjk => by
    obtain ⟨_, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul hj)
    obtain ⟨_, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul hk)
    obtain ⟨m, hm⟩ := value (left_ne_zero_of_mul hj)
    obtain ⟨n, hn⟩ := value (left_ne_zero_of_mul hk)
    have := zpow_right_injective₀ h0 h1.ne (hm.symm.trans (hjk.trans hn))
    exact Fin.ext ((Nat.modEq_iff_dvd.2 ⟨m - n, by linarith⟩).eq_of_lt_of_lt j.2 k.2)
  refine fun ⟨j, i⟩ => by_contra fun hi => ?_
  obtain ⟨m, hm⟩ := value hi
  exact (zpow_pos h0 _).ne' (hm.symm.trans (v.valuation.zero_iff.2 (zero j)))

end Ramification

open Ramification in
theorem fundamental_inequality {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra ℚ_[p] F]
    {v : ValuationSubring F} {t : v} (h : IsGauss p t.1 v) [FiniteDimensional ℚ_[p]⟮t.1⟯ F] :
    FiniteDimensional (primeClosure (ResidueField v))⟮residue v t⟯ (ResidueField v) ∧
    ∃ (abs : AbsoluteValue F ℝ) (π : F) (e r : ℕ), (∀ a : ℚ_[p], abs (algebraMap _ F a) = ‖a‖) ∧
      (∀ a, a ∈ v ↔ abs a ≤ 1) ∧ abs π ^ e = (p : ℝ)⁻¹ ∧ (∀ a ≠ 0, ∃ m : ℤ, abs a = abs π ^ m) ∧
      Nat.card (primeClosure (ResidueField v)) = p ^ r ∧
      e * r * finrank (primeClosure (ResidueField v))⟮residue v t⟯ (ResidueField v) ≤
        finrank ℚ_[p]⟮t.1⟯ F := by
  have := charP_residueField h
  obtain ⟨π, e, e0, h0, h1, he, hπ⟩ := exists_uniformizer h
  obtain ⟨hfin, r, hr⟩ := finite_of_mul_card_le p
    (transcendental_primeClosure p (not_isIntegral_residue h)) e0 fun _ _ _ => mul_card_le h h0 h1 he
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.out.one_lt
  obtain ⟨ρ, ρ0, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ^ e = (p : ℝ)⁻¹ :=
    ⟨_, by positivity, Real.rpow_inv_natCast_pow (x := (p : ℝ)⁻¹) (by positivity) e0⟩
  have ρ1 : ρ < 1 := (pow_lt_one_iff_of_nonneg ρ0.le e0).1 (hρ ▸ inv_lt_one_of_one_lt₀ p1)
  obtain ⟨abs, habs⟩ := exists_absoluteValue h0 h1 hπ ρ0 ρ1
  obtain rfl : abs π = ρ := by simpa using habs π 1
  refine ⟨hfin, abs, π, e, r, fun a => ?_, fun a => ?_, hρ, fun a ha => (hπ a ha).imp (habs a), hr⟩
  · rcases eq_or_ne a 0 with rfl | ha
    · simp
    rw [habs _ (e * a.valuation) (by rw [valuation_algebraMap h ha, zpow_mul, zpow_natCast, he]),
      zpow_mul, zpow_natCast, hρ, Padic.norm_eq_zpow_neg_valuation ha, inv_zpow']
  · rcases eq_or_ne a 0 with rfl | ha
    · simp
    obtain ⟨m, hm⟩ := hπ a ha
    rw [← v.valuation_le_one_iff, habs a m hm, hm, zpow_le_one_iff_right_of_lt_one₀ h0 h1,
      zpow_le_one_iff_right_of_lt_one₀ ρ0 ρ1]

end MainClauses.AnabelianReciprocity.PadicSection.Covers.Model.Degree
