import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.FormalGeometry.GhostComponents.DegreeEstimates

open Filter Topology Matrix Fintype NumberField
noncomputable section
namespace TranscendenceDegreeOne.E
open PeriodBoundConeSystems Classical MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
open MumfordTateTateForms (slotwiseTensorAction)
open MvPowerSeries (coeff)
section
variable {m k : ℕ} {S S' : Type} [CommRing S] [CommRing S'] (A B : Matrix (Fin m) (Fin m) S) (v v' : (Fin k → Fin m) → S)
theorem slot_power_mul : slotwiseTensorAction (fun _ => A * B) v = slotwiseTensorAction (fun _ => A) (slotwiseTensorAction (fun _ => B) v) := by
  funext x
  simp only [slotwiseTensorAction, Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum, Finset.sum_mul, Finset.prod_mul_distrib, mul_assoc]
  exact Finset.sum_comm
theorem slot_power_one : slotwiseTensorAction (fun _ => (1 : Matrix (Fin m) (Fin m) S)) v = v := by
  funext x; simp [slotwiseTensorAction, one_apply, Fintype.prod_boole, ← funext_iff]
theorem slot_power_sub : slotwiseTensorAction (fun _ => A) (v - v') = slotwiseTensorAction (fun _ => A) v - slotwiseTensorAction (fun _ => A) v' := by funext x; simp [slotwiseTensorAction, mul_sub]
theorem slot_power_smul (c : S) : slotwiseTensorAction (fun _ => A) (c • v) = c • slotwiseTensorAction (fun _ => A) v := by funext x; simp [slotwiseTensorAction, Finset.mul_sum, mul_left_comm]
theorem tensorPower_smul_matrix (c : S) : slotwiseTensorAction (fun _ => c • A) v = c ^ k • slotwiseTensorAction (fun _ => A) v := by
  funext x; simp [slotwiseTensorAction, Finset.mul_sum, Finset.prod_mul_distrib, mul_assoc]
theorem map_slot_power (f : S →+* S') (x) : f (slotwiseTensorAction (fun _ => A) v x) = slotwiseTensorAction (fun _ => A.map f) (fun t => f (v t)) x := by simp [slotwiseTensorAction]
theorem slot_power_mem {R : Subring S} (U : Submodule R S) (a : ∀ i j, A i j ∈ R) (h : ∀ t, v t ∈ U) (x) : slotwiseTensorAction (fun _ => A) v x ∈ U :=
  sum_mem fun b _ => U.smul_mem ⟨∏ s, A (x s) (b s), prod_mem fun _ _ => a _ _⟩ (h b)
section
variable {T : Type} [SetLike T (S × S)] [SubsemiringClass T (S × S)] {U : T} {a b a' b' : S}
theorem pair_mul_mem (h : (a, b) ∈ U) (k : (a', b') ∈ U) : (a * a', b * b') ∈ U := mul_mem h k
theorem pair_add_mem (h : (a, b) ∈ U) (k : (a', b') ∈ U) : (a + a', b + b') ∈ U := add_mem h k
theorem pair_pow_mem₃ (h : (a, b) ∈ U) (i : ℕ) : (a ^ i, b ^ i) ∈ U := pow_mem h i
theorem pair_prod_mem {J : Type} (s : Finset J) {a b : J → S} (h : ∀ i, (a i, b i) ∈ U) : (∏ i ∈ s, a i, ∏ i ∈ s, b i) ∈ U := by
  rw [prod_mk_prod]; exact prod_mem fun i _ => h i
theorem pair_sum_mem {J : Type} (s : Finset J) {a b : J → S} (h : ∀ i, (a i, b i) ∈ U) : (∑ i ∈ s, a i, ∑ i ∈ s, b i) ∈ U := by
  rw [prod_mk_sum]; exact sum_mem fun i _ => h i
theorem pair_intCast_mem {U : Subring (S × S)} (c : ℤ) : ((c : S), (c : S)) ∈ U := intCast_mem U c
theorem det_pair_mem_subring {U : Subring (S × S)} {A A' : Matrix (Fin m) (Fin m) S} (h : ∀ i j, (A i j, A' i j) ∈ U) : (A.det, A'.det) ∈ U := by
  rw [det_apply', det_apply']
  exact pair_sum_mem _ fun σ => pair_mul_mem (pair_intCast_mem _) (pair_prod_mem _ fun i => h _ _)
theorem aeval_pair_mem_subring [Algebra ℤ S] {U : Subring (S × S)} {σ : Type} {a b : σ → S} (h : ∀ i, (a i, b i) ∈ U) (P : MvPolynomial σ ℤ) : (P.aeval a, P.aeval b) ∈ U := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using pair_intCast_mem c
  | add _ _ u v => simpa using pair_add_mem u v
  | mul_X _ i u => simpa using pair_mul_mem u (h i)
end
def prd (φ : ℕ → Matrix (Fin m) (Fin m) S) : ℕ → Matrix (Fin m) (Fin m) S
  | 0 => 1
  | r + 1 => prd φ r * φ r
theorem matrix_product_map (f : S →+* S') (φ : ℕ → Matrix (Fin m) (Fin m) S) : ∀ r, (prd φ r).map f = prd (fun i => (φ i).map f) r
  | 0 => Matrix.map_one _ f.map_zero f.map_one
  | r + 1 => by rw [prd, Matrix.map_mul, matrix_product_map f φ r, prd]
theorem frobenius_exists_add_pow_prime_pow_eq_add_mul (p r : ℕ) [h : Fact p.Prime] (x y : S) : ∃ c, (x + y) ^ p ^ r = x ^ p ^ r + y ^ p ^ r + p * c := by
  obtain ⟨c, e⟩ := exists_add_pow_prime_pow_eq h.out x y r
  exact ⟨_, by rw [e]; try simp only [mul_assoc]; try rfl⟩
theorem frobenius_exists_mem_subring_add_pow_prime_pow_eq (p r : ℕ) [Fact p.Prime] {R : Subring S} {x y : S} (a : x ∈ R) (b : y ∈ R) : ∃ c ∈ R, (x + y) ^ p ^ r = x ^ p ^ r + y ^ p ^ r + p * c := by
  obtain ⟨c, e⟩ := frobenius_exists_add_pow_prime_pow_eq_add_mul p r (⟨x, a⟩ : R) ⟨y, b⟩
  exact ⟨c, c.2, by simpa only [map_add, map_pow, map_mul, map_natCast, Subring.coe_subtype] using congrArg R.subtype e⟩
theorem exists_mem_subring_add_pow_eq_combination (M t : ℕ) {R : Subring S} {x y : S} (a : x ∈ R) (b : y ∈ R) : ∃ s ∈ R, ∃ s' ∈ R, s * x ^ M + s' * y ^ t = (x + y) ^ (M + t) := by
  obtain ⟨s, s', z⟩ := Ideal.mem_span_pair.1 (Ideal.add_pow_mem_of_pow_mem_of_le (Ideal.span {(⟨x, a⟩ : R) ^ M, ⟨y, b⟩ ^ t}) (a := ⟨x, a⟩) (b := ⟨y, b⟩) (k := M + t)
    (Ideal.subset_span (.inl rfl)) (Ideal.subset_span (.inr rfl)) (Nat.le_succ _))
  exact ⟨s, s.2, s', s'.2, by simpa only [map_add, map_pow, map_mul, Subring.coe_subtype] using congrArg R.subtype z⟩
variable {d : ℕ → AddSubgroup S} (F : MumfordTateTateForms.AW.Fil d)
include F
theorem pow_mem_filtration {x s} (h : x ∈ d s) : ∀ i, x ^ i ∈ d (s * i)
  | 0 => by simpa using F.2.1
  | i + 1 => by rw [pow_succ]; exact F.2.2 _ _ _ (pow_mem_filtration h i) _ h
theorem eval2_mem_filtration_totalDegree {σ : Type} (κ : S' →+* S) (a : ∀ c, κ c ∈ d 0) {x : σ → S} {s} (h : ∀ i, x i ∈ d s) (P : MvPolynomial σ S') : P.eval₂ κ x ∈ d (s * P.totalDegree) := by
  rw [MvPolynomial.eval₂_eq]
  refine sum_mem fun μ l => F.1 (Nat.mul_le_mul_left s (MvPolynomial.le_totalDegree l)) ?_
  rw [← zero_add (s * _), Finsupp.sum, Finset.mul_sum]
  refine F.2.2 _ _ _ (a _) _ ?_
  induction μ.support using Finset.induction_on with
  | empty => exact F.2.1
  | insert i A b c => rw [Finset.prod_insert b, Finset.sum_insert b]; exact F.2.2 _ _ _ (pow_mem_filtration F (h i) _) _ c
theorem matrix_product_mem_filtration {C q : ℕ} (l : 2 ≤ q) {φ : ℕ → Matrix (Fin m) (Fin m) S} {u : ℕ → S} (h : ∀ i, u i ∈ d (C * q ^ (i + 1)) ∧ ∀ a b, φ i a b ∈ d (C * q ^ (i + 1))) :
    ∀ r, ∏ i ∈ Finset.range r, u i ∈ d (2 * C * q ^ r) ∧ ∀ a b, prd φ r a b ∈ d (2 * C * q ^ r)
  | 0 => ⟨F.1 (Nat.zero_le _) F.2.1, fun a b => by rw [prd, one_apply]; split_ifs; exacts [F.1 (Nat.zero_le _) F.2.1, zero_mem _]⟩
  | r + 1 => by
    have e : 2 * C * q ^ r + C * q ^ (r + 1) ≤ 2 * C * q ^ (r + 1) := by rw [pow_succ]; nlinarith [Nat.mul_le_mul_left (C * q ^ r) l]
    have i := matrix_product_mem_filtration l h r
    exact ⟨by rw [Finset.prod_range_succ]; exact F.1 e (F.2.2 _ _ _ i.1 _ (h r).1), fun a b => by rw [prd, mul_apply]; exact sum_mem fun c _ => F.1 e (F.2.2 _ _ _ (i.2 _ _) _ ((h r).2 _ _))⟩
end
variable {p n m k : ℕ} [Fact p.Prime] {x y : Fin n → ℂ_[p]} {F : PS n ℂ_[p]} {ρ B ε : ℝ}
theorem norm_mul_le_of_norm_le_one₃ {a b : ℂ_[p]} (h : ‖a‖ ≤ 1) (k : ‖b‖ ≤ ε) : ‖a * b‖ ≤ ε := by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) h).trans k
theorem norm_pow_le_one_padicComplex₂ {a : ℂ_[p]} (h : ‖a‖ ≤ 1) (i : ℕ) : ‖a ^ i‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h
theorem inv_cast_prime_lt_one : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ one_lt_cast_prime_real₂
def Clo (p : ℕ) [Fact p.Prime] (ε : NNReal) : Subring (ℂ_[p] × ℂ_[p]) where
  carrier := {z | ‖z.1‖ ≤ 1 ∧ ‖z.2‖ ≤ 1 ∧ ‖z.1 - z.2‖ ≤ ε}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' a := by simpa [neg_add_eq_sub, norm_sub_rev] using a
  add_mem' a b := ⟨gg_add a.1 b.1, gg_add a.2.1 b.2.1, by rw [Prod.fst_add, Prod.snd_add, add_sub_add_comm]; exact gg_add a.2.2 b.2.2⟩
  mul_mem' {z w} a b := ⟨norm_mul_le_of_norm_le_one₃ a.1 b.1, norm_mul_le_of_norm_le_one₃ a.2.1 b.2.1, by
    rw [show (z * w).1 - (z * w).2 = z.1 * (w.1 - w.2) + w.2 * (z.1 - z.2) by simp; ring]; exact gg_add (norm_mul_le_of_norm_le_one₃ a.1 b.2.2) (norm_mul_le_of_norm_le_one₃ b.2.1 a.2.2)⟩
theorem mem_close_pairs_iff {ε} {a b : ℂ_[p]} : (a, b) ∈ Clo p ε ↔ ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ ‖a - b‖ ≤ ε := Iff.rfl
theorem self_mem_close_pairs {ε} {a : ℂ_[p]} (h : ‖a‖ ≤ 1) : (a, a) ∈ Clo p ε := ⟨h, h, by simp⟩
section
variable {A A' : Matrix (Fin m) (Fin m) ℂ_[p]} {v : (Fin k → Fin m) → ℂ_[p]}
theorem norm_slot_power_le (B0 : 0 ≤ B) (a : ∀ i j, ‖A i j‖ ≤ 1) (h : ∀ t, ‖v t‖ ≤ B) (t) : ‖slotwiseTensorAction (fun _ => A) v t‖ ≤ B :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg B0 fun b _ => norm_mul_le_of_norm_le_one₃ (mem_close_pairs_iff.1 (pair_prod_mem _ fun _ => self_mem_close_pairs (ε := 0) (a _ _))).1 (h b)
theorem norm_tensorPower_sub_le_of_close {ε} (B0 : 0 ≤ B) (a : ∀ i j, (A i j, A' i j) ∈ Clo p ε) (h : ∀ t, ‖v t‖ ≤ B) (t) : ‖slotwiseTensorAction (fun _ => A) v t - slotwiseTensorAction (fun _ => A') v t‖ ≤ ε * B := by
  rw [slotwiseTensorAction, slotwiseTensorAction, ← Finset.sum_sub_distrib]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun b _ => by
    rw [← sub_mul, norm_mul]; exact mul_le_mul (mem_close_pairs_iff.1 (pair_prod_mem _ fun _ => a _ _)).2.2 (h b) (norm_nonneg _) ε.2
end
theorem close_steps_compose {ε : NNReal} (B0 : 0 ≤ B) {φ φ' : ℕ → Matrix (Fin m) (Fin m) ℂ_[p]} {d d' : ℕ → ℂ_[p]} {v : ℕ → (Fin k → Fin m) → ℂ_[p]} {c : ℂ_[p]} (c1 : ‖c‖ ≤ 1)
    (a : ∀ i, (∀ s t, (φ' i s t, φ i s t) ∈ Clo p ε) ∧ (d i, d' i) ∈ Clo p ε ∧ d i ≠ 0 ∧ (∀ t, ‖v i t‖ ≤ B) ∧
      ∀ t, ‖(slotwiseTensorAction (fun _ => (d i)⁻¹ • φ i) (v (i + 1)) - c • v i) t‖ ≤ ε * B) : ∀ r, (∀ s t, ‖prd φ' r s t‖ ≤ 1) ∧
    ∀ t, ‖(slotwiseTensorAction (fun _ => prd φ' r) (v r) - (c ^ r * (∏ i ∈ Finset.range r, d' i) ^ k) • v 0) t‖ ≤ ε * B
  | 0 => ⟨fun s t => by rw [prd, one_apply]; split_ifs <;> simp, fun t => by simp [prd, slot_power_one]; positivity⟩
  | r + 1 => by
    obtain ⟨u, w⟩ := close_steps_compose B0 c1 a r
    obtain ⟨a1, a2, a3, a4, a5⟩ := a r
    have q := mem_close_pairs_iff.1 (pair_pow_mem₃ a2 k)
    have e : ∀ t, ‖(slotwiseTensorAction (fun _ => φ' r) (v (r + 1)) - (c * d' r ^ k) • v r) t‖ ≤ ε * B := fun t => by
      have := gg_add (gg_add (norm_tensorPower_sub_le_of_close B0 a1 (a (r + 1)).2.2.2.1 t) (norm_mul_le_of_norm_le_one₃ q.1 (a5 t))) (norm_mul_le_of_norm_le_one₃ c1 (show ‖(d r ^ k - d' r ^ k) * v r t‖ ≤ ε * B by
        rw [norm_mul]; exact mul_le_mul q.2.2 (a4 t) (norm_nonneg _) ε.2))
      convert this using 2
      simp only [tensorPower_smul_matrix, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, inv_pow]
      field_simp; ring
    refine ⟨fun s t => by rw [prd, mul_apply]; exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg one_pos.le fun b _ => norm_mul_le_of_norm_le_one₃ (u _ _) (mem_close_pairs_iff.1 (a1 _ _)).1, fun t => ?_⟩
    convert gg_add (norm_slot_power_le (by positivity) u e t) (norm_mul_le_of_norm_le_one₃ (norm_mul_le_of_norm_le_one₃ c1 q.2.1) (w t)) using 2
    simp only [prd, slot_power_mul, slot_power_sub, slot_power_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.prod_range_succ]
    ring
theorem le_norm_det_matrix_product {ε : NNReal} {φ φ' : ℕ → Matrix (Fin m) (Fin m) ℂ_[p]} (e : (ε : ℝ) < (p : ℝ)⁻¹ ^ m) (a : ∀ i, (∀ s t, (φ' i s t, φ i s t) ∈ Clo p ε) ∧
    ∃ ψ : Matrix (Fin m) (Fin m) ℂ_[p], (∀ s t, ‖ψ s t‖ ≤ 1) ∧ ψ * φ i = (p : ℂ_[p]) • 1) : ∀ r, ((p : ℝ)⁻¹ ^ m) ^ r ≤ ‖(prd φ' r).det‖
  | 0 => by simp [prd]
  | r + 1 => by
    obtain ⟨a1, ψ, a2, a3⟩ := a r
    have b := congrArg (fun t => ‖det t‖) a3
    simp only [det_mul, det_smul, det_one, mul_one, norm_pow, norm_prime_padicComplex₂₁, Fintype.card_fin] at b
    have c := b.ge.trans (norm_mul_le_of_norm_le_one₃ (mem_close_pairs_iff.1 (det_pair_mem_subring fun s t => self_mem_close_pairs (ε := 0) (a2 s t))).1 le_rfl)
    rw [prd, det_mul, norm_mul, pow_succ]
    refine mul_le_mul (le_norm_det_matrix_product e a r) (le_of_not_gt fun l => ?_) (by positivity) (norm_nonneg _)
    have := padicComplex_norm_sub_le (le_max_left ‖(φ' r).det‖ ε) ((mem_close_pairs_iff.1 (det_pair_mem_subring a1)).2.2.trans (le_max_right _ _))
    rw [sub_sub_cancel] at this
    exact (c.trans this).not_gt (max_lt l e)
def Frb (p r : ℕ) [Fact p.Prime] : Subsemiring (ℂ_[p] × ℂ_[p]) where
  carrier := {z | ‖z.1‖ ≤ 1 ∧ (z.1 ^ p ^ r, z.2) ∈ Clo p (p : NNReal)⁻¹}
  zero_mem' := ⟨by simp, by rw [Prod.fst_zero, zero_pow (pow_pos (Fact.out : p.Prime).pos r).ne']; exact self_mem_close_pairs (by simp)⟩
  one_mem' := ⟨by simp, by rw [Prod.fst_one, one_pow]; exact self_mem_close_pairs (by simp)⟩
  mul_mem' a b := ⟨norm_mul_le_of_norm_le_one₃ a.1 b.1, by rw [Prod.fst_mul, mul_pow]; exact pair_mul_mem a.2 b.2⟩
  add_mem' {z w} a b := ⟨gg_add a.1 b.1, by
    obtain ⟨c, hc, e⟩ := frobenius_exists_mem_subring_add_pow_prime_pow_eq p r (R := AnalyticFunctionsDef1 p) a.1 b.1
    have l : ‖(p : ℂ_[p]) * c‖ ≤ (p : ℝ)⁻¹ := by rw [mul_comm]; exact norm_mul_le_of_norm_le_one₃ hc norm_prime_padicComplex₂₁.le
    simpa [e] using pair_add_mem (pair_add_mem a.2 b.2) (show (p * c, 0) ∈ Clo p (p : NNReal)⁻¹ from ⟨l.trans inv_cast_prime_lt_one.le, by simp, by simpa using l⟩)⟩
variable {r : ℕ}
theorem mem_frobeniusPairs_iff {a b : ℂ_[p]} : (a, b) ∈ Frb p r ↔ ‖a‖ ≤ 1 ∧ ‖a ^ p ^ r‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ ‖a ^ p ^ r - b‖ ≤ (p : ℝ)⁻¹ := Iff.rfl
theorem norm_pow_prime_pow_le {a : ℂ_[p]} (h : ‖a‖ ≤ 1) : ‖a ^ p ^ r‖ ≤ ‖a‖ := by rw [norm_pow]; exact pow_le_of_le_one (norm_nonneg _) h (pow_pos (Fact.out : p.Prime).pos r).ne'
theorem mem_frobeniusPairs_of_norm_le_inv {a b : ℂ_[p]} (h : ‖a‖ ≤ (p : ℝ)⁻¹) (k : ‖b‖ ≤ (p : ℝ)⁻¹) : (a, b) ∈ Frb p r :=
  have l := h.trans inv_cast_prime_lt_one.le; mem_frobeniusPairs_iff.2 ⟨l, norm_pow_le_one_padicComplex₂ l _, k.trans inv_cast_prime_lt_one.le, padicComplex_norm_sub_le ((norm_pow_prime_pow_le l).trans h) k⟩
theorem add_pow_sub_mem_frobeniusPairs {a y : ℂ_[p]} (h : ‖a‖ ≤ 1) (k : (y, y) ∈ Frb p r) : (a, (y + a) ^ p ^ r - y) ∈ Frb p r := by
  have b := (mem_frobeniusPairs_iff.1 (pair_add_mem k (mem_frobeniusPairs_iff.2 ⟨h, norm_pow_le_one_padicComplex₂ h _, norm_pow_le_one_padicComplex₂ h (p ^ r), by simp⟩))).2
  refine mem_frobeniusPairs_iff.2 ⟨h, norm_pow_le_one_padicComplex₂ h _, padicComplex_norm_sub_le b.1 (mem_frobeniusPairs_iff.1 k).1, le_of_eq_of_le ?_ b.2.2⟩
  rw [norm_sub_rev]; congr 1; ring
theorem norm_le_of_mem_frobenius_pairs {a b : ℂ_[p]} (h : (a, b) ∈ Frb p r) (l : ‖a‖ ≤ ρ) (l' : (p : ℝ)⁻¹ ≤ ρ) : ‖b‖ ≤ ρ := by
  simpa using padicComplex_norm_sub_le ((norm_pow_prime_pow_le (r := r) (mem_frobeniusPairs_iff.1 h).1).trans l) ((mem_frobeniusPairs_iff.1 h).2.2.2.trans l')
theorem norm_lt_one_of_mem_frobeniusPairs {a b : ℂ_[p]} (h : (a, b) ∈ Frb p r) (l : ‖a‖ < 1) : ‖b‖ < 1 := (norm_le_of_mem_frobenius_pairs h (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt l inv_cast_prime_lt_one)
theorem seriesSum_mem_frobeniusPairs {x' : Fin n → ℂ_[p]} (hx : ∀ i, ‖x i‖ < 1) (h : ∀ i, (x i, x' i) ∈ Frb p r) (c : ∀ β, (coeff β F, coeff β F) ∈ Frb p r) : (sm x F, sm x' F) ∈ Frb p r := by
  have g := integralSeries_le_polyGrowthRing (mem_intS.2 fun β => (mem_frobeniusPairs_iff.1 (c β)).1)
  have e : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (one_pos.trans one_lt_cast_prime_real₂)
  obtain ⟨D, a, b⟩ := ((eventually_norm_seriesSum_sub_truncation_le g (norm_nonneg x) (pi_norm_lt_one_of_forall hx) e).and (eventually_norm_seriesSum_sub_truncation_le g (norm_nonneg x') (pi_norm_lt_one_of_forall fun i => norm_lt_one_of_mem_frobeniusPairs (h i) (hx i)) e)).exists
  have : ((ct D F).eval x, (ct D F).eval x') ∈ Frb p r := by
    rw [ct, map_sum, map_sum]
    refine pair_sum_mem _ fun γ => ?_
    rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, Finsupp.prod, Finsupp.prod]
    exact pair_mul_mem (c γ) (pair_prod_mem _ fun i => pair_pow_mem₃ (h i) _)
  simpa using pair_add_mem (mem_frobeniusPairs_of_norm_le_inv (a x (norm_le_pi_norm x)) (b x' (norm_le_pi_norm x'))) this
def eta (y : Fin n → ℂ_[p]) (r : ℕ) (i : Fin n) : PS n ℂ_[p] := (.C (y i) + .X i) ^ p ^ r - .C (y i)
theorem eta_int (h : ∀ i, ‖y i‖ ≤ 1) (i) : eta y r i ∈ IntS p n := sub_mem (pow_mem (add_mem (C_mem_integralSeries (h i)) (X_mem_integralSeries₂ i)) _) (C_mem_integralSeries (h i))
theorem series_sum_eta_eq_add_pow_sub (hx : ∀ i, ‖x i‖ < 1) (i) : sm x (eta y r i) = (y i + x i) ^ p ^ r - y i := by
  have := (aeval_mem_polyGrowthRing_and_seriesSum hx (fun i => integralSeries_le_polyGrowthRing (X_mem_integralSeries₂ i)) ((.C (y i) + .X i) ^ p ^ r - .C (y i))).2
  simp only [map_sub, map_pow, map_add, MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.eval_C, MvPolynomial.eval_X, seriesSum_X] at this
  exact this
theorem eta_pow (h : ∀ i, (y i, y i) ∈ Frb p r) (i) (M t : ℕ) {u} (hu : u ∈ IntS p n) (β : Fin n →₀ ℕ) (l : β i < p ^ r * M) :
    ‖coeff β (u * eta y r i ^ (M + t))‖ ≤ ((p : ℝ) ^ t)⁻¹ := by
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨c, hc, e⟩ := frobenius_exists_mem_subring_add_pow_prime_pow_eq p r (C_mem_integralSeries (mem_frobeniusPairs_iff.1 (h i)).1) (X_mem_integralSeries₂ i)
  have hb := add_mem (C_mem_integralSeries (n := n) (c := (y i ^ p ^ r - y i) / (p : ℂ_[p])) (by
    rw [norm_div, norm_prime_padicComplex₂₁]; exact div_le_one_of_le₀ (mem_frobeniusPairs_iff.1 (h i)).2.2.2 (by positivity))) hc
  have e : eta y r i = .X i ^ p ^ r + p * (.C ((y i ^ p ^ r - y i) / (p : ℂ_[p])) + c) := by
    rw [eta, e, mul_add, ← map_natCast MvPowerSeries.C, ← map_mul, mul_div_cancel₀ _ p0, map_sub, map_pow]; ring
  generalize MvPowerSeries.C ((y i ^ p ^ r - y i) / (p : ℂ_[p])) + c = b at hb e
  obtain ⟨s, -, s', hs, z⟩ := exists_mem_subring_add_pow_eq_combination M t (pow_mem (X_mem_integralSeries₂ i) (p ^ r)) (mul_mem (natCast_mem _ p) hb)
  have z : u * eta y r i ^ (M + t) = .X i ^ (p ^ r * M) * (u * s) + .C ((p : ℂ_[p]) ^ t) * (u * (s' * b ^ t)) := by
    rw [e, ← z, map_pow, map_natCast]; ring
  rw [z, map_add, MvPowerSeries.X_pow_dvd_iff.1 (dvd_mul_right _ _) β l, zero_add, MvPowerSeries.coeff_C_mul, mul_comm]
  exact norm_mul_le_of_norm_le_one₃ (mul_mem hu (mul_mem hs (pow_mem hb t)) β) (by rw [norm_pow, norm_prime_padicComplex₂₁, inv_pow])
theorem eta_box {A w M M' : ℕ} (h : ∀ i, (y i, y i) ∈ Frb p r) (a : 4 ^ A ≤ p) (b : n + 2 ≤ p) (c : M' + (4 * A + 2 * w + 2) ≤ M) (e : M ≤ p) (U : MvPolynomial (Fin n) ℂ_[p])
    (z : ∀ γ : Fin n →₀ ℕ, (∀ i, γ i < M) → U.coeff γ = 0) (s : ∀ γ : Fin n →₀ ℕ, ‖U.coeff γ‖ ≤ (γ.degree + 2) ^ A) (β : Fin n →₀ ℕ) (l : ∀ i, β i < p ^ r * M') :
    ‖coeff β (U.aeval (eta y r))‖ ≤ ((p : ℝ) ^ w)⁻¹ := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun γ m => ?_
  obtain ⟨i₀, h₀⟩ := not_forall.1 (mt (z γ) (MvPolynomial.mem_support_iff.1 m))
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ γ ⟨i₀, Finset.mem_univ _⟩
  have := hi i₀ (Finset.mem_univ _)
  obtain ⟨t, ht⟩ : ∃ t, γ i = M' + t := ⟨γ i - M', by omega⟩
  have f : γ.degree ≤ n * γ i := by simpa [Finsupp.degree_eq_sum] using Finset.sum_le_card_nsmul _ _ _ hi
  have v : ((γ.degree : ℝ) + 2) ^ A * p ^ w ≤ p ^ t := by exact_mod_cast add_two_pow_mul_pow_le_pow (w := w) a b (by omega) (show γ i ≤ p + t by omega) f
  have q := one_lt_cast_prime_real₂ (p := p)
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), ht, show algebraMap ℂ_[p] (PS n ℂ_[p]) _ = .C _ from rfl, MvPowerSeries.coeff_C_mul, norm_mul]
  refine (mul_le_mul (s γ) (eta_pow h i M' t (prod_mem fun j _ => pow_mem (eta_int (fun i => (mem_frobeniusPairs_iff.1 (h i)).1) j) _) β (l i)) (norm_nonneg _) (by positivity)).trans ?_
  rwa [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]

end TranscendenceDegreeOne.E
