import Mathlib

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Roots
open Polynomial Finset

variable {d e p : ℕ} {B B' x y : ℤ} {F F₀ H : ℤ[X]}

structure Bounded (d : ℕ) (B : ℤ) (F : ℤ[X]) : Prop where
  degree : F.natDegree ≤ d
  coeff (k) : |F.coeff k| ≤ B

def homog (d : ℕ) (F : ℤ[X]) (x y : ℤ) : ℤ := ∑ k ∈ range (d + 1), F.coeff k * y ^ k * x ^ (d - k)

theorem Bounded.nonneg (h : Bounded d B F) : 0 ≤ B := (abs_nonneg _).trans (h.coeff 0)

theorem Bounded.mono (h : Bounded d B F) (le : B ≤ B') : Bounded d B' F := ⟨h.1, fun k => (h.2 k).trans le⟩

theorem Bounded.one_le (h : Bounded d B F) (ne : F ≠ 0) : 1 ≤ B :=
  (Int.one_le_abs (leadingCoeff_ne_zero.2 ne)).trans (h.coeff _)

theorem siegel (n : ℕ) (N x y : ℕ → ℤ) (ne : ∏ j ∈ range n, N j ≠ 0) (lt : |∏ j ∈ range n, N j| < |B| ^ (d + 1)) :
    ∃ F, F ≠ 0 ∧ Bounded d |B| F ∧ ∀ j < n, N j ∣ homog d F (x j) (y j) := by
  have (j : Fin n) : NeZero (N j).natAbs := ⟨by simpa using prod_ne_zero_iff.1 ne j (by simp)⟩
  let F (v : Fin (d + 1) → Fin B.natAbs) : ℤ[X] := ofFn (d + 1) fun k => (v k : ℤ)
  have bound (v k) : 0 ≤ (F v).coeff k ∧ (F v).coeff k ≤ |B| := by
    rcases lt_or_ge k (d + 1) with h | h
    · rw [ofFn_coeff_eq_val_of_lt _ h, Int.abs_eq_natAbs]; omega
    · rw [ofFn_coeff_eq_zero_of_ge _ h]; simp
  have degree (v) : (F v).natDegree ≤ d := Nat.lt_succ_iff.1 (ofFn_natDegree_lt (by omega) _)
  obtain ⟨v, w, ne, h⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun v (j : Fin n) => (homog d (F v) (x j) (y j) : ZMod (N j).natAbs)) (by
      simp only [Fintype.card_pi, ZMod.card, prod_const, card_univ, Fintype.card_fin]
      zify; rwa [abs_prod, prod_range] at lt)
  refine ⟨F w - F v, sub_ne_zero.2 fun k => ne (funext fun i => ?_),
    ⟨(natDegree_sub_le ..).trans (max_le (degree _) (degree _)), fun k => ?_⟩, fun j hj => ?_⟩
  · have := congrFun (injective_ofFn _ k) i
    exact Fin.ext (by simpa using this.symm)
  · have := bound v k; have := bound w k
    rw [coeff_sub, abs_le]; omega
  · have := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (congrFun h ⟨j, hj⟩)
    simpa [homog, sub_mul] using this

theorem Bounded.of_dvd (h : Bounded d B F₀) (ne : F₀ ≠ 0) (dvd : F ∣ F₀) : Bounded d (4 ^ d * B) F := by
  have le := (natDegree_le_of_dvd dvd ne).trans h.degree
  obtain ⟨G, e⟩ := dvd
  refine ⟨le, fun k => ?_⟩
  have pos : (0 : ℝ) ≤ B := mod_cast h.nonneg
  have h₁ := norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure k (F.map (Int.castRingHom ℂ)) _
    (one_le_mahlerMeasure_of_ne_zero (right_ne_zero_of_mul (e ▸ ne)))
  have h₂ : (F₀.map (Int.castRingHom ℂ)).mahlerMeasure ≤ 2 ^ d * B := by
    refine (mahlerMeasure_le_sum_norm_coeff _).trans ?_
    rw [sum_over_range' _ (by simp) (d + 1) (Nat.lt_succ_of_le (natDegree_map_le.trans h.degree))]
    refine (sum_le_card_nsmul _ _ (B : ℝ) fun k _ => by simpa using (mod_cast h.coeff k : |(F₀.coeff k : ℝ)| ≤ B)).trans ?_
    rw [card_range, nsmul_eq_mul]; gcongr; exact mod_cast Nat.lt_two_pow_self
  have h₃ : ((F.map (Int.castRingHom ℂ)).natDegree.choose k : ℝ) ≤ 2 ^ d :=
    mod_cast (Nat.choose_le_two_pow ..).trans (Nat.pow_le_pow_right two_pos (natDegree_map_le.trans le))
  rw [← Polynomial.map_mul, ← e] at h₁
  have := h₁.trans (mul_le_mul h₃ h₂ (mahlerMeasure_nonneg _) (by positivity))
  rw [← mul_assoc, ← mul_pow] at this
  norm_num at this
  exact mod_cast this

theorem Bounded.derivative (h : Bounded d B F) : Bounded d (2 ^ d * B) (derivative F) := by
  have := h.nonneg; have := h.degree
  refine ⟨(natDegree_derivative_le F).trans (by omega), fun k => ?_⟩
  rw [coeff_derivative, abs_mul, mul_comm]
  rcases le_or_gt (k + 1) d with le | lt
  · exact mul_le_mul (mod_cast le.trans Nat.lt_two_pow_self.le) (h.coeff _) (abs_nonneg _) (by positivity)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), abs_zero, mul_zero]; positivity

theorem exists_resultant (irr : Irreducible F) (pos : 0 < F.natDegree) (nd : ¬F ∣ H) (hF : Bounded d B F) (hH : Bounded d B H) :
    ∃ D : ℤ, D ≠ 0 ∧ |D| ≤ (4 ^ d * B) ^ (2 * d) ∧ ∀ (p : ℕ) (z : ZMod p), aeval z F = 0 → aeval z H = 0 → ↑p ∣ D := by
  have one := hF.one_le irr.ne_zero
  refine ⟨F.resultant H, fun h => ?_, ?_, fun p z h k => ?_⟩
  · have prim := irr.isPrimitive pos.ne'
    refine resultant_ne_zero (F.map (Int.castRingHom ℚ)) (H.map (Int.castRingHom ℚ))
      (((IsPrimitive.Int.irreducible_iff_irreducible_map_cast prim).1 irr).coprime_iff_not_dvd.2 fun k => nd ?_) ?_
    · exact prim.dvd_of_fraction_map_dvd_fraction_map (K := ℚ) k
    · rw [resultant_map_map, natDegree_map_eq_of_injective (RingHom.injective_int _),
        natDegree_map_eq_of_injective (RingHom.injective_int _), h, map_zero]
  · refine (Matrix.det_le (abv := .abs) (x := B) fun i j => ?_).trans ?_
    · induction j using Fin.addCases <;> simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;>
        split_ifs <;> simp [hF.coeff, hH.coeff, hF.nonneg]
    · have le : F.natDegree + H.natDegree ≤ 2 * d := by have := hF.degree; have := hH.degree; omega
      have : (F.natDegree + H.natDegree).factorial ≤ (4 ^ d) ^ (2 * d) :=
        (Nat.factorial_le le).trans <| (Nat.factorial_le_pow _).trans <|
          Nat.pow_le_pow_left (Nat.lt_two_pow_self.le.trans_eq (pow_mul ..)) _
      rw [Fintype.card_fin, nsmul_eq_mul, mul_pow]
      exact mul_le_mul (mod_cast this) (pow_le_pow_right₀ one le) (by positivity) (by positivity)
  · obtain ⟨a, b, -, -, e⟩ := exists_mul_add_mul_eq_C_resultant F H le_rfl le_rfl (.inl pos.ne')
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 (by simpa [h, k] using (congrArg (aeval z) e).symm)

structure Simple (F : ℤ[X]) (p : ℕ) : Prop where
  lead : ¬↑p ∣ F.leadingCoeff
  root {z : ZMod p} : aeval z F = 0 → aeval z (derivative F) ≠ 0

section
open PadicInt
variable [Fact p.Prime]

theorem toZMod_eq_zero {t : ℤ_[p]} : toZMod t = 0 ↔ ‖t‖ < 1 := by
  rw [← RingHom.mem_ker, ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]

theorem norm_eq_one {t : ℤ_[p]} (h : toZMod t ≠ 0) : ‖t‖ = 1 := t.norm_le_one.eq_of_not_lt (toZMod_eq_zero.not.1 h)

theorem toZMod_aeval (t : ℤ_[p]) : toZMod (aeval t F) = aeval (toZMod t) F := (aeval_algHom_apply toZMod.toIntAlgHom t F).symm

theorem norm_aeval (t : ℤ_[p]) : ‖aeval (t : ℚ_[p]) F‖ = ‖aeval t F‖ :=
  congrArg norm (aeval_algHom_apply Coe.ringHom.toIntAlgHom t F)

theorem exists_root {s : ℚ_[p]} (lead : ¬↑p ∣ F.leadingCoeff) (h : ‖aeval s F‖ < 1) :
    ∃ t : ℤ_[p], ↑t = s ∧ aeval (toZMod t) F = 0 := by
  suffices le : ‖s‖ ≤ 1 by
    obtain ⟨t, rfl⟩ : ∃ t : ℤ_[p], ↑t = s := ⟨⟨s, le⟩, rfl⟩
    exact ⟨t, rfl, by rwa [← toZMod_aeval, toZMod_eq_zero, ← norm_aeval]⟩
  by_contra! lt
  have one : 1 ≤ ‖s‖ ^ F.natDegree := one_le_pow₀ lt.le
  have top : ‖F.coeff F.natDegree • s ^ F.natDegree‖ = ‖s‖ ^ F.natDegree := by
    simp [(Padic.norm_int_le_one _).eq_of_not_lt (Padic.norm_intCast_lt_one_iff.not.2 lead)]
  have rest : ‖∑ k ∈ range F.natDegree, F.coeff k • s ^ k‖ < ‖s‖ ^ F.natDegree := by
    refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k m => ?_).trans_lt
      (div_lt_self (by linarith) lt)
    rw [le_div_iff₀ (by linarith), zsmul_eq_mul, norm_mul, norm_pow, mul_assoc, ← pow_succ]
    exact (mul_le_of_le_one_left (by positivity) (Padic.norm_int_le_one _)).trans (pow_le_pow_right₀ lt.le (mem_range.1 m))
  rw [aeval_eq_sum_range, sum_range_succ, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (top ▸ rest.ne), top] at h
  exact (max_lt_iff.1 h).2.not_ge one

theorem gcd_dvd_of_norm_le {M N : ℤ} (k : ℕ) (h : ‖(N : ℚ_[p])‖ ≤ ‖(M : ℚ_[p])‖) : ↑(M.gcd (p ^ k)) ∣ N := by
  obtain ⟨j, -, e⟩ := (Nat.dvd_prime_pow Fact.out).1 (mod_cast M.gcd_dvd_right (p ^ k) : M.gcd (p ^ k) ∣ p ^ k)
  have := M.gcd_dvd_left (p ^ k)
  rw [e, Nat.cast_pow, ← Padic.norm_int_le_pow_iff_dvd] at this ⊢
  exact h.trans this

theorem cast_homog (le : F.natDegree ≤ d) (ne : x ≠ 0) : (homog d F x y : ℚ_[p]) = x ^ d * aeval (y / x : ℚ_[p]) F := by
  rw [homog, aeval_eq_sum_range' (Nat.lt_succ_of_le le), Finset.mul_sum]
  push_cast
  refine sum_congr rfl fun k m => ?_
  rw [pow_sub₀ _ (Int.cast_ne_zero.2 ne) (mem_range_succ_iff.1 m), div_pow, zsmul_eq_mul]; ring

theorem Simple.card_le (h : Simple F p) (le : (F ^ e).natDegree ≤ d) (pos : 0 < F.natDegree) {G : Type} (y : G → ℤ) (k : ℕ)
    (ne : x ≠ 0) (near : ∀ γ, ¬↑((homog d (F ^ e) x (y γ)).gcd (p ^ k)) ∣ x ^ d)
    (far : ∀ γ γ', γ ≠ γ' → ¬↑((homog d (F ^ e) x (y γ)).gcd (p ^ k)) ∣ (x * (y γ - y γ')) ^ d) :
    Nat.card G ≤ Nat.card {z : ZMod p // aeval z F = 0} := by
  have key {y D : ℤ} (h : ¬↑((homog d (F ^ e) x y).gcd (p ^ k)) ∣ (x * D) ^ d) :
      ‖aeval (y / x : ℚ_[p]) F‖ < ‖(D : ℚ_[p])‖ := not_le.1 fun k => h <| gcd_dvd_of_norm_le _ <| by
    simp only [cast_homog le ne, Int.cast_pow, Int.cast_mul, mul_pow, norm_mul, norm_pow, map_pow]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) k e)) (by positivity)
    exact pow_le_pow_of_le_one (norm_nonneg _) (Padic.norm_int_le_one _) (by rw [natDegree_pow] at le; nlinarith)
  choose t ht root using fun γ => exists_root h.lead (by simpa using key (y := y γ) (D := 1) (by simpa using near γ))
  refine Nat.card_le_card_of_injective (fun γ => ⟨_, root γ⟩) fun γ γ' same => by_contra fun diff => ?_
  obtain ⟨c, eq⟩ := binomExpansion (F.map (algebraMap ℤ ℤ_[p])) (t γ') (t γ - t γ')
  simp only [derivative_map, eval_map_algebraMap, add_sub_cancel] at eq
  have unit := norm_eq_one (t := aeval (t γ') (derivative F) + c * (t γ - t γ'))
    (by simpa [toZMod_aeval, Subtype.mk.inj same] using h.root (root γ'))
  have h₁ := key (far γ γ' diff)
  have h₂ := key (far γ' γ (Ne.symm diff))
  rw [← ht, norm_aeval, Int.cast_sub] at h₁ h₂
  rw [norm_sub_rev] at h₂
  refine ((IsUltrametricDist.norm_add_le_max _ (-aeval (t γ') F)).trans_lt (max_lt h₁ (by rwa [norm_neg]))).not_ge ?_
  rw [show aeval (t γ) F + -aeval (t γ') F = (aeval (t γ') (derivative F) + c * (t γ - t γ')) * (t γ - t γ') by rw [eq]; ring,
    norm_mul, unit, one_mul, norm_def, PadicInt.coe_sub, ht, ht, ← sub_div, norm_div]
  exact le_div_self (norm_nonneg _) (by simpa) (Padic.norm_int_le_one _)

end

theorem Bounded.exists_power (h : Bounded d B F₀) (ne : F₀ ≠ 0) (irr : Irreducible F) (pos : 0 < F.natDegree) (dvd : F ∣ F₀) :
    ∃ (e : ℕ) (H : ℤ[X]) (D : ℤ), F₀ = F ^ e * H ∧ D ≠ 0 ∧ |D| ≤ (32 ^ d * B) ^ (4 * d) ∧
      ∀ (p : ℕ) (z : ZMod p), ¬↑p ∣ D → aeval z F = 0 → aeval z (Polynomial.derivative F) ≠ 0 ∧ aeval z H ≠ 0 := by
  obtain ⟨e, H, nd, eq⟩ := WfDvdMonoid.max_power_factor ne irr
  have hF := h.of_dvd ne dvd
  have le : 4 ^ d * B ≤ 2 ^ d * (4 ^ d * B) := le_mul_of_one_le_left hF.nonneg (one_le_pow₀ one_le_two)
  obtain ⟨D, h₁, h₂, h₃⟩ := exists_resultant irr pos nd (hF.mono le) ((h.of_dvd ne (Dvd.intro_left _ eq.symm)).mono le)
  obtain ⟨D', k₁, k₂, k₃⟩ := exists_resultant irr pos
    (fun k => pos.ne' (derivative_eq_zero.1 (dvd_derivative_iff.1 k))) (hF.mono le) hF.derivative
  refine ⟨e, H, D * D', eq, mul_ne_zero h₁ k₁, ?_, fun p z nd k =>
    ⟨fun l => nd ((k₃ p z k l).mul_left _), fun l => nd ((h₃ p z k l).mul_right _)⟩⟩
  refine (abs_mul ..).trans_le ((mul_le_mul h₂ k₂ (abs_nonneg _) ((abs_nonneg _).trans h₂)).trans_eq ?_)
  rw [← pow_add, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, ← add_mul]; rfl

theorem Bounded.exists_factors (h : Bounded d B F₀) (ne : F₀ ≠ 0) (pos : 0 < d) :
    ∃ (H : ℕ → ℤ[X]) (D : ℤ), D ≠ 0 ∧ |D| ≤ B * ((32 ^ d * B) ^ (4 * d)) ^ d ∧ (∀ j, Bounded d (4 ^ d * B) (H j)) ∧
      (∀ j, ∃ (F : ℤ[X]) (e : ℕ), H j = F ^ e ∧ Irreducible F ∧ 0 < F.natDegree ∧ Bounded d (4 ^ d * B) F ∧
        ∀ p : ℕ, p.Prime → ¬↑p ∣ D → Simple F p) ∧
      ∀ p : ℕ, p.Prime → ¬↑p ∣ D → ∀ x ≠ 0, ∀ y (k : ℕ), ∃ j ≤ d, ↑((homog d F₀ x y).gcd (p ^ k)) ∣ homog d (H j) x y := by
  classical
  have one := h.one_le ne
  choose! e H D eq D_ne D_le sep using fun F (k : Irreducible F ∧ 0 < F.natDegree ∧ F ∣ F₀) => h.exists_power ne k.1 k.2.1 k.2.2
  obtain ⟨S, irr, assoc⟩ := WfDvdMonoid.exists_factors F₀ ne
  let s := S.toFinset.filter (0 < ·.natDegree)
  have mem {F} (m : F ∈ s) : Irreducible F ∧ 0 < F.natDegree ∧ F ∣ F₀ := by
    obtain ⟨m, k⟩ : F ∈ S ∧ 0 < F.natDegree := by simpa [s] using m
    exact ⟨irr F m, k, (Multiset.dvd_prod m).trans assoc.dvd⟩
  have card : s.card ≤ d := by
    have := natDegree_le_of_dvd (((prod_dvd_prod_of_subset s _ (·) (filter_subset ..)).trans S.toFinset_prod_dvd_prod).trans
      assoc.dvd) ne
    rw [natDegree_prod _ _ fun _ m => (mem m).1.ne_zero] at this
    simpa using ((card_nsmul_le_sum s _ 1 fun _ m => (mem m).2.1).trans this).trans h.degree
  let l := s.toList.map fun F => F ^ e F
  have cases (j) : l.getD j 1 = 1 ∨ ∃ F ∈ s, F ^ e F = l.getD j 1 := (le_or_gt l.length j).imp (l.getD_eq_default 1)
    fun lt => by simpa [l] using (l.getD_eq_getElem 1 lt ▸ l.getElem_mem lt : l.getD j 1 ∈ l)
  have sub {p : ℕ} (nd : ¬↑p ∣ F₀.leadingCoeff * ∏ F ∈ s, D F) {F} (m : F ∈ s) : ¬↑p ∣ D F := fun k =>
    nd ((k.trans (dvd_prod_of_mem _ m)).mul_left _)
  refine ⟨(l.getD · 1), F₀.leadingCoeff * ∏ F ∈ s, D F,
    mul_ne_zero (by simpa) (prod_ne_zero_iff.2 fun F m => D_ne F (mem m)), ?_, fun j => h.of_dvd ne ?_, fun j => ?_, ?_⟩
  · rw [abs_mul, abs_prod]
    refine mul_le_mul (h.coeff _) ((prod_le_prod₀ (fun _ _ => abs_nonneg _) fun F m => D_le F (mem m)).trans ?_)
      (by positivity) h.nonneg
    rw [prod_const]
    exact pow_le_pow_right₀ (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) one)) card
  · rcases cases j with k | ⟨F, m, k⟩
    exacts [k.dvd.trans (one_dvd _), k.symm.dvd.trans ⟨_, eq F (mem m)⟩]
  · rcases cases j with k | ⟨F, m, k⟩
    · refine ⟨X, 0, k, irreducible_X, by simp, .mono (B := 1) ⟨by simpa, fun k => ?_⟩ ((h.of_dvd ne dvd_rfl).one_le ne),
        fun p hp _ => ?_⟩
      · rw [coeff_X]; split_ifs <;> simp
      · have := Fact.mk hp
        exact ⟨by simpa using (Nat.prime_iff_prime_int.1 hp).not_dvd_one, by simp⟩
    · exact ⟨F, _, k.symm, (mem m).1, (mem m).2.1, h.of_dvd ne (mem m).2.2, fun p _ nd =>
        ⟨fun k => nd ((k.trans (leadingCoeff_dvd_leadingCoeff (mem m).2.2)).mul_right _),
          fun k => (sep F (mem m) p _ (sub nd m) k).1⟩⟩
  intro p hp nd x hx y k
  have := Fact.mk hp
  suffices ∃ j ≤ d, l.getD j 1 ∣ F₀ ∧ ‖aeval (y / x : ℚ_[p]) (l.getD j 1)‖ ≤ ‖aeval (y / x : ℚ_[p]) F₀‖ by
    obtain ⟨j, le, dvd, k⟩ := this
    refine ⟨j, le, gcd_dvd_of_norm_le _ ?_⟩
    rw [cast_homog h.degree hx, cast_homog (h.of_dvd ne dvd).degree hx, norm_mul, norm_mul]; gcongr
  have length : l.length ≤ d := by simpa [l]
  rcases le_or_gt 1 ‖aeval (y / x : ℚ_[p]) F₀‖ with le | lt
  · exact ⟨d, le_rfl, by rw [l.getD_eq_default 1 length]; simpa⟩
  obtain ⟨t, ht, root⟩ := exists_root (fun k => nd (k.mul_right _)) lt
  obtain ⟨F, m, root⟩ : ∃ F ∈ S, aeval t.toZMod F = 0 := by
    simpa [map_multiset_prod] using aeval_eq_zero_of_dvd_aeval_eq_zero assoc.symm.dvd root
  have m : F ∈ s := mem_filter.2 ⟨by simpa, Nat.pos_of_ne_zero fun k => by
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 k
    refine nd (.mul_right (dvd_trans ?_ (leadingCoeff_dvd_leadingCoeff ((Multiset.dvd_prod m).trans assoc.dvd))) _)
    rw [leadingCoeff_C, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; simpa using root⟩
  obtain ⟨j, lt, k⟩ := List.getElem_of_mem (List.mem_map_of_mem (mem_toList.2 m) : F ^ e F ∈ l)
  refine ⟨j, lt.le.trans length, ?_⟩
  rw [l.getD_eq_getElem 1 lt, k, ← ht, norm_aeval, norm_aeval]
  refine ⟨⟨_, eq F (mem m)⟩, ?_⟩
  conv_rhs => rw [eq F (mem m), map_mul, norm_mul,
    norm_eq_one (t := aeval t (H F)) (toZMod_aeval t ▸ (sep F (mem m) p _ (sub nd m) root).2), mul_one]

end FiniteCoverTheory.DivisibilityMarkings.Roots
