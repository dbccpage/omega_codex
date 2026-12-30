import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.Statements.CMFields.Halving
section
open Filter Topology
noncomputable section
namespace TotallyRealFunctoriality
namespace PeakElementPowers

variable {A : Type*} [CommRing A] [Algebra ℂ A]

def Pop : List (Derivation ℂ A A × ℂ) → A → A
  | [], h => h
  | t :: l, h => Pop l (t.1 h - t.2 • h)

inductive IsDescFactorialPowerSequence (I : Ideal A) (b : A) (p : ℕ) : ℕ → (ℕ → A) → Prop
  | mono (j r : ℕ) (B : A) (hB : B ∈ I ^ (p * r + j)) :
      IsDescFactorialPowerSequence I b p j fun k => ((k.descFactorial r : ℕ) : A) * b ^ (k - r) * B
  | add {j : ℕ} {H H' : ℕ → A} : IsDescFactorialPowerSequence I b p j H → IsDescFactorialPowerSequence I b p j H' → IsDescFactorialPowerSequence I b p j fun k => H k + H' k

lemma der_pow_mem (I : Ideal A) (D : Derivation ℂ A A) (q : ℕ) {B : A} (hB : B ∈ I ^ (q + 1)) :
    D B ∈ I ^ q := by
  induction q generalizing B with
  | zero => simp
  | succ q ih =>
    rw [pow_succ] at hB
    refine Submodule.mul_induction_on hB (fun a ha c hc => ?_) (fun x y hx hy => ?_)
    · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha) ?_
      rw [pow_succ']
      exact Ideal.mul_mem_mul hc (ih ha)
    · rw [map_add]; exact Ideal.add_mem _ hx hy

lemma IsDescFactorialPowerSequence.step {I : Ideal A} {b : A} {p : ℕ} (hp : 1 ≤ p) (D : Derivation ℂ A A) (c : ℂ)
    (hb : D b ∈ I ^ (p - 1)) {j' : ℕ} {H : ℕ → A} (h : IsDescFactorialPowerSequence I b p j' H) :
    ∀ j, j' = j + 1 → IsDescFactorialPowerSequence I b p j fun k => D (H k) - c • H k := by
  induction h with
  | mono r B hB =>
    intro j hj
    subst hj
    have h1 : D b * B ∈ I ^ (p * (r + 1) + j) := by
      have := Ideal.mul_mem_mul hb hB
      rw [← pow_add] at this
      convert this using 2
      have : p - 1 + 1 = p := Nat.sub_add_cancel hp
      rw [mul_add]; omega
    have h2 : D B - c • B ∈ I ^ (p * r + j) := by
      have hB' : B ∈ I ^ (p * r + j) := Ideal.pow_le_pow_right (by omega) hB
      refine Ideal.sub_mem _ (der_pow_mem I D _ hB) ?_
      exact Submodule.smul_of_tower_mem _ c hB'
    have := IsDescFactorialPowerSequence.add (IsDescFactorialPowerSequence.mono (I := I) (b := b) (p := p) j (r + 1) _ h1) (IsDescFactorialPowerSequence.mono (I := I) (b := b) (p := p) j r _ h2)
    convert this using 2 with k
    rw [Nat.descFactorial_succ, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_pow,
      Derivation.map_natCast]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.sub_sub]
    simp only [Algebra.smul_def]
    ring
  | add _ _ ih1 ih2 =>
    intro j hj
    have := IsDescFactorialPowerSequence.add (ih1 j hj) (ih2 j hj)
    convert this using 2 with k
    rw [map_add, smul_add]; ring

lemma IsDescFactorialPowerSequence.pop {I : Ideal A} {b : A} {p : ℕ} (hp : 1 ≤ p) (l : List (Derivation ℂ A A × ℂ))
    (hb : ∀ t ∈ l, t.1 b ∈ I ^ (p - 1)) {j : ℕ} {H : ℕ → A} (h : IsDescFactorialPowerSequence I b p (j + l.length) H) :
    IsDescFactorialPowerSequence I b p j fun k => Pop l (H k) := by
  induction l generalizing H with
  | nil => simpa [Pop] using h
  | cons t l ih =>
    have := h.step hp t.1 t.2 (hb t (by simp)) (j + l.length) (by simp; omega)
    exact ih (fun t ht => hb t (by simp [ht])) this

lemma descFactorial_mul_pow_mul_pow_le_factorial (k r : ℕ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    (k.descFactorial r : ℝ) * (1 - s) ^ (k - r) * s ^ r ≤ r.factorial := by
  have hs : 0 ≤ 1 - s := by linarith
  rcases lt_or_ge k r with h | h
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 h]; simp
  · have key : (k.choose r : ℝ) * (s ^ r * (1 - s) ^ (k - r)) ≤ 1 := by
      have e := add_pow s (1 - s) k
      have e1 : s + (1 - s) = 1 := by ring
      rw [e1, one_pow] at e
      have : s ^ r * (1 - s) ^ (k - r) * (k.choose r : ℝ) ≤ ∑ m ∈ Finset.range (k + 1), s ^ m * (1 - s) ^ (k - m) * (k.choose m : ℝ) :=
        Finset.single_le_sum (f := fun m => s ^ m * (1 - s) ^ (k - m) * (k.choose m : ℝ))
          (fun i _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le h))
      calc _ = s ^ r * (1 - s) ^ (k - r) * (k.choose r : ℝ) := by ring
        _ ≤ _ := this.trans e.ge
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    have hf : (0 : ℝ) ≤ r.factorial := by positivity
    calc _ = (r.factorial : ℝ) * ((k.choose r : ℝ) * (s ^ r * (1 - s) ^ (k - r))) := by ring
      _ ≤ (r.factorial : ℝ) * 1 := by gcongr
      _ = _ := by ring

lemma tendsto_descFactorial_mul_pow_zero (r : ℕ) {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) :
    Tendsto (fun k : ℕ => (k.descFactorial r : ℝ) * (1 - s) ^ (k - r)) atTop (𝓝 0) := by
  have hu0 : 0 ≤ 1 - s := by linarith
  rcases hu0.eq_or_lt with hu | hu
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop r] with k hk
    rw [← hu, zero_pow (by omega)]; simp
  · have hlt : |1 - s| < 1 := by rw [abs_of_pos hu]; linarith
    have := (tendsto_pow_const_mul_const_pow_of_abs_lt_one r hlt).const_mul (((1 - s) ^ r)⁻¹)
    rw [mul_zero] at this
    refine squeeze_zero' (Eventually.of_forall fun k => by positivity) ?_ this
    filter_upwards [eventually_ge_atTop r] with k hk
    rw [pow_sub₀ _ hu.ne' hk]
    have : (k.descFactorial r : ℝ) ≤ (k : ℝ) ^ r := by exact_mod_cast Nat.descFactorial_le_pow k r
    calc (k.descFactorial r : ℝ) * ((1 - s) ^ k * ((1 - s) ^ r)⁻¹)
        ≤ (k : ℝ) ^ r * ((1 - s) ^ k * ((1 - s) ^ r)⁻¹) := by gcongr
      _ = _ := by ring

section
variable {ι : Type*} {I : Ideal A} {b : A} {p : ℕ} {ev : ι → A →ₐ[ℂ] ℂ} {s : ι → ℝ}

lemma IsDescFactorialPowerSequence.bd (hs : ∀ j, 0 ≤ s j ∧ s j ≤ 1) (hb : ∀ j, ev j b = ((1 - s j : ℝ) : ℂ))
    (hB : ∀ r, ∀ B ∈ I ^ (p * r), ∃ M, ∀ j, ‖ev j B‖ ≤ M * s j ^ r) {j' : ℕ} {H : ℕ → A}
    (h : IsDescFactorialPowerSequence I b p j' H) : ∃ M, ∀ k j, ‖ev j (H k)‖ ≤ M := by
  induction h with
  | mono r B hB' =>
    obtain ⟨M, hM⟩ := hB r B (Ideal.pow_le_pow_right (by omega) hB')
    refine ⟨|M| * r.factorial, fun k j => ?_⟩
    have hs1 := (hs j).1
    have hs2 := (hs j).2
    have hu : 0 ≤ 1 - s j := by linarith
    have e : ‖ev j (((k.descFactorial r : ℕ) : A) * b ^ (k - r) * B)‖ =
        (k.descFactorial r : ℝ) * (1 - s j) ^ (k - r) * ‖ev j B‖ := by
      rw [map_mul, map_mul, map_pow, hb, map_natCast, norm_mul, norm_mul, norm_pow, Complex.norm_natCast,
        Complex.norm_real, Real.norm_of_nonneg hu]
    rw [e]
    have h3 := descFactorial_mul_pow_mul_pow_le_factorial k r hs1 hs2
    have h4 : ‖ev j B‖ ≤ |M| * s j ^ r := (hM j).trans (by gcongr; exact le_abs_self M)
    calc _ ≤ (k.descFactorial r : ℝ) * (1 - s j) ^ (k - r) * (|M| * s j ^ r) := by gcongr
      _ = |M| * ((k.descFactorial r : ℝ) * (1 - s j) ^ (k - r) * s j ^ r) := by ring
      _ ≤ _ := by gcongr
  | add _ _ ih1 ih2 =>
    obtain ⟨M1, h1⟩ := ih1
    obtain ⟨M2, h2⟩ := ih2
    exact ⟨M1 + M2, fun k j => by
      rw [map_add]; exact (norm_add_le _ _).trans (add_le_add (h1 k j) (h2 k j))⟩

lemma IsDescFactorialPowerSequence.lim (hs : ∀ j, 0 ≤ s j ∧ s j ≤ 1) (hb : ∀ j, ev j b = ((1 - s j : ℝ) : ℂ))
    (hB : ∀ r, ∀ B ∈ I ^ (p * r), ∃ M, ∀ j, ‖ev j B‖ ≤ M * s j ^ r) {j' : ℕ} {H : ℕ → A}
    (h : IsDescFactorialPowerSequence I b p j' H) (j : ι) (h0 : s j ≠ 0) : Tendsto (fun k => ev j (H k)) atTop (𝓝 0) := by
  induction h with
  | mono r B hB' =>
    have hpos : 0 < s j := lt_of_le_of_ne (hs j).1 (Ne.symm h0)
    have h1 := tendsto_descFactorial_mul_pow_zero r hpos (hs j).2
    have h2 := ((Complex.continuous_ofReal.tendsto _).comp h1).mul_const (ev j B)
    simp only [Complex.ofReal_zero, zero_mul] at h2
    refine h2.congr fun k => ?_
    simp [map_mul, map_pow, hb]
  | add _ _ ih1 ih2 =>
    have := ih1.add ih2
    simpa using this

lemma IsDescFactorialPowerSequence.const (hb : ∀ j, ev j b = ((1 - s j : ℝ) : ℂ))
    (hB : ∀ r, ∀ B ∈ I ^ (p * r), ∃ M, ∀ j, ‖ev j B‖ ≤ M * s j ^ r) {j' : ℕ} {H : ℕ → A}
    (h : IsDescFactorialPowerSequence I b p j' H) (j : ι) (h0 : s j = 0) (k : ℕ) : ev j (H k) = ev j (H 0) := by
  induction h with
  | mono r B hB' =>
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp [hb, h0]
    · obtain ⟨M, hM⟩ := hB r B (Ideal.pow_le_pow_right (by omega) hB')
      have : ev j B = 0 := by
        have := hM j
        rw [h0, zero_pow hr.ne', mul_zero] at this
        exact norm_le_zero_iff.1 this
      simp [this]
  | add _ _ ih1 ih2 => simp [map_add, ih1, ih2]

theorem core {c : ι → ℂ} (hc : Summable fun j => ‖c j‖) (hp : 1 ≤ p)
    (hs : ∀ j, 0 ≤ s j ∧ s j ≤ 1) (hb : ∀ j, ev j b = ((1 - s j : ℝ) : ℂ))
    (hB : ∀ r, ∀ B ∈ I ^ (p * r), ∃ M, ∀ j, ‖ev j B‖ ≤ M * s j ^ r)
    (l : List (Derivation ℂ A A × ℂ)) (hD : ∀ t ∈ l, t.1 b ∈ I ^ (p - 1))
    (hz : ∀ h, ∑' j, c j * ev j (Pop l h) = 0) {h0 : A} (hh : h0 ∈ I ^ l.length) :
    ∑' j, (if s j = 0 then c j * ev j (Pop l h0) else 0) = 0 := by
  have hB0 : IsDescFactorialPowerSequence I b p l.length fun k => b ^ k * h0 := by
    have := IsDescFactorialPowerSequence.mono (I := I) (b := b) (p := p) l.length 0 h0 (by simpa using hh)
    simpa using this
  have hB1 : IsDescFactorialPowerSequence I b p 0 fun k => Pop l (b ^ k * h0) :=
    IsDescFactorialPowerSequence.pop hp l hD (by simpa using hB0)
  obtain ⟨M, hM⟩ := hB1.bd hs hb hB
  have hlim : Tendsto (fun k => ∑' j, c j * ev j (Pop l (b ^ k * h0))) atTop
      (𝓝 (∑' j, (if s j = 0 then c j * ev j (Pop l h0) else 0))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun j => ‖c j‖ * M)
      (hc.mul_right M) (fun j => ?_) (Eventually.of_forall fun k j => ?_)
    · by_cases h : s j = 0
      · simp only [h, if_true]
        refine tendsto_const_nhds.congr fun k => ?_
        rw [hB1.const hb hB j h k]
        simp
      · simp only [h, if_false]
        simpa using (hB1.lim hs hb hB j h).const_mul (c j)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hM k j) (norm_nonneg _)
  simp only [hz] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds
end

lemma ev_pop (z : A →ₐ[ℂ] ℂ) (w : A) (hz : z w = 0) (l : List (Derivation ℂ A A × ℂ)) (u : A) :
    z (Pop l (w ^ l.length * u)) = (l.length.factorial : ℂ) * (l.map fun t => z (t.1 w)).prod * z u := by
  induction l generalizing u with
  | nil => simp [Pop]
  | cons t l ih =>
    have e : t.1 (w ^ (l.length + 1) * u) - t.2 • (w ^ (l.length + 1) * u) =
        w ^ l.length * (((l.length + 1 : ℕ) : A) * t.1 w * u + w * (t.1 u - t.2 • u)) := by
      rw [Derivation.leibniz, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
      simp only [Algebra.smul_def]
      push_cast
      ring
    simp only [Pop, List.length_cons, e, ih, List.map_cons, List.prod_cons, Nat.factorial_succ]
    simp only [map_add, map_mul, hz, map_natCast]
    push_cast
    ring

end PeakElementPowers
end TotallyRealFunctoriality
end
end
section
open Filter Topology AddMonoidAlgebra
noncomputable section
namespace TotallyRealFunctoriality
namespace PeakElementPowers

lemma Pop_add {A : Type*} [CommRing A] [Algebra ℂ A] (l : List (Derivation ℂ A A × ℂ)) (f g : A) :
    Pop l (f + g) = Pop l f + Pop l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons t l ih =>
    simp only [Pop]
    rw [← ih, map_add, smul_add]
    congr 1; ring

lemma Pop_zero {A : Type*} [CommRing A] [Algebra ℂ A] (l : List (Derivation ℂ A A × ℂ)) :
    Pop l (0 : A) = 0 := by
  induction l with
  | nil => rfl
  | cons t l ih => simpa [Pop] using ih

variable {n : ℕ}

abbrev LA (n : ℕ) := AddMonoidAlgebra ℂ (Fin n → ℤ)

def coeffScalingMap (φ : (Fin n → ℤ) →+ ℂ) : LA n →ₗ[ℂ] LA n :=
  (Finsupp.lsum ℂ fun a => φ a • (lsingle a : ℂ →ₗ[ℂ] LA n)) ∘ₗ (coeffLinearEquiv ℂ).toLinearMap

set_option backward.isDefEq.respectTransparency false in
lemma coeffScalingMap_single (φ : (Fin n → ℤ) →+ ℂ) (a : Fin n → ℤ) (v : ℂ) :
    coeffScalingMap φ (single a v) = single a (φ a * v) := by
  simp [coeffScalingMap, coeffLinearEquiv]

def MonomialDerivation (φ : (Fin n → ℤ) →+ ℂ) : Derivation ℂ (LA n) (LA n) :=
  Derivation.mk' (coeffScalingMap φ) fun f g => by
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f f' h h' => simp only [add_mul, map_add, h, h', add_smul, smul_add]; abel
    | single a v =>
      induction g using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add f f' h h' => simp only [mul_add, map_add, h, h', add_smul, smul_add]; abel
      | single a' v' =>
        simp only [single_mul_single, coeffScalingMap_single, smul_eq_mul, map_add, mul_add, add_mul, single_add]
        rw [add_comm]
        congr 2 <;> ring_nf

lemma Dv_single_eq_single_mul (φ : (Fin n → ℤ) →+ ℂ) (a : Fin n → ℤ) (v : ℂ) :
    MonomialDerivation φ (single a v) = single a (φ a * v) := by
  simp [MonomialDerivation, coeffScalingMap_single]

def chi (x : Fin n → ℂˣ) : Multiplicative (Fin n → ℤ) →* ℂ where
  toFun a := ∏ i, ((x i : ℂˣ) : ℂ) ^ (a.toAdd i)
  map_one' := by simp
  map_mul' a b := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by
      simpa using zpow_add₀ (x i).ne_zero (a.toAdd i) (b.toAdd i)

def laurentEvaluation₂ (x : Fin n → ℂˣ) : LA n →ₐ[ℂ] ℂ := AddMonoidAlgebra.lift ℂ ℂ (Fin n → ℤ) (chi x)

lemma evl_single_eq_mul_prod_zpow (x : Fin n → ℂˣ) (a : Fin n → ℤ) (v : ℂ) :
    laurentEvaluation₂ x (single a v) = v * ∏ i, ((x i : ℂˣ) : ℂ) ^ a i := by
  simp [laurentEvaluation₂, chi]

def ops (L : List (((Fin n → ℤ) →+ ℂ) × ℂ)) : List (Derivation ℂ (LA n) (LA n) × ℂ) :=
  L.map fun t => (MonomialDerivation t.1, t.2)

lemma Pop_single (L : List (((Fin n → ℤ) →+ ℂ) × ℂ)) (a : Fin n → ℤ) (v : ℂ) :
    Pop (ops L) (single a v) = single a ((L.map fun t => t.1 a - t.2).prod * v) := by
  induction L generalizing v with
  | nil => simp [ops, Pop]
  | cons t L ih =>
    have e : MonomialDerivation t.1 (single a v) - t.2 • single a v = single a ((t.1 a - t.2) * v) := by
      rw [Dv_single_eq_single_mul, smul_single, sub_mul, smul_eq_mul]
      simp [sub_eq_add_neg, single_add]
    simp only [ops, List.map_cons, Pop] at ih ⊢
    rw [e, ih]
    congr 1
    simp; ring

lemma hasSum_pop {ι : Type*} {c : ι → ℂ} {x : ι → Fin n → ℂˣ} (L : List (((Fin n → ℤ) →+ ℂ) × ℂ))
    (hz : ∀ a, (∀ t ∈ L, t.1 a ≠ t.2) → HasSum (fun j => c j * ∏ i, ((x j i : ℂˣ) : ℂ) ^ a i) 0)
    (h : LA n) : HasSum (fun j => c j * laurentEvaluation₂ (x j) (Pop (ops L) h)) 0 := by
  induction h using AddMonoidAlgebra.induction_linear with
  | zero => simp [Pop_zero, hasSum_zero]
  | add f g hf hg =>
    simpa [Pop_add, mul_add] using hf.add hg
  | single a v =>
    rw [show (fun j => c j * laurentEvaluation₂ (x j) (Pop (ops L) (single a v))) =
      fun j => ((L.map fun t => t.1 a - t.2).prod * v) * (c j * ∏ i, ((x j i : ℂˣ) : ℂ) ^ a i) from
      funext fun j => by rw [Pop_single, evl_single_eq_mul_prod_zpow]; ring]
    by_cases ha : ∀ t ∈ L, t.1 a ≠ t.2
    · simpa using (hz a ha).mul_left ((L.map fun t => t.1 a - t.2).prod * v)
    · push Not at ha
      obtain ⟨t, ht, e⟩ := ha
      have : (L.map fun t => t.1 a - t.2).prod = 0 :=
        List.prod_eq_zero (List.mem_map.2 ⟨t, ht, by rw [e, sub_self]⟩)
      simp [this, hasSum_zero]

lemma zpow_bd {R t : ℝ} (hR : 0 < R) (h1 : R⁻¹ ≤ t) (h2 : t ≤ R) (m : ℤ) : t ^ m ≤ R ^ m + R ^ (-m) := by
  have ht : 0 < t := lt_of_lt_of_le (inv_pos.2 hR) h1
  obtain ⟨k, rfl | rfl⟩ := m.eq_nat_or_neg
  · have : t ^ k ≤ R ^ k := by gcongr
    have h3 : 0 < R ^ (-(k : ℤ)) := by positivity
    simp only [zpow_natCast]; linarith
  · have : (t⁻¹) ^ k ≤ R ^ k := by
      have : t⁻¹ ≤ R := by rw [inv_le_comm₀ ht hR]; exact h1
      gcongr
    have h3 : 0 < R ^ (-(k : ℤ)) := by positivity
    simp only [zpow_neg, zpow_natCast, neg_neg, inv_pow] at this h3 ⊢
    linarith

lemma exists_norm_evl_le {ι : Type*} {x : ι → Fin n → ℂˣ} {R : ℝ} (hR : 0 < R)
    (hx : ∀ j i, R⁻¹ ≤ ‖((x j i : ℂˣ) : ℂ)‖ ∧ ‖((x j i : ℂˣ) : ℂ)‖ ≤ R) (h : LA n) :
    ∃ M, ∀ j, ‖laurentEvaluation₂ (x j) h‖ ≤ M := by
  induction h using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add f g hf hg =>
    obtain ⟨M1, h1⟩ := hf
    obtain ⟨M2, h2⟩ := hg
    exact ⟨M1 + M2, fun j => by rw [map_add]; exact (norm_add_le _ _).trans (add_le_add (h1 j) (h2 j))⟩
  | single a v =>
    refine ⟨‖v‖ * ∏ i, (R ^ a i + R ^ (-a i)), fun j => ?_⟩
    rw [evl_single_eq_mul_prod_zpow, norm_mul, norm_prod]
    gcongr with i
    rw [norm_zpow]
    exact zpow_bd hR (hx j i).1 (hx j i).2 _

lemma ideal_bd {A ι : Type*} [CommRing A] [Algebra ℂ A] (ev : ι → A →ₐ[ℂ] ℂ) (t : ι → ℝ) (ht : ∀ j, 0 ≤ t j)
    (S : Set A) (hb : ∀ h, ∃ M, ∀ j, ‖ev j h‖ ≤ M) (hS : ∀ g ∈ S, ∀ j, ‖ev j g‖ ≤ t j) (q : ℕ) :
    ∀ B ∈ Ideal.span S ^ q, ∃ M, 0 ≤ M ∧ ∀ j, ‖ev j B‖ ≤ M * t j ^ q := by
  have h1 : ∀ B ∈ Ideal.span S, ∃ M, 0 ≤ M ∧ ∀ j, ‖ev j B‖ ≤ M * t j := by
    intro B hB
    induction hB using Submodule.span_induction with
    | mem g hg => exact ⟨1, zero_le_one, fun j => by simpa using hS g hg j⟩
    | zero => exact ⟨0, le_rfl, by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨M1, p1, h1⟩ := hf
      obtain ⟨M2, p2, h2⟩ := hg
      exact ⟨M1 + M2, by positivity, fun j => by
        rw [map_add, add_mul]; exact (norm_add_le _ _).trans (add_le_add (h1 j) (h2 j))⟩
    | smul r g _ hg =>
      obtain ⟨M1, p1, h1⟩ := hg
      obtain ⟨M2, h2⟩ := hb r
      refine ⟨|M2| * M1, by positivity, fun j => ?_⟩
      rw [smul_eq_mul, map_mul, norm_mul, mul_assoc]
      exact mul_le_mul ((h2 j).trans (le_abs_self _)) (h1 j) (norm_nonneg _) (abs_nonneg _)
  induction q with
  | zero =>
    intro B _
    obtain ⟨M, hM⟩ := hb B
    exact ⟨|M|, abs_nonneg _, fun j => by simpa using (hM j).trans (le_abs_self _)⟩
  | succ q ih =>
    intro B hB
    rw [pow_succ] at hB
    refine Submodule.mul_induction_on hB (fun a ha c hc => ?_) (fun f g hf hg => ?_)
    · obtain ⟨M1, p1, h1'⟩ := ih a ha
      obtain ⟨M2, p2, h2⟩ := h1 c hc
      refine ⟨M1 * M2, by positivity, fun j => ?_⟩
      rw [map_mul, norm_mul, pow_succ]
      calc _ ≤ (M1 * t j ^ q) * (M2 * t j) :=
            mul_le_mul (h1' j) (h2 j) (norm_nonneg _) (mul_nonneg p1 (pow_nonneg (ht j) _))
        _ = _ := by ring
    · obtain ⟨M1, p1, h1⟩ := hf
      obtain ⟨M2, p2, h2⟩ := hg
      exact ⟨M1 + M2, by positivity, fun j => by
        rw [map_add, add_mul]; exact (norm_add_le _ _).trans (add_le_add (h1 j) (h2 j))⟩

lemma esymm_hom {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) (s : Multiset R) (l : ℕ) :
    f (s.esymm l) = (s.map f).esymm l := by
  simp only [Multiset.esymm, map_multiset_sum, Multiset.powersetCard_map, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun t _ => by simp [map_multiset_prod]

lemma cauchy_bound_roots_of_esymm (s : Multiset ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ l, 1 ≤ l → l ≤ Multiset.card s → ‖s.esymm l‖ ≤ ρ ^ l) {w : ℂ} (hw : w ∈ s) :
    ‖w‖ ≤ Multiset.card s * ρ := by
  set N := Multiset.card s with hN
  have hN1 : 1 ≤ N := Multiset.card_pos_iff_exists_mem.2 ⟨w, hw⟩
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  rcases le_or_gt ‖w‖ ρ with hle | hlt
  · nlinarith [norm_nonneg w]
  have e0 : ((s.map fun t => Polynomial.X - Polynomial.C t).prod).eval w = 0 := by
    rw [Polynomial.eval_multiset_prod]
    refine Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨_, Multiset.mem_map.2 ⟨w, hw, rfl⟩, by simp⟩)
  rw [Multiset.prod_X_sub_X_eq_sum_esymm, Polynomial.eval_finsetSum, ← hN, Finset.sum_range_succ'] at e0
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_X, pow_zero, one_mul, Multiset.esymm, Nat.sub_zero] at e0
  have hs0 : ((Multiset.powersetCard 0 s).map Multiset.prod).sum = 1 := by simp
  rw [hs0, one_mul] at e0
  have e1 : w ^ N = -∑ k ∈ Finset.range N, (-1) ^ (k + 1) * (s.esymm (k + 1) * w ^ (N - (k + 1))) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact e0
  have hpos : 0 < ‖w‖ := lt_of_le_of_lt hρ hlt
  have h2 : ‖w‖ ^ N ≤ N * (ρ * ‖w‖ ^ (N - 1)) := by
    rw [← norm_pow, e1, norm_neg]
    refine (norm_sum_le _ _).trans ?_
    have : ∀ k ∈ Finset.range N, ‖((-1 : ℂ)) ^ (k + 1) * (s.esymm (k + 1) * w ^ (N - (k + 1)))‖ ≤ ρ * ‖w‖ ^ (N - 1) := by
      intro k hk
      have hk' := Finset.mem_range.1 hk
      rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have h3 := h (k + 1) (by omega) (by omega)
      calc _ ≤ ρ ^ (k + 1) * ‖w‖ ^ (N - (k + 1)) := by gcongr
        _ = ρ * (ρ ^ k * ‖w‖ ^ (N - (k + 1))) := by ring
        _ ≤ ρ * (‖w‖ ^ k * ‖w‖ ^ (N - (k + 1))) := by gcongr
        _ = _ := by rw [← pow_add]; congr 2; omega
    simpa using Finset.sum_le_card_nsmul _ _ _ this
  have h3 : ‖w‖ ^ N = ‖w‖ * ‖w‖ ^ (N - 1) := by rw [← pow_succ']; congr 1; omega
  rw [h3] at h2
  have h4 : 0 < ‖w‖ ^ (N - 1) := by positivity
  have : ‖w‖ * ‖w‖ ^ (N - 1) ≤ (N * ρ) * ‖w‖ ^ (N - 1) := by linarith
  exact le_of_mul_le_mul_right this h4

end PeakElementPowers
end TotallyRealFunctoriality
end
end
section
open Filter Topology AddMonoidAlgebra Polynomial
noncomputable section
namespace TotallyRealFunctoriality
namespace PeakElementPowers
variable {n : ℕ}

def IsStableUnderConjInverse (x : Fin n → ℂˣ) : Prop :=
  (Finset.univ.val.map fun i => starRingEnd ℂ ((x i : ℂˣ) : ℂ)) = Finset.univ.val.map fun i => ((x i : ℂˣ) : ℂ)⁻¹

def LaurentCoordinate (i : Fin n) : LA n := single (Pi.single i 1) 1
def LaurentCoordinateInv (i : Fin n) : LA n := single (Pi.single i (-1)) 1

lemma evl_Xp_eq_coe (x : Fin n → ℂˣ) (i : Fin n) : laurentEvaluation₂ x (LaurentCoordinate i) = x i := by
  rw [LaurentCoordinate, evl_single_eq_mul_prod_zpow, one_mul, Finset.prod_eq_single i]
  · simp
  · intro l _ hl; simp [Pi.single_apply, hl]
  · simp

lemma evl_Xm_eq_inv (x : Fin n → ℂˣ) (i : Fin n) : laurentEvaluation₂ x (LaurentCoordinateInv i) = ((x i : ℂˣ) : ℂ)⁻¹ := by
  rw [LaurentCoordinateInv, evl_single_eq_mul_prod_zpow, one_mul, Finset.prod_eq_single i]
  · simp
  · intro l _ hl; simp [Pi.single_apply, hl]
  · simp

def PolynomialAtLaurentCoordinate (g : ℂ[X]) (i : Fin n) : LA n := aeval (LaurentCoordinate i) g
def ConjugateEvalInv (g : ℂ[X]) (i : Fin n) : LA n := aeval (LaurentCoordinateInv i) (g.map (starRingEnd ℂ))

lemma evl_Gp_eq_eval (g : ℂ[X]) (x : Fin n → ℂˣ) (i : Fin n) : laurentEvaluation₂ x (PolynomialAtLaurentCoordinate g i) = g.eval ((x i : ℂˣ) : ℂ) := by
  rw [PolynomialAtLaurentCoordinate, ← aeval_algHom_apply, evl_Xp_eq_coe, coe_aeval_eq_eval]

lemma evl_Gm_eq_eval_map_conj_inv (g : ℂ[X]) (x : Fin n → ℂˣ) (i : Fin n) :
    laurentEvaluation₂ x (ConjugateEvalInv g i) = (g.map (starRingEnd ℂ)).eval ((x i : ℂˣ) : ℂ)⁻¹ := by
  rw [ConjugateEvalInv, ← aeval_algHom_apply, evl_Xm_eq_inv, coe_aeval_eq_eval]

lemma conj_eval (g : ℂ[X]) (w : ℂ) :
    (g.map (starRingEnd ℂ)).eval (starRingEnd ℂ w) = starRingEnd ℂ (g.eval w) := by
  rw [eval_map, eval₂_at_apply]

def EvalConjugateIdeal (n : ℕ) (g : ℂ[X]) : Ideal (LA n) := Ideal.span (Set.range (PolynomialAtLaurentCoordinate g) ∪ Set.range (ConjugateEvalInv g))

def Ep (g : ℂ[X]) (l : ℕ) : LA n := (Finset.univ.val.map (PolynomialAtLaurentCoordinate g)).esymm l
def ConjugateEvalEsymm (g : ℂ[X]) (l : ℕ) : LA n := (Finset.univ.val.map (ConjugateEvalInv g)).esymm l

lemma multiset_prod_mem {R : Type*} [CommRing R] (I : Ideal R) (s : Multiset R) (h : ∀ a ∈ s, a ∈ I) :
    s.prod ∈ I ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ']
    exact Ideal.mul_mem_mul (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

lemma esymm_mem {R : Type*} [CommRing R] (I : Ideal R) (s : Multiset R) (h : ∀ a ∈ s, a ∈ I) (l : ℕ) :
    s.esymm l ∈ I ^ l := by
  refine multiset_sum_mem _ fun a ha => ?_
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 ha
  obtain ⟨h1, h2⟩ := Multiset.mem_powersetCard.1 ht
  have := multiset_prod_mem I t fun b hb => h b (Multiset.mem_of_le h1 hb)
  rwa [h2] at this

lemma Ep_mem_Ig_pow (g : ℂ[X]) (l : ℕ) : (Ep g l : LA n) ∈ EvalConjugateIdeal n g ^ l := by
  refine esymm_mem _ _ (fun a ha => ?_) l
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.1 ha
  exact Ideal.subset_span (Or.inl ⟨i, rfl⟩)

lemma Em_mem (g : ℂ[X]) (l : ℕ) : (ConjugateEvalEsymm g l : LA n) ∈ EvalConjugateIdeal n g ^ l := by
  refine esymm_mem _ _ (fun a ha => ?_) l
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.1 ha
  exact Ideal.subset_span (Or.inr ⟨i, rfl⟩)

def EsymmNormPowerSum (n : ℕ) (g : ℂ[X]) : LA n := ∑ l ∈ Finset.Icc 1 n, (Ep g l * ConjugateEvalEsymm g l) ^ (n.factorial / l)

lemma Wg_mem_Ig_pow_two_mul_factorial (g : ℂ[X]) : EsymmNormPowerSum n g ∈ EvalConjugateIdeal n g ^ (2 * n.factorial) := by
  refine Ideal.sum_mem _ fun l hl => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hl
  have hd : l ∣ n.factorial := Nat.dvd_factorial h1 h2
  have : (Ep g l * ConjugateEvalEsymm g l : LA n) ∈ EvalConjugateIdeal n g ^ (l + l) := by
    rw [pow_add]; exact Ideal.mul_mem_mul (Ep_mem_Ig_pow g l) (Em_mem g l)
  have h3 := Ideal.pow_mem_pow this (n.factorial / l)
  rw [← pow_mul] at h3
  convert h3 using 2
  have := Nat.mul_div_cancel' hd
  nlinarith

lemma evl_Ep_eq_esymm (g : ℂ[X]) (x : Fin n → ℂˣ) (l : ℕ) :
    laurentEvaluation₂ x (Ep g l) = (Finset.univ.val.map fun i => g.eval ((x i : ℂˣ) : ℂ)).esymm l := by
  have := esymm_hom (laurentEvaluation₂ x : LA n →+* ℂ) (Finset.univ.val.map (PolynomialAtLaurentCoordinate g)) l
  rw [Multiset.map_map] at this
  refine this.trans ?_
  congr 1
  exact Multiset.map_congr rfl fun i _ => evl_Gp_eq_eval g x i

lemma evl_Em_eq_conj_evl_Ep (g : ℂ[X]) {x : Fin n → ℂˣ} (hx : IsStableUnderConjInverse x) (l : ℕ) :
    laurentEvaluation₂ x (ConjugateEvalEsymm g l) = starRingEnd ℂ (laurentEvaluation₂ x (Ep g l)) := by
  have h1 := esymm_hom (laurentEvaluation₂ x : LA n →+* ℂ) (Finset.univ.val.map (ConjugateEvalInv g)) l
  rw [Multiset.map_map] at h1
  rw [evl_Ep_eq_esymm]
  have h2 := esymm_hom (starRingEnd ℂ) (Finset.univ.val.map fun i => g.eval ((x i : ℂˣ) : ℂ)) l
  rw [Multiset.map_map] at h2
  refine h1.trans (Eq.trans ?_ h2.symm)
  congr 1
  have e1 : (Finset.univ.val.map ((laurentEvaluation₂ x : LA n →+* ℂ) ∘ ConjugateEvalInv g)) =
      (Finset.univ.val.map fun i => ((x i : ℂˣ) : ℂ)⁻¹).map (g.map (starRingEnd ℂ)).eval := by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ => evl_Gm_eq_eval_map_conj_inv g x i
  have e2 : (Finset.univ.val.map ((starRingEnd ℂ) ∘ fun i => g.eval ((x i : ℂˣ) : ℂ))) =
      (Finset.univ.val.map fun i => starRingEnd ℂ ((x i : ℂˣ) : ℂ)).map (g.map (starRingEnd ℂ)).eval := by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ => (conj_eval g _).symm
  rw [e1, e2, hx]

def wv (g : ℂ[X]) (x : Fin n → ℂˣ) : ℝ := ∑ l ∈ Finset.Icc 1 n, (‖laurentEvaluation₂ x (Ep g l)‖ ^ 2) ^ (n.factorial / l)

lemma zero_le_wv (g : ℂ[X]) (x : Fin n → ℂˣ) : 0 ≤ wv g x := by unfold wv; positivity

lemma evl_Wg_eq_wv (g : ℂ[X]) {x : Fin n → ℂˣ} (hx : IsStableUnderConjInverse x) : laurentEvaluation₂ x (EsymmNormPowerSum n g) = (wv g x : ℂ) := by
  simp only [EsymmNormPowerSum, wv, map_sum, map_pow, map_mul, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [evl_Em_eq_conj_evl_Ep g hx, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp

def tv (g : ℂ[X]) (x : Fin n → ℂˣ) : ℝ := ∑ i, ‖g.eval ((x i : ℂˣ) : ℂ)‖

lemma peakAuxiliaryValue_nonneg (g : ℂ[X]) (x : Fin n → ℂˣ) : 0 ≤ tv g x := by unfold tv; positivity

lemma gen_le (g : ℂ[X]) {x : Fin n → ℂˣ} (hx : IsStableUnderConjInverse x) :
    ∀ f ∈ Set.range (PolynomialAtLaurentCoordinate g) ∪ Set.range (ConjugateEvalInv g), ‖laurentEvaluation₂ x f‖ ≤ tv g x := by
  have hp : ∀ l : Fin n, ‖g.eval ((x l : ℂˣ) : ℂ)‖ ≤ tv g x := fun l =>
    Finset.single_le_sum (f := fun i => ‖g.eval ((x i : ℂˣ) : ℂ)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ l)
  rintro f (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · rw [evl_Gp_eq_eval]; exact hp i
  · rw [evl_Gm_eq_eval_map_conj_inv]
    have : ((x i : ℂˣ) : ℂ)⁻¹ ∈ Finset.univ.val.map fun i => starRingEnd ℂ ((x i : ℂˣ) : ℂ) := by
      rw [hx]; exact Multiset.mem_map.2 ⟨i, Finset.mem_univ_val i, rfl⟩
    obtain ⟨l, _, e⟩ := Multiset.mem_map.1 this
    rw [← e, conj_eval, RCLike.norm_conj]
    exact hp l

lemma peakAuxiliaryValue_pow_le (g : ℂ[X]) (x : Fin n → ℂˣ) :
    tv g x ^ (2 * n.factorial) ≤ ((n : ℝ) * n) ^ (2 * n.factorial) * wv g x := by
  set L := n.factorial
  have hL : 0 < 2 * L := by have := Nat.factorial_pos n; omega
  have hw := zero_le_wv g x
  set ρ := wv g x ^ (((2 * L : ℕ) : ℝ)⁻¹) with hρ
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg hw _
  have hρL : ρ ^ (2 * L) = wv g x := Real.rpow_inv_natCast_pow hw hL.ne'
  set s : Multiset ℂ := Finset.univ.val.map fun i => g.eval ((x i : ℂˣ) : ℂ) with hs
  have hcard : Multiset.card s = n := by simp [hs]
  have hes : ∀ l, 1 ≤ l → l ≤ Multiset.card s → ‖s.esymm l‖ ≤ ρ ^ l := by
    intro l h1 h2
    rw [hcard] at h2
    have hd : l ∣ L := Nat.dvd_factorial h1 h2
    have h3 : (‖laurentEvaluation₂ x (Ep g l)‖ ^ 2) ^ (L / l) ≤ wv g x :=
      Finset.single_le_sum (f := fun l => (‖laurentEvaluation₂ x (Ep g l)‖ ^ 2) ^ (L / l)) (fun _ _ => by positivity)
        (Finset.mem_Icc.2 ⟨h1, h2⟩)
    rw [evl_Ep_eq_esymm] at h3
    have h4 : ‖s.esymm l‖ ^ (2 * L) ≤ (ρ ^ l) ^ (2 * L) := by
      calc ‖s.esymm l‖ ^ (2 * L) = ((‖s.esymm l‖ ^ 2) ^ (L / l)) ^ l := by
            rw [← pow_mul, ← pow_mul]; congr 1
            have := Nat.mul_div_cancel' hd
            nlinarith
        _ ≤ (wv g x) ^ l := by gcongr
        _ = _ := by rw [← hρL, ← pow_mul, ← pow_mul, mul_comm]
    exact le_of_pow_le_pow_left₀ hL.ne' (by positivity) h4
  have hi : ∀ i : Fin n, ‖g.eval ((x i : ℂˣ) : ℂ)‖ ≤ n * ρ := by
    intro i
    have := cauchy_bound_roots_of_esymm s hρ0 hes (w := g.eval ((x i : ℂˣ) : ℂ)) (Multiset.mem_map.2 ⟨i, Finset.mem_univ_val i, rfl⟩)
    rwa [hcard] at this
  have ht : tv g x ≤ n * (n * ρ) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin n)) _ _ fun i _ => hi i
    simpa [tv] using this
  calc tv g x ^ (2 * L) ≤ (n * (n * ρ)) ^ (2 * L) := by gcongr; exact peakAuxiliaryValue_nonneg g x
    _ = _ := by rw [← hρL, ← mul_pow]; ring_nf

end PeakElementPowers
end TotallyRealFunctoriality
end
end
section
open Filter Topology AddMonoidAlgebra Polynomial
noncomputable section
namespace TotallyRealFunctoriality
namespace PeakElementPowers
variable {n : ℕ}

def phi (i i' : Fin n) : (Fin n → ℤ) →+ ℂ :=
  (Int.castAddHom ℂ).comp (Pi.evalAddMonoidHom (fun _ => ℤ) i - Pi.evalAddMonoidHom (fun _ => ℤ) i')

lemma phi_apply (i i' : Fin n) (a : Fin n → ℤ) : phi i i' a = ((a i - a i' : ℤ) : ℂ) := by
  simp [phi]

def ThickWallFactors (n C : ℕ) : List (((Fin n → ℤ) →+ ℂ) × ℂ) :=
  (((Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2) ×ˢ Finset.Icc (-(C : ℤ)) C).toList).map
    fun q => (phi q.1.1 q.1.2, ((q.2 : ℤ) : ℂ))

lemma thick_of {C : ℕ} {a : Fin n → ℤ} (h : ∀ t ∈ ThickWallFactors n C, t.1 a ≠ t.2) :
    ∀ i i', i ≠ i' → (C : ℤ) ≤ |a i - a i'| := by
  intro i i' hi
  by_contra hlt
  push Not at hlt
  obtain ⟨h1, h2⟩ := abs_lt.1 hlt
  refine h (phi i i', ((a i - a i' : ℤ) : ℂ)) ?_ (phi_apply i i' a)
  refine List.mem_map.2 ⟨((i, i'), a i - a i'), ?_, rfl⟩
  simp only [Finset.mem_toList, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
  exact ⟨hi, h1.le, h2.le⟩

lemma Lst_ne {C : ℕ} {t} (h : t ∈ ThickWallFactors n C) : ∃ i i', i ≠ i' ∧ t.1 = phi i i' := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
  simp only [Finset.mem_toList, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hq
  exact ⟨q.1.1, q.1.2, hq.1, rfl⟩

lemma evl_Dv_Gp_eq_derivative_eval_mul (φ : (Fin n → ℤ) →+ ℂ) (g : ℂ[X]) (x : Fin n → ℂˣ) (l : Fin n) :
    laurentEvaluation₂ x (MonomialDerivation φ (PolynomialAtLaurentCoordinate g l)) = (derivative g).eval ((x l : ℂˣ) : ℂ) * (φ (Pi.single l 1) * x l) := by
  have e : MonomialDerivation φ (LaurentCoordinate l) = φ (Pi.single l 1) • (LaurentCoordinate l : LA n) := by
    rw [LaurentCoordinate, Dv_single_eq_single_mul, smul_single, smul_eq_mul]
  rw [PolynomialAtLaurentCoordinate, Derivation.map_aeval, e, smul_eq_mul, map_mul, map_smul, evl_Xp_eq_coe, ← aeval_algHom_apply, evl_Xp_eq_coe,
    coe_aeval_eq_eval, smul_eq_mul]

theorem atom1U (C : ℕ) {ι : Type*} (c : ι → ℂ) (x : ι → Fin n → ℂˣ) (R : ℝ) (hR : 0 < R)
    (hc : Summable fun j => ‖c j‖) (hs : ∀ j, IsStableUnderConjInverse (x j))
    (hx : ∀ j i, R⁻¹ ≤ ‖((x j i : ℂˣ) : ℂ)‖ ∧ ‖((x j i : ℂˣ) : ℂ)‖ ≤ R)
    (hz : ∀ a : Fin n → ℤ, (∀ i i', i ≠ i' → (C : ℤ) ≤ |a i - a i'|) →
      HasSum (fun j => c j * ∏ i, ((x j i : ℂˣ) : ℂ) ^ a i) 0)
    (j0 : ι) : ∑' j, (if x j = x j0 then c j else 0) = 0 := by
  classical
  set y := x j0 with hy
  set Z : Finset ℂ := Finset.univ.image fun i => ((y i : ℂˣ) : ℂ) with hZ
  set g : ℂ[X] := Lagrange.nodal Z id with hg
  set p := 2 * n.factorial with hpdef
  have hp1 : 1 ≤ p := by have := Nat.factorial_pos n; omega
  obtain ⟨M0, hM0⟩ := exists_norm_evl_le hR hx (EsymmNormPowerSum n g)
  have hδ : 0 < (|M0| + 1)⁻¹ := by positivity
  set δ : ℝ := (|M0| + 1)⁻¹ with hδdef
  set s : ι → ℝ := fun j => δ * wv g (x j) with hsdef
  have hwM : ∀ j, wv g (x j) = ‖laurentEvaluation₂ (x j) (EsymmNormPowerSum n g)‖ := fun j => by
    rw [evl_Wg_eq_wv g (hs j), Complex.norm_real, Real.norm_of_nonneg (zero_le_wv g _)]
  have overlap_one_tmul_smul : ∀ j, 0 ≤ s j ∧ s j ≤ 1 := fun j => by
    refine ⟨mul_nonneg hδ.le (zero_le_wv g _), ?_⟩
    have h1 : wv g (x j) ≤ |M0| + 1 := by
      rw [hwM]; linarith [hM0 j, le_abs_self M0]
    calc s j ≤ δ * (|M0| + 1) := mul_le_mul_of_nonneg_left h1 hδ.le
      _ = 1 := by rw [hδdef]; field_simp
  set b : LA n := 1 - (δ : ℂ) • EsymmNormPowerSum n g with hbdef
  have hb : ∀ j, laurentEvaluation₂ (x j) b = ((1 - s j : ℝ) : ℂ) := fun j => by
    rw [hbdef, map_sub, map_one, map_smul, evl_Wg_eq_wv g (hs j), smul_eq_mul]
    simp [hsdef]
  have hid := fun q => ideal_bd (fun j => laurentEvaluation₂ (x j)) (fun j => tv g (x j)) (fun j => peakAuxiliaryValue_nonneg g _) _
    (exists_norm_evl_le hR hx) (fun f hf j => gen_le g (hs j) f hf) q
  have hB : ∀ r, ∀ B ∈ EvalConjugateIdeal n g ^ (p * r), ∃ M, ∀ j, ‖laurentEvaluation₂ (x j) B‖ ≤ M * s j ^ r := by
    intro r B hB
    obtain ⟨M, hMp, hM⟩ := hid _ B hB
    refine ⟨M * (((n : ℝ) * n) ^ p / δ) ^ r, fun j => (hM j).trans ?_⟩
    rw [pow_mul, mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ hMp
    refine pow_le_pow_left₀ (pow_nonneg (peakAuxiliaryValue_nonneg g _) _) ?_ r
    have h5 := peakAuxiliaryValue_pow_le g (x j)
    rw [← hpdef] at h5
    have h6 : ((n : ℝ) * n) ^ p / δ * s j = ((n : ℝ) * n) ^ p * wv g (x j) := by
      simp only [hsdef]; field_simp
    rw [h6]; exact h5
  have hD : ∀ t ∈ ops (ThickWallFactors n C), t.1 b ∈ EvalConjugateIdeal n g ^ (p - 1) := by
    intro t _
    have hW : EsymmNormPowerSum n g ∈ EvalConjugateIdeal n g ^ (p - 1 + 1) := by
      rw [Nat.sub_add_cancel hp1]; exact Wg_mem_Ig_pow_two_mul_factorial g
    have := der_pow_mem _ t.1 _ hW
    rw [hbdef, map_sub, Derivation.map_one_eq_zero, zero_sub, Derivation.map_smul]
    exact Ideal.neg_mem_iff _ |>.2 (Submodule.smul_of_tower_mem _ _ this)
  have hzero : ∀ h, ∑' j, c j * laurentEvaluation₂ (x j) (Pop (ops (ThickWallFactors n C)) h) = 0 := fun h =>
    (hasSum_pop (ThickWallFactors n C) (fun a ha => hz a (thick_of ha)) h).tsum_eq
  have hmem : ∀ l, ((y l : ℂˣ) : ℂ) ∈ Z := fun l => Finset.mem_image_of_mem _ (Finset.mem_univ l)
  have hgy : ∀ l, g.eval ((y l : ℂˣ) : ℂ) = 0 := fun l =>
    Lagrange.eval_nodal_at_node (s := Z) (v := id) (hmem l)
  have hne : ∀ (l : Fin n), (Lagrange.nodal (Z.erase ((y l : ℂˣ) : ℂ)) id).eval ((y l : ℂˣ) : ℂ) ≠ 0 := by
    intro l
    rw [Lagrange.eval_nodal, Finset.prod_ne_zero_iff]
    intro a ha
    exact sub_ne_zero.2 (Finset.ne_of_mem_erase ha).symm
  have hdg : ∀ l, (derivative g).eval ((y l : ℂˣ) : ℂ) ≠ 0 := by
    intro l
    have := Lagrange.eval_nodal_derivative_eval_node_eq (s := Z) (v := id) (i := ((y l : ℂˣ) : ℂ)) (hmem l)
    simp only [id] at this
    rw [hg, this]; exact hne l
  set lam : Fin n → ℂ := fun l => (l : ℕ) / ((derivative g).eval ((y l : ℂˣ) : ℂ) * y l) with hlam
  set w : LA n := ∑ l, lam l • PolynomialAtLaurentCoordinate g l with hw
  set u : LA n := ∏ i, aeval (LaurentCoordinate i) (Lagrange.nodal (Z.erase ((y i : ℂˣ) : ℂ)) id) with hu
  have hwI : w ∈ EvalConjugateIdeal n g := Ideal.sum_mem _ fun l _ =>
    Submodule.smul_of_tower_mem _ _ (Ideal.subset_span (Or.inl ⟨l, rfl⟩))
  have hevw : ∀ v : Fin n → ℂˣ, (∀ i, g.eval ((v i : ℂˣ) : ℂ) = 0) → laurentEvaluation₂ v w = 0 := fun v hv => by
    simp [hw, map_sum, evl_Gp_eq_eval, hv]
  have hevu : ∀ v : Fin n → ℂˣ, laurentEvaluation₂ v u =
      ∏ i, (Lagrange.nodal (Z.erase ((y i : ℂˣ) : ℂ)) id).eval ((v i : ℂˣ) : ℂ) := fun v => by
    rw [hu, map_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [← aeval_algHom_apply, evl_Xp_eq_coe, coe_aeval_eq_eval]
  have hDw : ∀ i i' : Fin n, i ≠ i' → laurentEvaluation₂ y (MonomialDerivation (phi i i') w) ≠ 0 := by
    intro i i' hi
    have e : laurentEvaluation₂ y (MonomialDerivation (phi i i') w) = ((i : ℕ) : ℂ) - ((i' : ℕ) : ℂ) := by
      simp only [hw, map_sum, Derivation.map_smul, map_smul, evl_Dv_Gp_eq_derivative_eval_mul, smul_eq_mul, phi_apply, hlam]
      have : ∀ l : Fin n, ((l : ℕ) : ℂ) / ((derivative g).eval ((y l : ℂˣ) : ℂ) * y l) *
          ((derivative g).eval ((y l : ℂˣ) : ℂ) * ((((Pi.single l 1 : Fin n → ℤ) i - (Pi.single l 1 : Fin n → ℤ) i' : ℤ) : ℂ) * y l)) =
          ((l : ℕ) : ℂ) * ((((Pi.single l 1 : Fin n → ℤ) i - (Pi.single l 1 : Fin n → ℤ) i' : ℤ) : ℂ)) := fun l => by
        have h1 := hdg l
        have h2 := (y l).ne_zero
        field_simp
      simp only [this]
      simp [Pi.single_apply, mul_sub, Finset.sum_sub_distrib]
    rw [e, sub_ne_zero]
    intro h
    exact hi (Fin.ext (by exact_mod_cast h))
  set l0 := ops (ThickWallFactors n C) with hl0
  set h0 : LA n := w ^ l0.length * u with hh0
  have hh : h0 ∈ EvalConjugateIdeal n g ^ l0.length := Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hwI _)
  have key := core (ev := fun j => laurentEvaluation₂ (x j)) (s := s) (I := EvalConjugateIdeal n g) (b := b) (p := p) hc hp1 overlap_one_tmul_smul hb hB
    l0 hD hzero hh
  have hsy : ∀ j, x j = y → s j = 0 := by
    intro j hj
    obtain ⟨M, _, hM⟩ := hid _ _ (Wg_mem_Ig_pow_two_mul_factorial g)
    have h1 := hM j
    have h2 : tv g (x j) = 0 := by simp [tv, hj, hgy]
    simp only [h2] at h1
    rw [zero_pow (by omega), mul_zero, ← hwM] at h1
    have : wv g (x j) = 0 := le_antisymm h1 (zero_le_wv g _)
    simp [hsdef, this]
  have hsz : ∀ j, s j = 0 → ∀ i, g.eval ((x j i : ℂˣ) : ℂ) = 0 := by
    intro j hj i
    have h1 : wv g (x j) = 0 := by
      rcases mul_eq_zero.1 hj with h | h
      · exact absurd h hδ.ne'
      · exact h
    have h2 := peakAuxiliaryValue_pow_le g (x j)
    rw [h1, mul_zero] at h2
    have h3 : tv g (x j) = 0 :=
      pow_eq_zero_iff (by omega) |>.1 (le_antisymm h2 (pow_nonneg (peakAuxiliaryValue_nonneg g _) _))
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => norm_nonneg _)).1 h3 i (Finset.mem_univ i)
    exact norm_eq_zero.1 h4
  set κ := laurentEvaluation₂ y (Pop l0 h0) with hκ
  have hκ0 : κ ≠ 0 := by
    rw [hκ, hh0, ev_pop _ _ (hevw y hgy)]
    refine mul_ne_zero (mul_ne_zero (by exact_mod_cast (Nat.factorial_pos _).ne') ?_) ?_
    · refine List.prod_ne_zero fun h0' => ?_
      obtain ⟨t', ht', e⟩ := List.mem_map.1 h0'
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ht'
      obtain ⟨i, i', hi, e1⟩ := Lst_ne ht
      simp only [e1] at e
      exact hDw i i' hi e
    · rw [hevu, Finset.prod_ne_zero_iff]
      exact fun i _ => hne i
  have e : ∀ j, (if s j = 0 then c j * laurentEvaluation₂ (x j) (Pop l0 h0) else 0) = (if x j = y then c j else 0) * κ := by
    intro j
    by_cases hj : x j = y
    · simp [hj, hsy j hj, hκ]
    · rw [if_neg hj, zero_mul]
      by_cases h : s j = 0
      · rw [if_pos h, hh0, ev_pop _ _ (hevw _ (hsz j h))]
        have : laurentEvaluation₂ (x j) u = 0 := by
          obtain ⟨i, hi⟩ : ∃ i, x j i ≠ y i := by
            by_contra hc'
            push Not at hc'
            exact hj (funext hc')
          rw [hevu]
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          have h1 := hsz j h i
          rw [hg, Lagrange.eval_nodal, Finset.prod_eq_zero_iff] at h1
          obtain ⟨a, ha, e2⟩ := h1
          have e3 : ((x j i : ℂˣ) : ℂ) = a := sub_eq_zero.1 e2
          have : ((x j i : ℂˣ) : ℂ) ∈ Z.erase ((y i : ℂˣ) : ℂ) :=
            Finset.mem_erase.2 ⟨fun e4 => hi (Units.ext e4), e3 ▸ ha⟩
          exact Lagrange.eval_nodal_at_node (s := Z.erase ((y i : ℂˣ) : ℂ)) (v := id) this
        simp [this]
      · rw [if_neg h]
  simp only [e] at key
  rw [tsum_mul_right] at key
  exact (mul_eq_zero.1 key).resolve_right hκ0

end PeakElementPowers

theorem atom1 : AtomicMeasureVanishing := by
  classical
  intro n C ι c x R hR hc hx hz y
  have hs : Summable fun j => if x j = y then c j else 0 := by
    refine Summable.of_norm_bounded hc fun j => ?_
    split_ifs <;> simp
  by_cases hy : ∃ j0, x j0 = y
  · obtain ⟨j0, rfl⟩ := hy
    have hne : ∀ j i, x j i ≠ 0 := fun j i h => by
      have h1 := ((hx j).2 i).1
      rw [h, norm_zero] at h1
      exact absurd h1 (not_le.2 (inv_pos.2 hR))
    set U : ι → Fin n → ℂˣ := fun j i => Units.mk0 (x j i) (hne j i) with hU
    have e := PeakElementPowers.atom1U C c U R hR hc (fun j => (hx j).1) (fun j i => (hx j).2 i) (fun a ha => hz a ha) j0
    have hUx : ∀ j, U j = U j0 ↔ x j = x j0 := fun j => by
      constructor
      · intro h; funext i; exact congrArg (fun v : ℂˣ => (v : ℂ)) (congrFun h i)
      · intro h; funext i; exact Units.ext (congrFun h i)
    simp only [hUx] at e
    have h7 := hs.hasSum
    rwa [e] at h7
  · push Not at hy
    simp [hy]

end TotallyRealFunctoriality
end
end
section
open Filter Topology
noncomputable section
namespace TotallyRealFunctoriality
namespace PeakElementPowers
variable {T : Type} [Fintype T] {n : ℕ}

def IsOffThickWalls (C : ℕ) (a : Fin n → ℤ) : Prop := ∀ i i', i ≠ i' → (C : ℤ) ≤ |a i - a i'|
def LaurentMonomialEval (z : Fin n → ℂ) (a : Fin n → ℤ) : ℂ := ∏ i, z i ^ a i

lemma norm_Fu_le_prod {R : ℝ} (hR : 0 < R) (z : Fin n → ℂ) (hz : ∀ i, R⁻¹ ≤ ‖z i‖ ∧ ‖z i‖ ≤ R) (a : Fin n → ℤ) :
    ‖LaurentMonomialEval z a‖ ≤ ∏ i, (R ^ a i + R ^ (-a i)) := by
  rw [LaurentMonomialEval, norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [norm_zpow]
  exact zpow_bd hR (hz i).1 (hz i).2 _

open Classical in
lemma prod_laurentMonomialEval_update {G : Type} (x : G → T → Fin n → ℂ) (S : Finset T) {v : T} (hv : v ∉ S) (a : T → Fin n → ℤ)
    (b : Fin n → ℤ) (j : G) :
    ∏ u, (if u ∈ S then 1 else LaurentMonomialEval (x j u) (Function.update a v b u)) =
      (∏ u, (if u ∈ insert v S then 1 else LaurentMonomialEval (x j u) (a u))) * LaurentMonomialEval (x j v) b := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v),
    ← Finset.mul_prod_erase Finset.univ (fun u => if u ∈ insert v S then 1 else LaurentMonomialEval (x j u) (a u)) (Finset.mem_univ v)]
  simp only [hv, if_false, Function.update_self, Finset.mem_insert, true_or, if_true, one_mul]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun u hu => ?_
  have hu' : u ≠ v := Finset.ne_of_mem_erase hu
  simp [hu', Function.update_of_ne hu']

theorem multi (C : ℕ) {G : Type} (d : G → ℂ) (x : G → T → Fin n → ℂ) (R : ℝ) (hR : 0 < R)
    (hd : Summable fun j => ‖d j‖) (hs : ∀ j u, IsConjInvSymmetric (x j u))
    (hb : ∀ j u i, R⁻¹ ≤ ‖x j u i‖ ∧ ‖x j u i‖ ≤ R)
    (hz : ∀ a : T → Fin n → ℤ, (∀ u, IsOffThickWalls C (a u)) → HasSum (fun j => d j * ∏ u, LaurentMonomialEval (x j u) (a u)) 0)
    (y : T → Fin n → ℂ) : HasSum (fun j => if ∀ u, x j u = y u then d j else 0) 0 := by
  classical
  have P : ∀ S : Finset T, ∀ a : T → Fin n → ℤ, (∀ u, IsOffThickWalls C (a u)) →
      HasSum (fun j => (if ∀ u ∈ S, x j u = y u then d j else 0) *
        ∏ u, (if u ∈ S then 1 else LaurentMonomialEval (x j u) (a u))) 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro a ha; simpa using hz a ha
    | insert v S hv ih =>
      intro a ha
      set c : G → ℂ := fun j => (if ∀ u ∈ S, x j u = y u then d j else 0) *
        ∏ u, (if u ∈ insert v S then 1 else LaurentMonomialEval (x j u) (a u)) with hcdef
      have hcs : Summable fun j => ‖c j‖ := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
          (hd.mul_right (∏ u, (1 + ∏ i, (R ^ a u i + R ^ (-a u i)))))
        rw [hcdef, norm_mul, norm_prod]
        have h1 : ‖if ∀ u ∈ S, x j u = y u then d j else 0‖ ≤ ‖d j‖ := by split_ifs <;> simp
        refine mul_le_mul h1 (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun u _ => ?_)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)
        have h2 : 0 ≤ ∏ i, (R ^ a u i + R ^ (-a u i)) := Finset.prod_nonneg fun i _ => by positivity
        split_ifs
        · simpa using h2
        · have := norm_Fu_le_prod hR (x j u) (hb j u) (a u)
          linarith
      have h1 := atom1 n C G c (fun j => x j v) R hR hcs (fun j => ⟨hs j v, hb j v⟩) (fun b hb' => by
        have h2 := ih (Function.update a v b) (fun u => by
          by_cases e : u = v
          · subst e; rw [Function.update_self]; exact hb'
          · simpa [Function.update_of_ne e] using ha u)
        have e2 : ∀ j, c j * ∏ i, x j v i ^ b i = (if ∀ u ∈ S, x j u = y u then d j else 0) *
            ∏ u, (if u ∈ S then 1 else LaurentMonomialEval (x j u) (Function.update a v b u)) := fun j => by
          rw [prod_laurentMonomialEval_update x S hv a b j, hcdef, mul_assoc]; rfl
        simp only [e2]
        exact h2) (y v)
      have e3 : (fun j => (if ∀ u ∈ insert v S, x j u = y u then d j else 0) *
          ∏ u, (if u ∈ insert v S then 1 else LaurentMonomialEval (x j u) (a u))) = fun j => if x j v = y v then c j else 0 := by
        funext j
        by_cases e : x j v = y v
        · have : (∀ u ∈ insert v S, x j u = y u) ↔ ∀ u ∈ S, x j u = y u := by simp [e]
          simp only [this, e, if_true, hcdef]
        · have : ¬ ∀ u ∈ insert v S, x j u = y u := fun h => e (h v (by simp))
          simp [this, e]
      rw [e3]
      exact h1
  have := P Finset.univ (fun _ i => (C : ℤ) * ((i : ℕ) : ℤ)) (fun u i i' hi => by
    have h1 : ((i : ℕ) : ℤ) - ((i' : ℕ) : ℤ) ≠ 0 := by
      intro h
      exact hi (Fin.ext (by omega))
    have h2 : 1 ≤ |((i : ℕ) : ℤ) - ((i' : ℕ) : ℤ)| := Int.one_le_abs h1
    rw [← mul_sub, abs_mul, Nat.abs_cast]
    nlinarith [Int.natCast_nonneg C])
  simpa using this

lemma multiset_sum_map_sub_mul {X : Type*} (s : Multiset X) (f g h : X → ℂ) (κ : ℂ) (e : ∀ α ∈ s, h α = f α - κ * g α) :
    (s.map h).sum = (s.map f).sum - κ * (s.map g).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [ih fun α hα => e α (by simp [hα]), e a (by simp)]
    ring

lemma Fu_add_single_eq_mul (α : Fin n → ℂ) (hα : ∀ i, α i ≠ 0) (b : Fin n → ℤ) (i1 : Fin n) :
    LaurentMonomialEval α (b + Pi.single i1 1) = α i1 * LaurentMonomialEval α b := by
  have : ∀ i, α i ^ (b + Pi.single i1 1 : Fin n → ℤ) i = α i ^ b i * α i ^ (Pi.single i1 1 : Fin n → ℤ) i := fun i => by
    rw [Pi.add_apply, zpow_add₀ (hα i)]
  have e : ∏ i, α i ^ (Pi.single i1 1 : Fin n → ℤ) i = α i1 := by
    rw [Finset.prod_eq_single i1 (fun l _ hl => by simp [hl]) (by simp)]
    simp
  simp only [LaurentMonomialEval, this, Finset.prod_mul_distrib]
  rw [e, mul_comm]

def Phi {ι : Type} (c : ι → ℂ) (M : ι → T → Multiset (Fin n → ℂ)) (W : T → (Fin n → ℂ) → ℂ) (j : ι)
    (a : T → Fin n → ℤ) : ℂ := c j * ∏ u, ((M j u).map fun α => W u α * LaurentMonomialEval α (a u)).sum

def IsDeepInCone (D : ℕ) (a : T → Fin n → ℤ) : Prop := ∀ u i i', i < i' → a u i' + D < a u i

open Classical in
lemma isDeepInCone_update_add_single {D : ℕ} {a : T → Fin n → ℤ} (ha : IsDeepInCone (D + 1) a) (v : T) (i1 : Fin n) :
    IsDeepInCone D (Function.update a v (a v + Pi.single i1 1)) := by
  intro u i i' hi
  have h := ha u i i' hi
  push_cast at h
  by_cases e : u = v
  · subst e
    have h0 : ∀ l, (0 : ℤ) ≤ (Pi.single i1 1 : Fin n → ℤ) l ∧ (Pi.single i1 1 : Fin n → ℤ) l ≤ 1 := fun l => by
      by_cases hl : l = i1
      · subst hl; simp
      · simp [hl]
    have h1 := h0 i
    have h2 := h0 i'
    simp only [Function.update_self, Pi.add_apply]
    omega
  · simp only [Function.update_of_ne e]
    omega

lemma shift {ι : Type} {c : ι → ℂ} {M : ι → T → Multiset (Fin n → ℂ)}
    (hne : ∀ j u, ∀ α ∈ M j u, ∀ i, α i ≠ 0) (D : ℕ) (W W' : T → (Fin n → ℂ) → ℂ) (v : T) (i1 i2 : Fin n) (κ : ℂ)
    (h1 : ∀ α, W' v α = W v α * (α i1 - κ * α i2)) (h2 : ∀ u, u ≠ v → W' u = W u)
    (hz : ∀ a, IsDeepInCone D a → HasSum (fun j => Phi c M W j a) 0) :
    ∀ a, IsDeepInCone (D + 1) a → HasSum (fun j => Phi c M W' j a) 0 := by
  classical
  intro a ha
  set a1 := Function.update a v (a v + Pi.single i1 1) with ha1
  set a2 := Function.update a v (a v + Pi.single i2 1) with ha2
  have h3 := (hz a1 (isDeepInCone_update_add_single ha v i1)).sub ((hz a2 (isDeepInCone_update_add_single ha v i2)).mul_left κ)
  simp only [mul_zero, sub_zero] at h3
  have e : (fun j => Phi c M W' j a) = fun j => Phi c M W j a1 - κ * Phi c M W j a2 := by
    funext j
    simp only [Phi]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v),
      ← Finset.mul_prod_erase Finset.univ (fun u => ((M j u).map fun α => W u α * LaurentMonomialEval α (a1 u)).sum) (Finset.mem_univ v),
      ← Finset.mul_prod_erase Finset.univ (fun u => ((M j u).map fun α => W u α * LaurentMonomialEval α (a2 u)).sum) (Finset.mem_univ v)]
    have e1 : ∏ u ∈ Finset.univ.erase v, ((M j u).map fun α => W u α * LaurentMonomialEval α (a1 u)).sum =
        ∏ u ∈ Finset.univ.erase v, ((M j u).map fun α => W' u α * LaurentMonomialEval α (a u)).sum :=
      Finset.prod_congr rfl fun u hu => by
        have hu' := Finset.ne_of_mem_erase hu
        simp [ha1, Function.update_of_ne hu', h2 u hu']
    have e2 : ∏ u ∈ Finset.univ.erase v, ((M j u).map fun α => W u α * LaurentMonomialEval α (a2 u)).sum =
        ∏ u ∈ Finset.univ.erase v, ((M j u).map fun α => W' u α * LaurentMonomialEval α (a u)).sum :=
      Finset.prod_congr rfl fun u hu => by
        have hu' := Finset.ne_of_mem_erase hu
        simp [ha2, Function.update_of_ne hu', h2 u hu']
    rw [e1, e2]
    have e3 := multiset_sum_map_sub_mul (M j v) (fun α => W v α * LaurentMonomialEval α (a1 v)) (fun α => W v α * LaurentMonomialEval α (a2 v))
      (fun α => W' v α * LaurentMonomialEval α (a v)) κ (fun α hα => by
        simp only [ha1, ha2, Function.update_self]
        rw [Fu_add_single_eq_mul α (hne j v α hα), Fu_add_single_eq_mul α (hne j v α hα), h1]
        ring)
    rw [e3]
    ring
  rw [e]
  exact h3

open Classical in
def TripleFactorProduct (q : T → ℝ) (s : Finset (T × Fin n × Fin n)) (u : T) (α : Fin n → ℂ) : ℂ :=
  ∏ t ∈ s, (if t.1 = u then α t.2.1 - (q u : ℂ) * α t.2.2 else 1)

lemma shift_all {ι : Type} {c : ι → ℂ} {M : ι → T → Multiset (Fin n → ℂ)} (q : T → ℝ)
    (hne : ∀ j u, ∀ α ∈ M j u, ∀ i, α i ≠ 0)
    (hz : ∀ a, IsDeepInCone 0 a → HasSum (fun j => Phi c M (fun _ _ => 1) j a) 0) (s : Finset (T × Fin n × Fin n)) :
    ∀ a, IsDeepInCone s.card a → HasSum (fun j => Phi c M (TripleFactorProduct q s) j a) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : (TripleFactorProduct q ∅ : T → (Fin n → ℂ) → ℂ) = fun _ _ => 1 := by funext u α; simp [TripleFactorProduct]
    rw [this]; simpa using hz
  | insert t s ht ih =>
    rw [Finset.card_insert_of_notMem ht]
    refine shift hne _ (TripleFactorProduct q s) _ t.1 t.2.1 t.2.2 (q t.1) (fun α => ?_) (fun u hu => ?_) ih
    · simp only [TripleFactorProduct]
      rw [Finset.prod_insert ht, if_pos rfl, mul_comm]
    · funext α
      simp only [TripleFactorProduct]
      rw [Finset.prod_insert ht, if_neg (Ne.symm hu), one_mul]

end PeakElementPowers
end TotallyRealFunctoriality
end
end
section
open Filter Topology
noncomputable section
namespace TotallyRealFunctoriality
namespace PeakElementPowers
variable {T : Type} [Fintype T] {n : ℕ}

lemma map_eqv {X Y : Type*} [Fintype X] (e : X ≃ X) (f : X → Y) :
    (Finset.univ.val.map fun i => f (e i)) = Finset.univ.val.map f := by
  have h : (Finset.univ.val.map e) = (Finset.univ : Finset X).val := by
    simpa using congrArg Finset.val (Finset.map_univ_equiv e)
  have h2 := congrArg (Multiset.map f) h
  rw [Multiset.map_map] at h2
  exact h2

lemma orbitPoly_comp_perm (x : Fin n → ℂ) (w : Equiv.Perm (Fin n)) : permutationOrbit (x ∘ w) = permutationOrbit x := by
  have := map_eqv (Equiv.mulLeft w) (fun w' : Equiv.Perm (Fin n) => x ∘ w')
  exact this

lemma symU_comp_perm {x : Fin n → ℂ} (h : IsConjInvSymmetric x) (w : Equiv.Perm (Fin n)) : IsConjInvSymmetric (x ∘ w) := by
  have h1 := map_eqv w (fun i => starRingEnd ℂ (x i))
  have h2 := map_eqv w (fun i => (x i)⁻¹)
  simp only [IsConjInvSymmetric, Function.comp] at h ⊢
  rw [h1, h2, h]

lemma Wq_comp_perm (q : T → ℝ) (u : T) (α : Fin n → ℂ) (w : Equiv.Perm (Fin n)) :
    TripleFactorProduct q Finset.univ u (α ∘ w) = TripleFactorProduct q Finset.univ u α := by
  classical
  exact Fintype.prod_equiv ((Equiv.refl T).prodCongr (w.prodCongr w)) _ _ fun t => by simp

lemma Wq_eq_zero_of_not_Unl (q : T → ℝ) (u : T) {α : Fin n → ℂ} (h : ¬ SimpleTraceFormula.IsUnlinkedParameter (q u) α) : TripleFactorProduct q Finset.univ u α = 0 := by
  classical
  simp only [SimpleTraceFormula.IsUnlinkedParameter] at h
  push Not at h
  obtain ⟨i, j, e⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ (u, i, j)) (by simp [e])

lemma Wq_ne_zero_of_Unl (q : T → ℝ) (u : T) {α : Fin n → ℂ} (h : SimpleTraceFormula.IsUnlinkedParameter (q u) α) : TripleFactorProduct q Finset.univ u α ≠ 0 := by
  classical
  refine Finset.prod_ne_zero_iff.2 fun t _ => ?_
  split_ifs with e
  · subst e; exact sub_ne_zero.2 (h _ _)
  · exact one_ne_zero

lemma norm_Wq_le_prod (q : T → ℝ) (u : T) {R : ℝ} (hR : 0 < R) {α : Fin n → ℂ} (h : ∀ i, ‖α i‖ ≤ R) :
    ‖TripleFactorProduct q Finset.univ u α‖ ≤ ∏ _t : T × Fin n × Fin n, (1 + R + |q u| * R) := by
  classical
  rw [TripleFactorProduct, norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun t _ => ?_
  have hq : 0 ≤ |q u| * R := by positivity
  split_ifs
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have := h t.2.1
    have : |q u| * ‖α t.2.2‖ ≤ |q u| * R := by gcongr; exact h _
    linarith
  · simp; linarith

def SymmetrizedMonomialProduct (x : T → Fin n → ℂ) (a : T → Fin n → ℤ) : ℂ :=
  ∏ u, ∑ w : Equiv.Perm (Fin n), LaurentMonomialEval (x u ∘ w) (a u)

lemma symmetrizedMonomialProduct_comp_perm (x : T → Fin n → ℂ) (a : T → Fin n → ℤ) (π : T → Equiv.Perm (Fin n)) :
    SymmetrizedMonomialProduct x (fun u => a u ∘ π u) = SymmetrizedMonomialProduct x a := by
  refine Finset.prod_congr rfl fun u _ => ?_
  refine Fintype.sum_equiv (Equiv.mulRight (π u)⁻¹) _ _ fun w => ?_
  refine Fintype.prod_equiv (π u) _ _ fun i => ?_
  simp

lemma sort_deep {N : ℕ} {a : T → Fin n → ℤ} (h : ∀ u, IsOffThickWalls (N + 1) (a u)) :
    ∃ π : T → Equiv.Perm (Fin n), IsDeepInCone N fun u => a u ∘ π u := by
  refine ⟨fun u => Tuple.sort fun i => -a u i, fun u i i' hi => ?_⟩
  have h1 := Tuple.monotone_sort (fun i => -a u i) hi.le
  have h2 := h u _ _ ((Tuple.sort fun i => -a u i).injective.ne hi.ne)
  simp only [Function.comp] at h1 ⊢
  rw [abs_of_nonneg (by omega)] at h2
  push_cast at h2
  omega

lemma sum_prod_fin {G F : Type} [Fintype F] {e : G → ℂ} (h : Summable fun j => ‖e j‖) :
    Summable fun p : G × F => ‖e p.1‖ := by
  have := Summable.mul_of_nonneg h (summable_of_finite_support (Set.toFinite _) : Summable fun _ : F => (1 : ℝ))
    (fun _ => norm_nonneg _) (fun _ => zero_le_one)
  simpa using this

end PeakElementPowers
end TotallyRealFunctoriality
end
end
section
open Filter Topology
noncomputable section
namespace TotallyRealFunctoriality
namespace PeakElementPowers
variable {T : Type} [Fintype T] {n : ℕ}

open Classical in
lemma fib_step {G : Type} (e : G → ℂ) (x : G → T → Fin n → ℂ) (R : ℝ) (hR : 0 < R)
    (he : Summable fun j => ‖e j‖) (hs : ∀ j u, IsConjInvSymmetric (x j u)) (hb : ∀ j u i, R⁻¹ ≤ ‖x j u i‖ ∧ ‖x j u i‖ ≤ R)
    (C : ℕ) (h3 : ∀ a : T → Fin n → ℤ, (∀ u, IsOffThickWalls C (a u)) → HasSum (fun j => e j * SymmetrizedMonomialProduct (x j) a) 0)
    (y : T → Fin n → ℂ) :
    HasSum (fun j => ∑ w : T → Equiv.Perm (Fin n), (if ∀ u, x j u ∘ w u = y u then e j else 0)) 0 := by
  have hd : Summable fun h : G × (T → Equiv.Perm (Fin n)) => ‖e h.1‖ := sum_prod_fin he
  have hXb : ∀ (h : G × (T → Equiv.Perm (Fin n))) u i, R⁻¹ ≤ ‖(x h.1 u ∘ h.2 u) i‖ ∧ ‖(x h.1 u ∘ h.2 u) i‖ ≤ R :=
    fun h u i => hb h.1 u _
  have hz' : ∀ a : T → Fin n → ℤ, (∀ u, IsOffThickWalls C (a u)) →
      HasSum (fun h : G × (T → Equiv.Perm (Fin n)) => e h.1 * ∏ u, LaurentMonomialEval (x h.1 u ∘ h.2 u) (a u)) 0 := by
    intro a ha
    have hsm : Summable fun h : G × (T → Equiv.Perm (Fin n)) => e h.1 * ∏ u, LaurentMonomialEval (x h.1 u ∘ h.2 u) (a u) := by
      refine Summable.of_norm_bounded (hd.mul_right (∏ u, ∏ i, (R ^ a u i + R ^ (-a u i)))) fun h => ?_
      rw [norm_mul, norm_prod]
      exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        fun u _ => norm_Fu_le_prod hR _ (hXb h u) _) (norm_nonneg _)
    have h4 := hsm.hasSum
    have h5 := h4.prod_fiberwise (g := fun j => e j * SymmetrizedMonomialProduct (x j) a) (fun j => by
      have := hasSum_fintype (fun w : T → Equiv.Perm (Fin n) => e j * ∏ u, LaurentMonomialEval (x j u ∘ w u) (a u))
      convert this using 1
      simp only [SymmetrizedMonomialProduct]
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum])
    rw [h5.unique (h3 a ha)] at h4
    exact h4
  have h5 := multi C (fun h : G × (T → Equiv.Perm (Fin n)) => e h.1) (fun h u => x h.1 u ∘ h.2 u) R hR hd
    (fun h u => symU_comp_perm (hs h.1 u) _) hXb hz' y
  exact h5.prod_fiberwise (fun j => hasSum_fintype _)

open Classical in
def K0 (y : T → Fin n → ℂ) : ℂ :=
  ∑ s : T → Equiv.Perm (Fin n), (if ∀ u, y u ∘ s u = y u then (1 : ℂ) else 0)

lemma K0_ne (y : T → Fin n → ℂ) : K0 y ≠ 0 := by
  classical
  rw [K0, Finset.sum_boole]
  have : (Finset.univ.filter fun s : T → Equiv.Perm (Fin n) => ∀ u, y u ∘ s u = y u).Nonempty :=
    ⟨1, by simp⟩
  exact_mod_cast (Finset.card_pos.2 this).ne'

open Classical in
lemma fib_val (x y : T → Fin n → ℂ) (e : ℂ) :
    ∑ w : T → Equiv.Perm (Fin n), (if ∀ u, x u ∘ w u = y u then e else 0) =
      (if ∀ u, permutationOrbit (x u) = permutationOrbit (y u) then e else 0) * K0 y := by
  by_cases hj : ∀ u, permutationOrbit (x u) = permutationOrbit (y u)
  · have hex : ∀ u, ∃ w : Equiv.Perm (Fin n), x u ∘ w = y u := fun u => by
      have : y u ∈ permutationOrbit (x u) := by
        rw [hj u]
        exact Multiset.mem_map.2 ⟨1, Finset.mem_univ_val _, by simp⟩
      obtain ⟨w, _, e⟩ := Multiset.mem_map.1 this
      exact ⟨w, e⟩
    choose w0 hw0 using hex
    rw [if_pos hj]
    have e1 := Fintype.sum_equiv (Equiv.mulLeft w0)
      (fun s => if ∀ u, x u ∘ (w0 * s) u = y u then e else 0)
      (fun w => if ∀ u, x u ∘ w u = y u then e else 0) (fun _ => rfl)
    rw [← e1, K0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have : (∀ u, x u ∘ (w0 * s) u = y u) ↔ ∀ u, y u ∘ s u = y u := by
      refine forall_congr' fun u => ?_
      have : x u ∘ (w0 * s) u = y u ∘ s u := by
        rw [← hw0 u]; rfl
      rw [this]
    simp only [this, mul_ite, mul_one, mul_zero]
  · rw [if_neg hj, zero_mul]
    refine Finset.sum_eq_zero fun w _ => if_neg fun h => hj fun u => ?_
    rw [← h u]
    exact (orbitPoly_comp_perm (x u) (w u)).symm

end PeakElementPowers

open PeakElementPowers in
theorem atom : Atom := by
  classical
  intro T _ n ι c M q good x R hR hsum hne hg hbad hz y hy
  have h0 : ∀ a, IsDeepInCone 0 a → HasSum (fun j => Phi c M (fun _ _ => 1) j a) 0 := by
    intro a ha
    have hs : ∀ u, StrictAnti (a u) := fun u i i' hi => by
      have := ha u i i' hi
      simpa using this
    simpa [Phi, LaurentMonomialEval] using hz a hs
  have h1 := shift_all q hne h0 Finset.univ
  have hbad0 : ∀ j, ¬ good j → ∀ a, Phi c M (TripleFactorProduct q Finset.univ) j a = 0 := by
    intro j hj a
    obtain ⟨v, hv⟩ := hbad j hj
    simp only [Phi]
    rw [Finset.prod_eq_zero (Finset.mem_univ v), mul_zero]
    refine Multiset.sum_eq_zero fun z hz' => ?_
    obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 hz'
    rw [Wq_eq_zero_of_not_Unl q v (hv α hα), zero_mul]
  have hgood : ∀ (j : {j // good j}) a, Phi c M (TripleFactorProduct q Finset.univ) j a =
      (c j * ∏ u, TripleFactorProduct q Finset.univ u (x j u)) * SymmetrizedMonomialProduct (x j) a := by
    intro j a
    simp only [Phi, SymmetrizedMonomialProduct]
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [(hg j j.2 u).1, permutationOrbit, Multiset.map_map, Finset.mul_sum, ← Finset.sum_eq_multiset_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [Function.comp_def]
    congr 1
    exact Wq_comp_perm q u (x j u) w
  have hsup : ∀ a, Function.support (fun j => Phi c M (TripleFactorProduct q Finset.univ) j a) ⊆ {j | good j} := fun a j hj => by
    by_contra h
    exact hj (hbad0 j h a)
  have h2 : ∀ a, IsDeepInCone (Finset.univ : Finset (T × Fin n × Fin n)).card a →
      HasSum (fun j : {j // good j} => (c j * ∏ u, TripleFactorProduct q Finset.univ u (x j u)) * SymmetrizedMonomialProduct (x j) a) 0 := by
    intro a ha
    have h3 := (hasSum_subtype_iff_of_support_subset (hsup a)).2 (h1 a ha)
    have e : (fun j : {j // good j} => (c j * ∏ u, TripleFactorProduct q Finset.univ u (x j u)) * SymmetrizedMonomialProduct (x j) a) =
        (fun j => Phi c M (TripleFactorProduct q Finset.univ) j a) ∘ ((↑) : {j | good j} → ι) :=
      funext fun j => (hgood j a).symm
    rw [e]
    exact h3
  have hxb : ∀ (j : {j // good j}) u i, R⁻¹ ≤ ‖x j u i‖ ∧ ‖x j u i‖ ≤ R := fun j u i => (hg j j.2 u).2.2 i
  have hc' : Summable fun j : {j // good j} => ‖c j * ∏ u, TripleFactorProduct q Finset.univ u (x j u)‖ := by
    have hs0 : Summable fun j : {j // good j} => ‖c j‖ := by
      have := hsum.subtype {j | good j}
      refine this.congr fun j => ?_
      have hj : good j.1 := j.2
      simp [hj]
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
      (hs0.mul_right (∏ u, ∏ _t : T × Fin n × Fin n, (1 + R + |q u| * R)))
    simp only [norm_mul, norm_prod]
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      fun u _ => norm_Wq_le_prod q u hR (α := x j u) fun i => (hxb j u i).2) (norm_nonneg _)
  have h3 : ∀ a : T → Fin n → ℤ, (∀ u, IsOffThickWalls ((Finset.univ : Finset (T × Fin n × Fin n)).card + 1) (a u)) →
      HasSum (fun j : {j // good j} => (c j * ∏ u, TripleFactorProduct q Finset.univ u (x j u)) * SymmetrizedMonomialProduct (x j) a) 0 := by
    intro a ha
    obtain ⟨π, hπ⟩ := sort_deep ha
    have := h2 _ hπ
    simpa only [symmetrizedMonomialProduct_comp_perm] using this
  have h6 := fib_step (fun j : {j // good j} => c j * ∏ u, TripleFactorProduct q Finset.univ u (x j u)) (fun j => x j) R hR hc'
    (fun j u => (hg j j.2 u).2.1) hxb _ h3 y
  simp only [fib_val] at h6
  have hWne : (∏ u, TripleFactorProduct q Finset.univ u (y u)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun u _ => Wq_ne_zero_of_Unl q u (hy u)
  have hKne : (∏ u, TripleFactorProduct q Finset.univ u (y u)) * K0 y ≠ 0 := mul_ne_zero hWne (K0_ne y)
  have e6 : ∀ j : {j // good j}, (if ∀ u, permutationOrbit (x j u) = permutationOrbit (y u) then c j * ∏ u, TripleFactorProduct q Finset.univ u (x j u) else 0) * K0 y =
      (if ∀ u, permutationOrbit (x j u) = permutationOrbit (y u) then c j else 0) * ((∏ u, TripleFactorProduct q Finset.univ u (y u)) * K0 y) := by
    intro j
    by_cases hj : ∀ u, permutationOrbit (x j u) = permutationOrbit (y u)
    · rw [if_pos hj, if_pos hj, mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun u _ => ?_
      have : y u ∈ permutationOrbit (x j u) := by
        rw [hj u]
        exact Multiset.mem_map.2 ⟨1, Finset.mem_univ_val _, by simp⟩
      obtain ⟨w, _, e⟩ := Multiset.mem_map.1 this
      rw [← e]
      exact (Wq_comp_perm q u (x j u) w).symm
    · simp [hj]
  simp only [e6] at h6
  have h7 : HasSum (fun j : {j // good j} => if ∀ u, permutationOrbit (x j u) = permutationOrbit (y u) then c j else 0) 0 :=
    (hasSum_mul_right_iff hKne).1 (by simpa using h6)
  have hsup2 : Function.support (fun j => if good j ∧ ∀ u, permutationOrbit (x j u) = permutationOrbit (y u) then c j else 0) ⊆
      {j | good j} := fun j hj => by
    by_contra h
    exact hj (if_neg fun e => h e.1)
  refine (hasSum_subtype_iff_of_support_subset hsup2).1 ?_
  have e : ((fun j => if good j ∧ ∀ u, permutationOrbit (x j u) = permutationOrbit (y u) then c j else 0) ∘ ((↑) : {j | good j} → ι)) =
      fun j : {j // good j} => if ∀ u, permutationOrbit (x j u) = permutationOrbit (y u) then c j else 0 := by
    funext j
    have hj : good j.1 := j.2
    simp [hj]
  rw [e]
  exact h7
end TotallyRealFunctoriality
end
end
