import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part24
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part07

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.L
open ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G PowerSeries
open ProPGrothendieck.CurveTowers.C (isClosedUnderDivisionWithRemainder)
open AbsoluteGrothendieck.L0 (Qb)
theorem absoluteValue_add_pow_sub_le_prime {p : ℕ} (pp : p.Prime) {F : Type} [Field F] {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v) {a b : F} (h : v a ≤ 1) (h' : v b ≤ 1) (k : ℕ) : v ((a + b) ^ p ^ k - a ^ p ^ k - b ^ p ^ k) ≤ v p := by
  obtain ⟨c, e⟩ := exists_add_pow_prime_pow_eq pp (⟨a, h⟩ : integralElementsSubring₂ na) ⟨b, h'⟩ k
  replace e : (a + b) ^ p ^ k = a ^ p ^ k + b ^ p ^ k + p * a * b * c := congrArg Subtype.val e
  rw [e, show ∀ x y z : F, x + y + z - x - y = z from fun _ _ _ => by ring, mul_assoc, mul_assoc, map_mul]
  exact mul_le_of_le_one_right (v.nonneg _) ((integralElementsSubring₂ na).mul_mem h ((integralElementsSubring₂ na).mul_mem h' c.2))
theorem c3_fs {p : ℕ} (pp : p.Prime) {F : Type} [Field F] {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v) {a b : F} (h : v a ≤ 1) (h' : v b ≤ 1) {k : ℕ} (l : v p < v (b ^ p ^ k)) :
    v ((b ^ p ^ k)⁻¹ * ((1 + b * a) ^ p ^ k - 1) - a ^ p ^ k) < 1 := by
  have o := (v.nonneg _).trans_lt l
  have := (absoluteValue_add_pow_sub_le_prime pp na v.map_one.le ((integralElementsSubring₂ na).mul_mem h' h) k).trans_lt l
  rw [← inv_mul_lt_one₀ o, ← map_inv₀, ← map_mul, mul_sub, one_pow, mul_pow, inv_mul_cancel_left₀ (v.pos_iff.1 o)] at this
  exact this
theorem c3_co {k : Type} [Field k] (K : Subfield k) {f g : k⟦X⟧} {b c : k} (mb : b ∈ K) (mc : c ∈ K) (mf : ∀ n, coeff n f ∈ K) (e : f = C b + (X - C c) * g) (n : ℕ) : coeff n g ∈ K := by
  have k1 : ∀ n, coeff (n + 1) f = coeff n g - c * coeff (n + 1) g := fun n => by simp [e, sub_mul, coeff_succ_X_mul]
  obtain rfl | o := eq_or_ne c 0
  · simpa [k1] using mf (n + 1)
  induction n with
  | zero =>
    have : coeff 0 f = b - c * coeff 0 g := by simp [e, sub_eq_add_neg]
    simpa [this, o] using div_mem (sub_mem mb (mf 0)) mc
  | succ n i => simpa [k1, o] using div_mem (sub_mem i (mf (n + 1))) mc
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] (v : AbsoluteValue F ℝ) (D : Derivation (Qb p) F F) (L : IntermediateField (Qb p) F) (W : ResidueDisc₂ F) (s : F) (φ : W.A →+* (Qb p)⟦X⟧)
structure c3D : Prop where
  na : IsNonarchimedean v
  vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖
  dk : IsDiscParameter₂ v D L W s
  fs : ∀ h, φ ⟨s, h⟩ = X
  fa : ∀ a : W.A, (∀ c, a.1 = algebraMap _ _ c → φ a = C c) ∧ IsGreatest (Set.range fun n => ‖coeff n (φ a)‖) (v a) ∧ FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] (Set.range fun n => coeff n (φ a))) ∧
    ∃ a' : W.A, a' * D s = D a ∧ φ a' = PowerSeries.derivative (R := _) (φ a)
  ex : ∀ c : Qb p, ‖c‖ < 1 → ∃ V, PlaceLiesInLocalDisc p W V ∧ V.valuation (s - algebraMap _ _ c) < 1
  dv : ∀ V (c : Qb p), PlaceLiesInLocalDisc p W V → V.valuation (s - algebraMap _ _ c) < 1 → IsParameterAt L V (s - algebraMap _ _ c) ∧ ∀ a : W.A, ∃ b, HasSum (fun n => coeff n (φ a) * c ^ n) b ∧ V.valuation (a - algebraMap _ _ b) < 1 ∧
    (a.1 - algebraMap _ _ b) / (s - algebraMap _ _ c) ∈ W.A
variable {v D L W s φ} {a S : F} {c : Qb p} {V : ValuationSubring F}
theorem algebraMap_mem_of_specialization (h : PlaceLiesInLocalDisc p W V) (c : Qb p) : algebraMap _ F c ∈ V := h.1.2 _ (isAlgebraic_algebraMap c)
namespace c3D
variable (H : c3D v D L W s φ)
include H
theorem pt : IsSpecialFibrePoint₂ p v W.W := H.dk.1
theorem p1 : v p < 1 := by rw [← map_natCast (algebraMap (Qb p) F), H.vc, ← map_natCast (algebraMap ℚ_[p] (Qb p)), PadicAlgCl.norm_extends]; exact Padic.norm_p_lt_one
theorem mA (m : a ∈ L) (l : v a ≤ 1) (h : ∀ V, PlaceLiesInLocalDisc p W V → a ∈ V) : a ∈ W.A := (H.dk.2.2.1 a).2 ⟨m, l, h⟩
theorem AV (m : a ∈ W.A) (h : PlaceLiesInLocalDisc p W V) : a ∈ V := ((H.dk.2.2.1 a).1 m).2.2 V h
theorem mem_valuationSubring_of_mem_discRing (m : a ∈ W.A) : a ∈ W.W := H.dk.2.2.2.1 a m
theorem cA (h : ‖c‖ ≤ 1) : algebraMap _ F c ∈ W.A := H.mA (L.algebraMap_mem c) (H.vc c ▸ h) fun _ o => algebraMap_mem_of_specialization o c
theorem sa (m : a ∈ W.A) (h : v (c • a) ≤ 1) : c • a ∈ W.A := H.mA (L.smul_mem (H.dk.mL m)) h fun _ o => by rw [Algebra.smul_def]; exact mul_mem (algebraMap_mem_of_specialization o c) (H.AV m o)
theorem s1 : v s = 1 := (H.dk.le H.dk.sA).antisymm ((H.fa ⟨s, H.dk.sA⟩).2.1.2 ⟨1, by simp [H.fs]⟩)
theorem sl : W.W.valuation s < 1 := H.dk.2.1.2.1
theorem w0 : 0 < W.W.valuation s := zero_lt_iff.2 ((map_ne_zero _).2 (v.ne_zero_iff.1 (H.s1 ▸ one_ne_zero)))
theorem cs (h : ‖c‖ < 1) (a1 : v a = 1) : W.W.valuation (a - algebraMap _ F c) = W.W.valuation a ∧ v (a - algebraMap _ F c) = 1 :=
  ⟨W.W.valuation.map_sub_eq_of_lt_left (valuation_lt_valuation_of_abv_lt_one H.pt (H.vc c ▸ h) a1), (abv_eq_of_abv_sub_lt₂ H.na (by simpa [a1, H.vc] using h)).trans a1⟩
theorem c1 (h : PlaceLiesInLocalDisc p W V) (l : V.valuation (s - algebraMap _ _ c) < 1) : ‖c‖ < 1 := let ⟨_, e, o⟩ := h.2 s H.dk.sA; value_unique_of_Pl h.1 e l ▸ o H.sl
theorem div (h : PlaceLiesInLocalDisc p W V) (l : V.valuation (s - algebraMap _ _ c) < 1) (a : W.A) : ∃ (b : Qb p) (a' : W.A), ‖b‖ ≤ 1 ∧ a.1 = algebraMap _ _ b + (s - algebraMap _ _ c) * a' ∧
    φ a = C b + (X - C c) * φ a' ∧ HasSum (fun n => coeff n (φ a) * c ^ n) b ∧ V.valuation (a - algebraMap _ _ b) < 1 := by
  obtain ⟨b, h1, h2, h3⟩ := (H.dv V c h l).2 a
  have c1 := H.c1 h l
  have e : a.1 = algebraMap _ _ b + (s - algebraMap _ _ c) * ((a.1 - algebraMap _ _ b) / (s - algebraMap _ _ c)) := by
    rw [mul_div_cancel₀ _ (v.ne_zero_iff.1 ((H.cs c1 H.s1).2 ▸ one_ne_zero)), add_sub_cancel]
  have m := sub_mem a.2 (mul_mem (sub_mem H.dk.sA (H.cA c1.le)) h3)
  rw [sub_eq_iff_eq_add.2 e] at m
  refine ⟨b, ⟨_, h3⟩, H.vc b ▸ H.dk.le m, e, ?_, h1, h2⟩
  rw [← (H.fa ⟨_, m⟩).1 b rfl, ← (H.fa ⟨_, H.cA c1.le⟩).1 c rfl, ← H.fs H.dk.sA, ← map_sub, ← map_mul, ← map_add]
  exact congrArg φ (Subtype.ext e)
theorem div0 (a : W.A) : ∃ (b : Qb p) (a' : W.A), ‖b‖ ≤ 1 ∧ a.1 = algebraMap _ _ b + s * a' ∧ φ a = C b + X * φ a' ∧ W.W.valuation (a - algebraMap _ _ b) < 1 ∧ (W.W.valuation a = 1 ↔ ‖b‖ = 1) := by
  obtain ⟨V, h, l⟩ := H.ex 0 (by simp)
  obtain ⟨b, a', h1, h2, h3, -⟩ := H.div h l a
  rw [map_zero, sub_zero] at h2 h3
  have : W.W.valuation (a - algebraMap _ _ b) < 1 := by rw [sub_eq_iff_eq_add'.2 h2]; exact valuation_mul_lt_one_of_lt_one_of_mem H.sl (H.mem_valuationSubring_of_mem_discRing a'.2)
  refine ⟨b, a', h1, h2, h3, this, fun o => ?_, fun o => ?_⟩
  · rw [← H.vc]; exact abv_eq_one_of_valuation_eq_one H.pt ((W.W.valuation.map_eq_of_sub_lt (by rwa [Valuation.map_sub_swap, o])).trans o)
  · have k := valuation_algebraMap_eq_one_of_norm_eq_one H.pt.2.2.1 o
    exact (W.W.valuation.map_eq_of_sub_lt (by rwa [k])).trans k
theorem inv (m : a ∈ W.A) (o : W.W.valuation a = 1) : a⁻¹ ∈ W.A := H.mA (inv_mem (H.dk.mL m)) (by simp [abv_eq_one_of_valuation_eq_one H.pt o]) fun V h => by_contra fun n => by
  obtain ⟨b, a', -, e, -, -, k⟩ := H.div0 ⟨a, m⟩
  obtain ⟨d, d1, d2⟩ := h.2 _ (mul_mem H.dk.sA a'.2)
  have : d = -b := value_unique_of_Pl h.1 d1 (by rw [map_neg, sub_neg_eq_add, add_comm, ← e]; exact (valuation_lt_one_iff_eq_zero_or_inv_notMem V a).2 (.inr n))
  simpa [this, k.1 o] using d2 (valuation_mul_lt_one_of_lt_one_of_mem H.sl (H.mem_valuationSubring_of_mem_discRing a'.2))
theorem exists_place_linear_factor (m : a ∈ W.A) (a1 : v a = 1) (l : W.W.valuation a < 1) : ∃ V c, ∃ h ∈ W.A, PlaceLiesInLocalDisc p W V ∧ V.valuation (s - algebraMap (Qb p) _ c) < 1 ∧ V.valuation a < 1 ∧ a = (s - algebraMap (Qb p) _ c) * h := by
  have a0 : a ≠ 0 := v.ne_zero_iff.1 (a1 ▸ one_ne_zero)
  obtain ⟨V, h, n⟩ : ∃ V, PlaceLiesInLocalDisc p W V ∧ a⁻¹ ∉ V := by
    by_contra! k
    exact ((valuation_lt_one_iff_eq_zero_or_inv_notMem _ a).1 l).elim a0 fun n => n (H.mem_valuationSubring_of_mem_discRing (H.mA (inv_mem (H.dk.mL m)) (by simp [a1]) k))
  obtain ⟨c, e, -⟩ := h.2 s H.dk.sA
  obtain ⟨b, a', -, q, -, -, k⟩ := H.div h e ⟨a, m⟩
  have o := (valuation_lt_one_iff_eq_zero_or_inv_notMem V a).2 (.inr n)
  obtain rfl : b = 0 := value_unique_of_Pl h.1 k (by simpa using o)
  exact ⟨V, c, a', a'.2, h, e, o, by simpa using q⟩
theorem ord (n : ℕ) (a : W.A) (h : ‖coeff n (φ a)‖ = 1) : W.W.valuation s ^ n ≤ W.W.valuation a := by
  induction n generalizing a with
  | zero =>
    obtain ⟨b, a', -, -, e, -, k⟩ := H.div0 a
    rw [k.2 (by simpa [e] using h), pow_zero]
  | succ n i =>
    obtain ⟨b, a', l, q, e, -, k⟩ := H.div0 a
    obtain l | l := l.eq_or_lt
    · rw [k.2 l]; exact pow_le_one' H.sl.le _
    rw [← (H.cs l ((H.dk.le a.2).antisymm ((H.fa a).2.1.2 ⟨_, h⟩))).1, sub_eq_iff_eq_add'.2 q, map_mul, pow_succ']
    exact mul_le_mul_right (i a' (by simpa [e, coeff_succ_X_mul, coeff_C] using h)) _
theorem ord' (m : a ∈ W.A) (h : v a = 1) : ∃ n, W.W.valuation s ^ n ≤ W.W.valuation a := let ⟨n, e⟩ := (H.fa ⟨a, m⟩).2.1.1; ⟨n, H.ord n ⟨a, m⟩ (e.trans h)⟩
theorem nrm (m : a ∈ L) (a0 : a ≠ 0) : ∃ e : Qb p, v (e • a) = 1 := by
  obtain ⟨b, mb, b0, o⟩ := (H.dk.2.2.2.2.1 a m).1
  obtain ⟨i, e⟩ := (H.fa ⟨b, mb⟩).2.1.1
  obtain ⟨j, f⟩ := (H.fa ⟨_, o⟩).2.1.1
  refine ⟨coeff i (φ ⟨b, mb⟩) / coeff j (φ ⟨_, o⟩), ?_⟩
  simp only at e f
  rw [abv_smul_eq_norm_mul H.vc, norm_div, e, f, map_mul, div_mul_eq_mul_div, mul_comm, div_self (by simp [a0, b0])]
theorem den (m : a ∈ L) (l : v a ≤ 1) : ∃ b ∈ W.A, v b = 1 ∧ a * b ∈ W.A := by
  obtain ⟨b, mb, b0, o⟩ := (H.dk.2.2.2.2.1 a m).1
  obtain ⟨e, k⟩ := H.nrm (H.dk.mL mb) b0
  exact ⟨_, H.sa mb k.le, k, mul_smul_comm e a b ▸ H.sa o (by rwa [← mul_smul_comm, map_mul, k, mul_one])⟩
theorem ap (m : a ∈ L) (l : v a ≤ 1) : ∃ a' ∈ W.A, ∀ e : Qb p, v (e • (a - a')) = 1 → e • (a - a') ∉ W.W := by
  have k : ∀ n (g b : F), b ∈ W.A → v b = 1 → W.W.valuation s ^ n ≤ W.W.valuation b → g * b ∈ W.A → ∃ (j : ℕ) (P r : W.A), ∃ a' ∈ W.A, W.W.valuation P = W.W.valuation s ^ j ∧ v P = 1 ∧
      (∀ i, j < i → coeff i (φ P) = 0) ∧ (∀ i, j ≤ i → coeff i (φ r) = 0) ∧ (g - a') * P = r := fun n => by
    induction n using Nat.strong_induction_on with | _ n ih =>
    intro g b mb b1 hn o
    obtain u | u := ((W.W.valuation_le_one_iff _).2 (H.mem_valuationSubring_of_mem_discRing mb)).eq_or_lt
    · exact ⟨0, 1, 0, g, by simpa [ne_zero_of_valuation_eq_one₂ u] using mul_mem o (H.inv mb u), by simp, by simp, fun i t => by simp [coeff_one, t.ne'], by simp, by simp⟩
    obtain ⟨V, c, h, mh, z, e, -, rfl⟩ := H.exists_place_linear_factor mb b1 u
    have c1 := H.c1 z e
    obtain ⟨w1, w2⟩ := H.cs c1 H.s1
    obtain _ | n := n
    · exact absurd u (not_lt.2 (by simpa using hn))
    rw [map_mul, w2, one_mul] at b1
    rw [map_mul, w1, pow_succ'] at hn
    obtain ⟨j, P, r, a', ma, h1, h2, h3, h4, h5⟩ := ih n n.lt_succ_self (g * (s - algebraMap _ _ c)) h mh b1 (le_of_mul_le_mul_left hn H.w0) (by rwa [mul_assoc])
    obtain ⟨d, a'', d1, q, -⟩ := H.div z e ⟨a', ma⟩
    refine ⟨j + 1, (⟨s, H.dk.sA⟩ - ⟨_, H.cA c1.le⟩) * P, ⟨_, H.cA d1⟩ * P + r, a'', a''.2, by simp [w1, h1, pow_succ'], by simp [w2, h2], fun i t => ?_, fun i t => ?_, ?_⟩
    · obtain _ | i := i
      · omega
      rw [map_mul, map_sub, H.fs, (H.fa ⟨_, H.cA c1.le⟩).1 c rfl]
      simp [sub_mul, coeff_succ_X_mul, h3 i (by omega), h3 (i + 1) (by omega)]
    · rw [map_add, map_mul, (H.fa ⟨_, H.cA d1⟩).1 d rfl]
      simp [h3 i t, h4 i (by omega)]
    · simp only at q
      push_cast
      rw [← h5, q]; ring
  obtain ⟨b, mb, b1, o⟩ := H.den m l
  obtain ⟨n, hn⟩ := H.ord' mb b1
  obtain ⟨j, P, r, a', ma, h1, h2, -, h4, h5⟩ := k n a b mb b1 hn o
  refine ⟨a', ma, fun e e1 w => ?_⟩
  have q : e • r.1 = e • (a - a') * P := by rw [← h5, smul_mul_assoc]
  have r1 : v (e • r.1) = 1 := by rw [q, map_mul, e1, h2, one_mul]
  have e0 : e ≠ 0 := by rintro rfl; simp at r1
  have i1 : ‖e⁻¹‖ ≤ 1 := by simpa only [abv_smul_eq_norm_mul H.vc e⁻¹, r1, mul_one] using (congrArg v (inv_smul_smul₀ e0 r.1)).trans_le (H.dk.le r.2)
  obtain ⟨i, t⟩ := (H.fa ⟨_, H.sa r.2 r1.le⟩).2.1.1
  replace t := t.trans r1
  have f : φ r = C e⁻¹ * φ ⟨_, H.sa r.2 r1.le⟩ := by
    rw [← (H.fa ⟨_, H.cA i1⟩).1 _ rfl, ← map_mul]
    exact congrArg φ (Subtype.ext ((inv_smul_smul₀ e0 r.1).symm.trans (Algebra.smul_def _ _)))
  have ij : i < j := not_le.1 fun u => by
    have := h4 i u
    rw [f, coeff_C_mul, mul_eq_zero_iff_left (inv_ne_zero e0)] at this
    simp [this] at t
  have := H.ord i _ t
  simp only [q, map_mul, h1] at this
  exact (this.trans (mul_le_of_le_one_left' ((W.W.valuation_le_one_iff _).2 w))).not_gt (pow_lt_pow_right_of_lt_one₀ H.w0 H.sl ij)
theorem par (m : S ∈ W.A) (l : W.W.valuation S < 1) (d : W.W.valuation (D S / D s) = 1) : D S / D s ∈ W.A ∧ v S = 1 ∧ W.W.valuation S = W.W.valuation s ∧
    ∃ V c, ∃ h ∈ W.A, PlaceLiesInLocalDisc p W V ∧ V.valuation (s - algebraMap (Qb p) _ c) < 1 ∧ W.W.valuation h = 1 ∧ S = (s - algebraMap (Qb p) _ c) * h := by
  obtain ⟨-, g, -, a', e, f⟩ := H.fa ⟨S, m⟩
  have q : D S / D s = a' := div_eq_of_eq_mul (fun o => by simp [o] at d) e.symm
  obtain ⟨b, a'', -, -, t, -, k⟩ := H.div0 a'
  have c1 : ‖coeff 1 (φ ⟨S, m⟩)‖ = 1 := by
    have := congrArg (coeff 0) (f.symm.trans t)
    rw [coeff_derivative] at this
    simpa [k.1 (q ▸ d)] using congrArg norm this
  have S1 := (H.dk.le m).antisymm (g.2 ⟨1, c1⟩)
  have w := (H.dk.2.1.2.2 S (H.dk.mL m) l).antisymm (by simpa using H.ord 1 _ c1)
  obtain ⟨V, c, h, mh, z, e, -, o⟩ := H.exists_place_linear_factor m S1 l
  refine ⟨q ▸ a'.2, S1, w, V, c, h, mh, z, e, ?_, o⟩
  rwa [o, map_mul, (H.cs (H.c1 z e) H.s1).1, mul_eq_left₀ H.w0.ne'] at w
theorem lv (mS : S ∈ W.A) (l : W.W.valuation S < 1) (d : W.W.valuation (D S / D s) = 1) {e : Qb p} (e0 : e ≠ 0) (m : e • a ∈ W.A) :
    ∃ (K : IntermediateField ℚ_[p] (Qb p)) (G : Set F), FiniteDimensional ℚ_[p] K ∧ a ∈ G ∧ (∀ g ∈ G, e • g ∈ W.A) ∧ isClosedUnderDivisionWithRemainder S (K : Set (Qb p)) G := by
  obtain ⟨-, -, -, V, c, h, mh, z, hc, h1, rfl⟩ := H.par mS l d
  have := (H.fa ⟨_, m⟩).2.2.1
  have := (H.fa ⟨_, H.inv mh h1⟩).2.2.1
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) e)
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) c)
  obtain ⟨K, fd, k1, k2, k3, k4⟩ : ∃ K : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] K ∧ (∀ n, coeff n (φ ⟨_, m⟩) ∈ K) ∧ (∀ n, coeff n (φ ⟨_, H.inv mh h1⟩) ∈ K) ∧ e ∈ K ∧ c ∈ K :=
    ⟨(IntermediateField.adjoin ℚ_[p] (Set.range fun n => coeff n (φ ⟨_, m⟩)) ⊔ IntermediateField.adjoin ℚ_[p] (Set.range fun n => coeff n (φ ⟨_, H.inv mh h1⟩))) ⊔ (IntermediateField.adjoin ℚ_[p] {e} ⊔ IntermediateField.adjoin ℚ_[p] {c}),
      inferInstance, fun n => SetLike.le_def.1 (le_sup_left.trans le_sup_left) (IntermediateField.subset_adjoin _ _ ⟨n, rfl⟩), fun n => SetLike.le_def.1 (le_sup_right.trans le_sup_left) (IntermediateField.subset_adjoin _ _ ⟨n, rfl⟩),
      SetLike.le_def.1 (le_sup_left.trans le_sup_right) (IntermediateField.mem_adjoin_simple_self _ e), SetLike.le_def.1 (le_sup_right.trans le_sup_right) (IntermediateField.mem_adjoin_simple_self _ c)⟩
  refine ⟨K, {g | ∃ o : e • g ∈ W.A, ∀ n, coeff n (φ ⟨_, o⟩) ∈ K}, fd, ⟨m, k1⟩, fun g o => o.1, ?_⟩
  rintro g ⟨o, k⟩
  obtain ⟨b, a', -, q, r, t, -⟩ := H.div z hc ⟨_, o⟩
  have cl : IsClosed (K : Set (Qb p)) := (Subalgebra.toSubmodule K.toSubalgebra).closed_of_finiteDimensional
  have mb : b ∈ K := cl.mem_of_tendsto t (.of_forall fun _ => sum_mem fun n _ => mul_mem (k n) (pow_mem k4 n))
  refine ⟨e⁻¹ * b, mul_mem (inv_mem k3) mb, e⁻¹ • (⟨_, H.inv mh h1⟩ * a').1, ?_, ?_⟩
  · simp only [Set.mem_ofPred, smul_inv_smul₀ e0]
    refine ⟨Subtype.prop _, fun n => ?_⟩
    rw [Subtype.coe_eta, map_mul, coeff_mul]
    exact sum_mem fun i _ => mul_mem (k2 _) (c3_co K.toSubfield mb k4 k r _)
  · rw [map_mul, ← Algebra.smul_def, mul_smul_comm, ← smul_add, eq_inv_smul_iff₀ e0]
    simpa [mul_assoc, ne_zero_of_valuation_eq_one₂ h1] using q
theorem root (ur : ∀ V t, PlaceLiesInLocalDisc p W V → IsParameterAt L V t → ∀ w, V.valuation w < 1 → V.valuation w ≤ V.valuation t) {q : ℕ} (q0 : q ≠ 0) (a0 : a ≠ 0) (m : a ^ q ∈ L) :
    ∃ g ∈ L, (g * a) ^ q ∈ W.A ∧ W.W.valuation ((g * a) ^ q - 1) < 1 := by
  have k : ∀ n (a : F), a ^ q ∈ W.A → v (a ^ q) = 1 → W.W.valuation s ^ n ≤ W.W.valuation (a ^ q) → ∃ g ∈ L, (g * a) ^ q ∈ W.A ∧ W.W.valuation ((g * a) ^ q - 1) < 1 := fun n => by
    induction n using Nat.strong_induction_on with | _ n ih =>
    intro a m a1 hn
    obtain l | l := ((W.W.valuation_le_one_iff _).2 (H.mem_valuationSubring_of_mem_discRing m)).eq_or_lt
    · obtain ⟨c, -, -, -, -, e, c1⟩ := H.div0 ⟨_, m⟩
      replace c1 := c1.1 l
      obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ (Nat.pos_of_ne_zero q0)
      have i : ‖c⁻¹‖ ≤ 1 := by simp [c1]
      refine ⟨_, L.algebraMap_mem b, ?_⟩
      rw [mul_pow, ← map_pow, hb]
      refine ⟨mul_mem (H.cA i) m, (congrArg _ ?_).trans_lt (valuation_mul_lt_one_of_lt_one_of_mem e (H.pt.2.2.1 _ i))⟩
      rw [sub_mul, mul_comm, ← map_mul, mul_inv_cancel₀ (norm_ne_zero_iff.1 (c1 ▸ one_ne_zero)), map_one]
    obtain ⟨V, c, -, -, z, hc, l', -⟩ := H.exists_place_linear_factor m a1 l
    have uV := (H.dv V c z hc).1
    have dv := H.div z hc
    obtain ⟨wt, t1⟩ := H.cs (H.c1 z hc) H.s1
    generalize s - algebraMap _ F c = t at *
    have t0 : t ≠ 0 := v.ne_zero_iff.1 (t1 ▸ one_ne_zero)
    have t2 := zero_lt_iff.2 ((map_ne_zero V.valuation).2 t0)
    have y1 := ur V t z uV a (by rwa [map_pow, pow_lt_one_iff q0] at l')
    have : ∀ k ≤ q, a ^ q / t ^ k ∈ W.A := fun k => by
      induction k with
      | zero => simp [m]
      | succ k i =>
        intro l
        obtain ⟨d, b, -, e, -, -, o⟩ := dv ⟨_, i (by omega)⟩
        obtain rfl : d = 0 := value_unique_of_Pl z.1 o (by
          rw [map_zero, sub_zero, map_div₀, map_pow V.valuation t, div_lt_one₀ (pow_pos t2 _), map_pow]
          exact (pow_le_pow_left' y1 q).trans_lt (pow_lt_pow_right_of_lt_one₀ t2 hc l))
        simp only at e
        rw [pow_succ, ← div_div, e, map_zero, zero_add, mul_div_cancel_left₀ _ t0]
        exact b.2
    obtain _ | n := n
    · exact absurd l (not_lt.2 (by simpa using hn))
    obtain ⟨g, mg, o⟩ := ih n n.lt_succ_self (a / t) (div_pow a t q ▸ this q le_rfl) (by simp only [div_pow, map_div₀, a1, map_pow v t, t1, one_pow, div_one]) (by
      rw [div_pow, map_div₀, map_pow W.W.valuation t, wt, le_div_iff₀ (pow_pos H.w0 _), ← pow_add]
      exact (pow_le_pow_right_of_le_one' H.sl.le (by omega)).trans hn)
    exact ⟨g / t, div_mem mg uV.1, by rwa [div_mul_eq_mul_div, mul_div_assoc]⟩
  obtain ⟨c, c1⟩ := H.nrm m (pow_ne_zero q a0)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.pos_of_ne_zero q0)
  obtain ⟨r, r1, r3, r2⟩ := H.den (L.smul_mem m) c1.le
  have e : (b • r * a) ^ q = r ^ (q - 1) * (c • a ^ q * r) := by rw [mul_pow, smul_pow, hb, mul_comm _ r, ← mul_assoc, pow_sub_one_mul q0, smul_mul_assoc, mul_smul_comm]
  have m' : (b • r * a) ^ q ∈ W.A := e ▸ mul_mem (pow_mem r1 _) r2
  have a1 : v ((b • r * a) ^ q) = 1 := by rw [e, map_mul, map_mul, map_pow, c1, r3, one_pow, one_mul, one_mul]
  obtain ⟨n, hn⟩ := H.ord' m' a1
  obtain ⟨g, mg, o⟩ := k n _ m' a1 hn
  exact ⟨g * b • r, mul_mem mg (L.smul_mem (H.dk.mL r1)), by rwa [mul_assoc]⟩
end c3D
end ProPGrothendieck.CurveTowers.T.L
