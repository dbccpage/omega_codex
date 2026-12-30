import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part05
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurveTowers.G
open Polynomial IntermediateField ProPGrothendieck.CurveTowers.F
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v)
section
variable {ρ : ZMod p → F →+* F} (h0 : ∀ a, ρ 0 a = a) {e a : F}
theorem a3_del (h : v (1 - e) < 1) (k : ∀ i ≠ 0, v (ρ i e) < 1) : ∃ δ < 1, v (1 - e) ≤ δ ∧ ∀ i ≠ 0, v (ρ i e) ≤ δ := by
  obtain ⟨j, m⟩ := Finite.exists_max fun i => if i = 0 then v (1 - e) else v (ρ i e)
  refine ⟨_, ?_, by simpa using m 0, fun i o => by simpa [o] using m i⟩
  split_ifs with o
  exacts [h, k j o]
include na h0
theorem a3_tr {δ r : ℝ} (h : v (1 - e) ≤ δ) (k : ∀ i ≠ 0, v (ρ i e) ≤ δ) (b : ∀ i, v (ρ i a) ≤ r) : v (a - ∑ i, ρ i (e * a)) ≤ δ * r := by
  have d := (v.nonneg _).trans h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), h0, ← sub_sub, ← one_sub_mul]
  refine abv_sub_le_of_le_of_le na ?_ (a3_sum na (mul_nonneg d ((v.nonneg _).trans (b 0))) _ fun i o => ?_) <;> simp only [map_mul]
  · exact mul_le_mul h (h0 a ▸ b 0) (v.nonneg _) d
  · exact mul_le_mul (k i (Finset.ne_of_mem_erase o)) (b i) (v.nonneg _) d
omit h0 in
theorem a3_pow {δ : ℝ} (d : δ ≤ 1) (h : v (1 - e) ≤ δ) (k : ∀ i ≠ 0, v (ρ i e) ≤ δ) (n : ℕ) : v (1 - (1 - (1 - e ^ n) ^ n)) ≤ δ ^ n ∧ ∀ i ≠ 0, v (ρ i (1 - (1 - e ^ n) ^ n)) ≤ δ ^ n := by
  refine ⟨?_, fun i o => ?_⟩
  · rw [sub_sub_cancel, map_pow]
    refine pow_le_pow_left₀ (v.nonneg _) (le_trans ?_ h) n
    simpa using abv_pow_sub_pow_le_abv_sub na v.map_one.le (b := e) (by simpa using abv_sub_le_of_le_of_le na v.map_one.le (h.trans d)) n
  · have u : v (ρ i e ^ n) ≤ δ ^ n := by rw [map_pow]; exact pow_le_pow_left₀ (v.nonneg _) (k i o) n
    refine le_trans ?_ u
    simpa only [one_pow, sub_sub_cancel, map_sub (ρ i), map_pow (ρ i), map_one (ρ i)] using abv_pow_sub_pow_le_abv_sub na v.map_one.le (abv_sub_le_of_le_of_le na v.map_one.le (u.trans (pow_le_one₀ ((v.nonneg _).trans h) d))) n
theorem a3_split {M : Subfield F} (hM : ∀ i, ∀ a ∈ M, ρ i a ∈ M) (ad : ∀ i j, ∀ a ∈ M, ρ (i + j) a = ρ i (ρ j a)) (m : a ∈ M) {k : ZMod p} (h : v (ρ k a) ≠ v a) :
    ∃ e ∈ M, v (1 - e) < 1 ∧ ∀ i ≠ 0, v (ρ i e) < 1 := by
  obtain ⟨j, mx⟩ := Finite.exists_max fun i => v (ρ i a)
  have a0 : ∀ i, 0 < v (ρ i a) := fun i => v.pos ((_root_.map_ne_zero _).2 fun z => h (by simp [z]))
  let S := Finset.univ.filter fun i => v (ρ i a) = v (ρ j a)
  have mS : ∀ i, i ∈ S ↔ v (ρ i a) = v (ρ j a) := fun i => by simp [S]
  set w := ∏ i ∈ S, ρ i a with hw
  have mw : w ∈ M := prod_mem fun i _ => hM i a m
  have lt : ∀ i ≠ 0, v (ρ i w) < v w := fun i o => by
    simp only [hw, map_prod, ← ad _ _ a m]
    refine Finset.prod_lt_prod₀ (fun _ _ => a0 _) (fun l q => (mS l).1 q ▸ mx _) ?_
    by_contra! n
    have all : ∀ r : ℕ, r * i + j ∈ S := fun r => by
      induction r with
      | zero => simp [mS]
      | succ r ih =>
        rw [mS, Nat.cast_succ, add_one_mul, add_comm _ i, add_assoc]
        exact le_antisymm (mx _) ((mS _).1 ih ▸ n _ ih)
    have al : ∀ l, v (ρ l a) = v (ρ j a) := fun l => by simpa [mS, o] using all ((l - j) / i).val
    exact h (by rw [al k, ← al 0, h0])
  have w0 : 0 < v w := by rw [hw, map_prod]; exact Finset.prod_pos fun _ _ => a0 _
  have d : v (∑ i, ρ i w - w) < v w := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), h0, add_sub_cancel_left]
    exact nonarchimedean_sum_lt na w0 _ fun i o => lt i (Finset.ne_of_mem_erase o)
  have d' := abv_eq_of_abv_sub_lt₂ na d
  refine ⟨w / ∑ i, ρ i w, div_mem mw (sum_mem fun i _ => hM i w mw), ?_, fun i o => ?_⟩
  · rwa [one_sub_div (fun z => by simp [z, w0.ne] at d'), map_div₀, d', div_lt_one w0]
  · rw [map_div₀, map_sum]
    simp only [← ad _ _ w mw]
    rw [show ∑ l, ρ (i + l) w = ∑ l, ρ l w from Equiv.sum_comp (Equiv.addLeft i) fun l => ρ l w, map_div₀, d', div_lt_one w0]
    exact lt i o
end
variable [Algebra (Qb p) F] [Algebra ℚ_[p] F] [IsScalarTower ℚ_[p] (Qb p) F] {K : Type} [Field K] [Algebra ℚ_[p] K] [Algebra K F] [IsScalarTower ℚ_[p] K F] {t : K} {a : F}
theorem a3_dn (h : IsIntegral (Algebra.adjoin (Qb p) {algebraMap K F t}) a) : IsIntegral (Algebra.adjoin ℚ_[p] {t}) a := a3_int (fun ⟨r, m⟩ => by
  show IsIntegral _ r
  induction m using Algebra.adjoin_induction with
  | mem x m => exact m ▸ isIntegral_algebraMap (x := (⟨t, Algebra.self_mem_adjoin_singleton _ t⟩ : Algebra.adjoin ℚ_[p] {t}))
  | algebraMap c => exact ((Algebra.IsIntegral.isIntegral (R := ℚ_[p]) c).algebraMap (B := F)).tower_top
  | add _ _ _ _ i j => exact i.add j
  | mul _ _ _ _ i j => exact i.mul j) h
theorem a3_ev (P : ℚ_[p][X]) : algebraMap K F (aeval t P) = aeval (algebraMap K F t) (P.map (algebraMap _ (Qb p))) := by
  rw [aeval_map_algebraMap, aeval_algebraMap_apply]
theorem a3_kl (ht : ℚ_[p]⟮t⟯ = ⊤) {L : IntermediateField (Qb p) F} (m : algebraMap K F t ∈ L) (r : K) : algebraMap K F r ∈ L := by
  obtain ⟨A, B, rfl⟩ := (mem_adjoin_simple_iff ℚ_[p] r).1 (ht ▸ mem_top)
  have : ∀ P : (Qb p)[X], aeval (algebraMap K F t) P ∈ L := fun P => Algebra.adjoin_le (S := L.toSubalgebra) (Set.singleton_subset_iff.2 m) (Polynomial.aeval_mem_adjoin_singleton _ _)
  rw [map_div₀, a3_ev, a3_ev]
  exact div_mem (this _) (this _)
include na
theorem a3_one [Algebra.IsAlgebraic K F] (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) {w : AbsoluteValue K ℝ} (hw : ∀ r, v (algebraMap K F r) = w r) (t1 : w t = 1) (g : isGaussNormValuation ℚ_[p] w t) (ht : ℚ_[p]⟮t⟯ = ⊤)
    {V : ValuationSubring K} (hV : ∀ r, w r ≤ 1 → r ∈ V) {L : IntermediateField (Qb p) F} (m : algebraMap K F t ∈ L)
    (gd : ∀ a ∈ ModelChart L (algebraMap K F t), ∀ c : Qb p, v (c • a) ≤ 1 → c • a ∈ ModelChart L (algebraMap K F t)) (aL : a ∈ L) (a1 : v a ≤ 1) : IsIntegral V a := by
  have nw : IsNonarchimedean w := fun a b => by simpa only [← hw, map_add] using na _ _
  have tw : ∀ c : ℚ_[p], algebraMap K F (algebraMap _ K c) = algebraMap (Qb p) F (algebraMap _ _ c) := fun c => by rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  set R := Subring.closure (insert (algebraMap K F t) (algebraMap (Qb p) F '' {c | ‖c‖ ≤ 1})) with hR
  let A := R.comap (algebraMap K F)
  have mA : ∀ P : ℚ_[p][X], w (aeval t P) ≤ 1 → aeval t P ∈ A := fun P o => by
    rw [aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    refine mul_mem (Subring.subset_closure (.inr ⟨_, ?_, (tw _).symm⟩)) (A.pow_mem (x := t) (show algebraMap K F t ∈ R from Subring.subset_closure (.inl rfl)) i)
    show ‖_‖ ≤ 1
    rw [← vc, ← tw, hw]
    exact (g P i).trans o
  have sc : ∀ P : ℚ_[p][X], ∃ c ≠ 0, w (aeval t (C c)) ≤ 1 ∧ w (aeval t (C c * P)) ≤ 1 := fun P => by
    by_cases o : w (aeval t P) ≤ 1
    · exact ⟨1, one_ne_zero, by simp, by simpa using o⟩
    obtain ⟨c, c0, e⟩ := a3_max nw t1.le g (P := P) (by rintro rfl; simp at o)
    refine ⟨c, c0, ?_, e.le⟩
    rw [map_mul, map_mul] at e
    exact (le_mul_of_one_le_right (w.nonneg _) (not_le.1 o).le).trans e.le
  have : IsFractionRing A K := .of_field _ _ fun z => by
    obtain ⟨P, Q, rfl⟩ := (mem_adjoin_simple_iff ℚ_[p] z).1 (ht ▸ mem_top)
    obtain ⟨c, c0, i, j⟩ := sc P
    obtain ⟨d, d0, i', j'⟩ := sc Q
    refine ⟨⟨_, mul_mem (mA _ i') (mA _ j)⟩, ⟨_, mul_mem (mA _ i) (mA _ j')⟩, ?_⟩
    show _ = (aeval t (C d) * aeval t (C c * P)) / (aeval t (C c) * aeval t (C d * Q))
    simp only [map_mul, aeval_C]
    rw [mul_left_comm, mul_div_mul_left _ _ ((_root_.map_ne_zero _).2 c0), mul_div_mul_left _ _ ((_root_.map_ne_zero _).2 d0)]
  obtain ⟨⟨h, hA⟩, h0, i⟩ := ((IsFractionRing.isAlgebraic_iff A K F).2 (Algebra.IsAlgebraic.isAlgebraic a)).exists_integral_multiple
  replace h0 : h ≠ 0 := fun z => h0 (Subtype.ext z)
  have ch : algebraMap K F h * a ∈ ModelChart L (algebraMap K F t) := ⟨mul_mem (a3_kl ht m h) aL, a3_int (fun r : A => isIntegral_algebraMap (x := (⟨_, r.2⟩ : R))) (by rwa [Algebra.smul_def] at i)⟩
  obtain ⟨c, hc⟩ : ∃ c : ℚ_[p], w (algebraMap _ K c * h) = 1 := by
    obtain ⟨P, Q, rfl⟩ := (mem_adjoin_simple_iff ℚ_[p] h).1 (ht ▸ mem_top)
    obtain ⟨c, -, i⟩ := a3_max nw t1.le g (P := P) (by rintro rfl; simp at h0)
    obtain ⟨d, -, j⟩ := a3_max nw t1.le g (P := Q) (by rintro rfl; simp at h0)
    rw [map_mul, aeval_C] at i j
    exact ⟨c / d, by rw [map_div₀, div_mul_div_comm, map_div₀, i, j, div_one]⟩
  have e : algebraMap ℚ_[p] (Qb p) c • (algebraMap K F h * a) = algebraMap K F (algebraMap _ K c * h) * a := by rw [Algebra.smul_def, map_mul, tw, mul_assoc]
  have u := (gd _ ch (algebraMap _ _ c) (by rwa [e, map_mul, hw, hc, one_mul])).2
  have iV : ∀ r, w r ≤ 1 → IsIntegral V (algebraMap K F r) := fun r o => isIntegral_algebraMap (x := (⟨r, hV r o⟩ : V))
  have le : R ≤ (integralClosure V F).toSubring := Subring.closure_le.2 (Set.insert_subset (iV t t1.le) (by
    rintro _ ⟨z, o, rfl⟩
    have mo := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) z)
    obtain ⟨q, e, -, m⟩ := lifts_and_degree_eq_and_monic (f := algebraMap V K) ((lifts_iff_coeff_lifts _).2 fun n => ⟨⟨algebraMap _ K ((minpoly ℚ_[p] z).coeff n), hV _ (by
      rw [← hw, tw, vc, norm_algebraMap']
      exact (spectralValue_le_one_iff mo).1 o n)⟩, (coeff_map _ n).symm⟩) (mo.map (algebraMap _ K))
    refine ⟨q, m, ?_⟩
    rw [← aeval_def, ← aeval_map_algebraMap K, e, aeval_map_algebraMap, aeval_algebraMap_apply, minpoly.aeval, map_zero]))
  have := (iV (algebraMap _ K c * h)⁻¹ (by rw [map_inv₀, hc, inv_one])).mul (a3_int (R := V) (fun r : R => le r.2) u)
  rwa [e, map_inv₀, inv_mul_cancel_left₀ ((_root_.map_ne_zero _).2 fun z => by simp [z] at hc)] at this
end ProPGrothendieck.CurveTowers.G
