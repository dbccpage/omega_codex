import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Main

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open IntermediateField ProPGrothendieck.CurveTowers.F
open AbsoluteGrothendieck.L0 (Qb)
section
variable {F : Type} [Field F] {v : AbsoluteValue F ℝ} (hv : IsNonarchimedean v) {p : ℕ} [hp : Fact p.Prime]
include hv
theorem val_sub_lt_of_lt_of_lt {a b : F} {r : ℝ} (x : v a < r) (y : v b < r) : v (a - b) < r := sub_eq_add_neg a b ▸ st_lt hv x (by rwa [v.map_neg])
theorem abv_natCast_pow_sub_le (i : ℕ) : v ((i : F) ^ p - i) ≤ v p := by
  obtain ⟨c, hc⟩ : (p : ℤ) ∣ (i : ℤ) ^ p - i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [ZMod.pow_card]
  have : ((i : F) ^ p - i) = p * (c : F) := by exact_mod_cast congrArg (Int.cast : ℤ → F) hc
  rw [this, map_mul]
  exact mul_le_of_le_one_right (v.nonneg _) (intCast_mem (st_O hv) c)
variable {K : Type} [CommSemiring K] [Algebra K F] (D : Derivation K F F)
theorem abv_derivation_term_pow_sub_lt_one (vp : v p < 1) {G z b : F} (g0 : D G ≠ 0) (hz : v z ≤ 1) (hG : v G ≤ 1) (e : v (z ^ p - G) < 1) (hb : v b ≤ 1)
    (db : v (D b) ≤ v (D G)) (gt : v (D G) < v (D z)) (i : ℕ) :
    v (D (b * z ^ i) / D z) ≤ 1 ∧ v ((D (b * z ^ i) / D z) ^ p - D (G ^ i * b ^ p) / D G) < 1 := by
  have t0 : D z ≠ 0 := v.pos_iff.1 ((v.nonneg _).trans_lt gt)
  have h1 : D (b * z ^ i) / D z = i * b * z ^ (i - 1) + D b / D z * z ^ i := by
    rw [D.leibniz, D.leibniz_pow]; simp only [smul_eq_mul, nsmul_eq_mul]; field_simp
  have h2 : D (G ^ i * b ^ p) / D G = i * G ^ (i - 1) * b ^ p + p * (G ^ i * b ^ (p - 1) * (D b / D G)) := by
    rw [D.leibniz, D.leibniz_pow, D.leibniz_pow]; simp only [smul_eq_mul, nsmul_eq_mul]; field_simp; ring
  have x0 : v (i * b * z ^ (i - 1)) ≤ 1 := st_mul (st_mul (st_nat hv i) hb) (st_p1 hz _)
  have q1 : v (D b / D z) < 1 := by rw [map_div₀, div_lt_one (v.pos t0)]; exact db.trans_lt gt
  have q2 : v (D b / D z * z ^ i) < 1 := by rw [mul_comm]; exact (st_mul (st_p1 hz i) le_rfl).trans_lt q1
  have q3 : v (D b / D G) ≤ 1 := by rw [map_div₀]; exact div_le_one_of_le₀ db (v.nonneg _)
  have x1 : v (D (b * z ^ i) / D z) ≤ 1 := h1 ▸ st_le hv x0 q2.le
  refine ⟨x1, ?_⟩
  have a1 : v ((D (b * z ^ i) / D z) ^ p - (i * b * z ^ (i - 1)) ^ p) < 1 := (st_pow hv x1 x0 p).trans_lt (by rwa [h1, add_sub_cancel_left])
  have a2 : v (((i : F) ^ p - i) * (b ^ p * (z ^ p) ^ (i - 1))) < 1 := by
    rw [mul_comm]; exact (st_mul (st_mul (st_p1 hb p) (st_p1 (st_p1 hz p) _)) (abv_natCast_pow_sub_le hv i)).trans_lt vp
  have a3 : v (i * b ^ p * ((z ^ p) ^ (i - 1) - G ^ (i - 1))) < 1 :=
    (st_mul (st_mul (st_nat hv i) (st_p1 hb p)) (st_pow hv (st_p1 hz p) hG _)).trans_lt e
  have a4 : v (p * (G ^ i * b ^ (p - 1) * (D b / D G))) < 1 := by
    rw [mul_comm]; exact (st_mul (st_mul (st_mul (st_p1 hG i) (st_p1 hb _)) q3) le_rfl).trans_lt vp
  have := val_sub_lt_of_lt_of_lt hv (st_lt hv (st_lt hv a1 a2) a3) a4
  rw [h2]
  convert this using 2
  ring
theorem abv_derivation_sum_pow_sub_lt_one (vp : v p < 1) {G z a : F} (g0 : D G ≠ 0) (hz : v z ≤ 1) (hG : v G ≤ 1) (e : v (z ^ p - G) < 1) (b : Fin p → F) (hb : ∀ i, v (b i) ≤ 1)
    (db : ∀ i, v (D (b i)) ≤ v (D G)) (gt : v (D G) < v (D z)) (ha : v (D (a - ∑ i, G ^ i.1 * b i ^ p)) < v (D G)) :
    v ((D (∑ i, b i * z ^ i.1) / D z) ^ p - D a / D G) < 1 := by
  have k (i : Fin p) := abv_derivation_term_pow_sub_lt_one hv D vp g0 hz hG e (hb i) (db i) gt i.1
  have a1 := st_frob hv vp Finset.univ (fun i : Fin p => D (b i * z ^ i.1) / D z) fun i => (k i).1
  have a2 := abv_sum_sub_sum_lt_one hv Finset.univ (fun i : Fin p => (D (b i * z ^ i.1) / D z) ^ p) (fun i : Fin p => D (G ^ i.1 * b i ^ p) / D G) fun i _ => (k i).2
  have a3 : v (D (a - ∑ i, G ^ i.1 * b i ^ p) / D G) < 1 := by rwa [map_div₀, div_lt_one (v.pos g0)]
  rw [← Finset.sum_div, ← map_sum] at a1 a2
  have := val_sub_lt_of_lt_of_lt hv (st_lt hv a1 a2) a3
  convert this using 2
  rw [map_sub]; ring
end
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F}
theorem frobenius_derivation_layer_sub_base_lt (p2 : p ≠ 2) (hv : IsNonarchimedean v) (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) {ζ η : Qb p} {G y z ξ a : F} {σ : F ≃ₐ[L] F} (sp : IsRadicialStep v D L ζ η G y z σ) (y0 : y ≠ 0)
    (hξ : ξ = p * D y / y) (ha : a ∈ L) (va : v a ≤ 1) : (∃ a' ∈ L⟮y⟯.restrictScalars (Qb p), v (a' ^ p - a) < 1) ∧
    ∀ a' ∈ L⟮y⟯.restrictScalars (Qb p), v (a' ^ p - a) < 1 → v ((p * D a') ^ p - ξ ^ (p - 1) * D a) < v ξ ^ (p - 1) * v (D G) := by
  obtain ⟨smz, e0, dg, ex⟩ := y_ST p F v D L p2 hv hc ζ η G y z σ _ _ sp rfl rfl
  obtain ⟨hζ, l1, l2, smG, ey, ez, -⟩ := sp
  have p1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.out.one_lt
  have η0 : 0 < ‖η‖ := (norm_nonneg _).trans_lt l1
  have vpz : v (p : F) ≤ ‖ζ - 1‖ ^ (p - 1) := by
    have := (abv_primitiveRoot_eq_one_and_abv_prime_le hv (hζ.map_of_injective (algebraMap (Qb p) F).injective)).2
    rwa [← map_one (algebraMap (Qb p) F), ← map_sub, hc] at this
  have δ1 : v (p : F) / ‖η‖ ^ (p - 1) < 1 := (div_lt_one (pow_pos η0 _)).2 (vpz.trans_lt (pow_lt_pow_left₀ l1 (norm_nonneg _) p1))
  have vp : v (p : F) < 1 := (vpz.trans_lt (pow_lt_pow_left₀ l1 (norm_nonneg _) p1)).trans_le (pow_le_one₀ η0.le l2)
  have e := e0.trans_lt δ1
  have g0 : D G ≠ 0 := smG.2.2.2.1
  have t0 : D z ≠ 0 := smz.2.2.2.1
  have gt : v (D G) < v (D z) := by rw [dg]; exact mul_lt_of_lt_one_left (v.pos t0) δ1
  have hz : v z ≤ 1 := smz.1.2.1
  have hG : v G ≤ 1 := smG.1.2.1
  have inL (b : L) : b.1 ∈ L⟮y⟯.restrictScalars (Qb p) := IntermediateField.algebraMap_mem L⟮y⟯ b
  have db (b : L) (h : v b.1 ≤ 1) : v (D b.1) ≤ v (D G) := ((smG.2.2.2.2 b.1 b.2).2).trans (mul_le_of_le_one_left (v.nonneg _) h)
  refine ⟨?_, fun a' m l => ?_⟩
  · have s0 := s0_holds p F v D L p2 hv hc G smG
    obtain ⟨b, hb⟩ := (s0.2 a ha).1
    have l : v (a - ∑ i, G ^ i.1 * (b i).1 ^ p) < 1 := hb.trans_lt (mul_lt_one_of_nonneg_of_lt_one_right va (v.nonneg _) vp)
    have b1 (j) : v (b j).1 ≤ 1 := (pow_le_one_iff_of_nonneg (v.nonneg _) hp.out.ne_zero).1 ((s0.1 b j).trans (st_of_sub hv l va))
    refine ⟨∑ i, (b i).1 * z ^ i.1, sum_mem fun i _ => mul_mem (inL _) (pow_mem smz.1.1 _), ?_⟩
    have := val_sub_lt_of_lt_of_lt hv (st_key hv vp hz e (fun i => (b i).1) b1) l
    rwa [sub_sub_sub_cancel_right] at this
  · obtain ⟨b, rfl, hb⟩ := (ex a' m).1
    set a' := ∑ i, (b i).1 * z ^ i.1 with ha'
    have va' : v a' ≤ 1 := (pow_le_one_iff_of_nonneg (v.nonneg _) hp.out.ne_zero).1 (by
      rw [← map_pow]; have := st_le hv l.le va; rwa [sub_add_cancel] at this)
    have b1 (j) : v (b j).1 ≤ 1 := (hb j).trans va'
    have k := st_key hv vp hz e (fun i => (b i).1) b1
    have l' : v (a - ∑ i, G ^ i.1 * (b i).1 ^ p) < 1 := by
      have := val_sub_lt_of_lt_of_lt hv k l
      rwa [sub_sub_sub_cancel_left] at this
    have m' : a - ∑ i, G ^ i.1 * (b i).1 ^ p ∈ L := sub_mem ha (sum_mem fun i _ => mul_mem (pow_mem smG.1.1 _) (pow_mem (b i).2 _))
    have key := abv_derivation_sum_pow_sub_lt_one hv D vp g0 hz hG e (fun i => (b i).1) b1 (fun i => db _ (b1 i)) gt
      (((smG.2.2.2.2 _ m').2).trans_lt (mul_lt_of_lt_one_left (v.pos g0) l'))
    have η1 : algebraMap (Qb p) F η ≠ 0 := (map_ne_zero _).2 (norm_pos_iff.1 η0)
    have dy : D y = algebraMap (Qb p) F η * D z := by rw [ez, map_add, D.map_one_eq_zero, zero_add, D.map_smul, Algebra.smul_def]
    have E : algebraMap (Qb p) F η ^ (p - 1) * D G = p * y ^ (p - 1) * D z := by
      have d1 : D (y ^ p) = algebraMap (Qb p) F η ^ p * D G := by rw [ey, map_add, D.map_one_eq_zero, zero_add, D.map_smul, Algebra.smul_def, map_pow]
      have d2 : D (y ^ p) = p * y ^ (p - 1) * D y := by rw [D.leibniz_pow]; simp only [nsmul_eq_mul, smul_eq_mul]; ring
      rw [← pow_sub_one_mul hp.out.ne_zero (algebraMap (Qb p) F η)] at d1
      exact mul_left_cancel₀ η1 (by linear_combination -d1 + d2 + p * y ^ (p - 1) * dy)
    have I : ξ ^ (p - 1) * D G = (p * D z) ^ p := by
      rw [hξ, dy, div_pow, ← pow_sub_one_mul hp.out.ne_zero (p * D z), div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ y0)]
      simp only [mul_pow]
      linear_combination (p : F) ^ (p - 1) * D z ^ (p - 1) * E
    have pt : (p : F) * D z ≠ 0 := mul_ne_zero (v.pos_iff.1 (by
      by_contra h; exact g0 (v.eq_zero.1 (by rw [dg, le_antisymm (not_lt.1 h) (v.nonneg _)]; simp)))) t0
    have c1 : (p * D z) ^ p * (D a' / D z) ^ p = (p * D a') ^ p := by rw [← mul_pow]; congr 1; field_simp
    have c2 : (p * D z) ^ p * (D a / D G) = ξ ^ (p - 1) * D a := by rw [← I]; field_simp
    rw [← map_pow, ← map_mul, I, ← c1, ← c2, ← mul_sub, map_mul]
    exact mul_lt_of_lt_one_right (v.pos (pow_ne_zero _ pt)) key
end ProPGrothendieck.CurveTowers.W
