import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part15

noncomputable section
namespace ProPGrothendieck.CurveTowers.F
open IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
theorem st_of (s0 : S0) : ST := by
  rintro p _ F _ _ v D L p2 hv hc ζ η G y z σ _ δ ⟨hζ, h1, h2, sm, hy, yz, hσ⟩ rfl hδ
  have hp : p.Prime := Fact.out
  have ai := (algebraMap (Qb p) F).injective
  have : CharZero F := charZero_of_injective_algebraMap ai
  have sb := (s0 p F v D L p2 hv hc G sm).1
  obtain ⟨⟨Gm, G1, Gr⟩, sN, s3, DG, sD⟩ := sm
  obtain ⟨c1, cp⟩ := abv_primitiveRoot_eq_one_and_abv_prime_le hv (hζ.map_of_injective ai)
  have tr := st_trace (hζ.map_of_injective (algebraMap (Qb p) L).injective) σ (hσ.trans (algebraMap_smul _ _ _).symm)
  have eL := L.algebraMap_mem η
  have De := D.map_algebraMap η
  rw [← hc, map_sub, map_one, ← hc] at h1
  rw [← hc] at h2 hδ
  rw [← hc (ζ - 1), map_sub (algebraMap (Qb p) F), map_one (algebraMap (Qb p) F), ← hc η]
  simp only [Algebra.smul_def, map_pow] at hy yz hσ
  generalize algebraMap (Qb p) F η = e at *
  generalize algebraMap (Qb p) F ζ = c at *
  have e0 : 0 < v e := (v.nonneg _).trans_lt h1
  have en : e ≠ 0 := v.pos_iff.1 e0
  have q0 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.one_lt
  have pe : v p < v e ^ (p - 1) := cp.trans_lt (pow_lt_pow_left₀ h1 (v.nonneg _) q0)
  have p1 : v p < 1 := pe.trans_le (pow_le_one₀ e0.le h2)
  have d1 : δ < 1 := hδ ▸ (div_lt_one (pow_pos e0 _)).2 pe
  have d0 : 0 ≤ δ := hδ ▸ div_nonneg (v.nonneg _) (pow_pos e0 _).le
  have ep : e ^ p = e ^ (p - 1) * e := (pow_sub_one_mul hp.ne_zero e).symm
  have dd : δ * v e ^ (p - 1) = v p := hδ ▸ div_mul_cancel₀ _ (pow_pos e0 _).ne'
  have ie : e⁻¹ ^ p * (1 + e ^ p * G) = e⁻¹ ^ p + G := by rw [mul_add, mul_one, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero p en)]
  have y1 : v y = 1 := by
    refine (pow_eq_one_iff_of_nonneg (v.nonneg y) hp.ne_zero).1 ?_
    rw [← v.map_pow, hy]
    refine le_antisymm (st_le hv v.map_one.le (st_mul (st_p1 h2 p) G1)) (not_lt.1 fun o => ?_)
    rcases h2.eq_or_lt with h | h
    · have := Gr _ (neg_mem (inv_mem eL))
      rw [(hp.odd_of_ne_two p2).neg_pow, show G - -e⁻¹ ^ p = e⁻¹ ^ p * (1 + e ^ p * G) by rw [ie]; ring, v.map_mul, v.map_pow, map_inv₀, h, inv_one, one_pow, one_mul] at this
      exact this.not_gt o
    · have : v (-(G * e ^ p)) < 1 := by
        rw [v.map_neg]
        exact (st_mul G1 (v.map_pow e p).le).trans_lt (pow_lt_one₀ e0.le h hp.ne_zero)
      simpa [mul_comm G] using st_lt hv o this
  have ez : e * z = y - 1 := by rw [yz]; ring
  have zd : v (z ^ p - G) ≤ δ * v z := by
    have := st_bin (p := p) hv v.map_one.le (ez ▸ sub_mem (show y ∈ st_O hv from y1.le) (one_mem _) : v (e * z) ≤ 1)
    rw [← yz, hy, show 1 + e ^ p * G - (1 ^ p + (e * z) ^ p) = e ^ p * (G - z ^ p) by ring, ep, v.map_mul, v.map_mul, v.map_mul, v.map_pow, v.map_sub, ← dd] at this
    refine le_of_mul_le_mul_left (this.trans_eq (by ring)) (mul_pos (pow_pos e0 _) e0)
  have z1 : v z ≤ 1 := not_lt.1 fun o => by
    have a : v z < v (z ^ p) := (v.map_pow z p).symm ▸ lt_self_pow₀ o hp.one_lt
    have := st_lt hv ((zd.trans (mul_le_of_le_one_left (v.nonneg z) d1.le)).trans_lt a) (G1.trans_lt (o.trans a))
    simp at this
  replace zd : v (z ^ p - G) ≤ δ := zd.trans (mul_le_of_le_one_right d0 z1)
  have key := st_key hv p1 z1 (zd.trans_lt d1)
  have y0 : y ≠ 0 := v.pos_iff.1 (y1 ▸ one_pos)
  have Dz : p * y ^ (p - 1) * D z = e ^ (p - 1) * D G := by
    have a : D y = e * D z := by simp [yz, De]
    have b := congrArg D hy
    simp only [Derivation.leibniz_pow, Derivation.leibniz, map_add, D.map_one_eq_zero, De, a, smul_eq_mul, nsmul_eq_mul, mul_zero, zero_add, add_zero] at b
    exact mul_left_cancel₀ en (by rw [ep] at b; linear_combination b)
  have vD : v (D G) = δ * v (D z) := by
    have := congrArg v Dz
    rw [v.map_mul, v.map_mul, v.map_mul, v.map_pow, v.map_pow, y1, one_pow, mul_one, ← dd] at this
    exact mul_left_cancel₀ (pow_pos e0 (p - 1)).ne' (by linear_combination -this)
  have rt : (z + e⁻¹) ^ p = e⁻¹ ^ p + G := by
    rw [show z + e⁻¹ = e⁻¹ * y by rw [yz]; field_simp; ring, mul_pow, hy, ie]
  have bd : ∀ (b : Fin p → L) j, v (b j) ≤ v (∑ i, (b i).1 * z ^ i.1) := fun b j => by
    obtain ⟨k, -, m⟩ := Finset.univ.exists_max_image (fun i => v (b i)) ⟨j, Finset.mem_univ j⟩
    refine (m j (Finset.mem_univ j)).trans ?_
    by_cases o : (b k).1 = 0
    · rw [o, v.map_zero]
      exact v.nonneg _
    have a := sb (fun i => b i / b k) k
    have u := key (fun i => b i / b k) fun i => by
      rw [map_div₀]
      exact (div_le_one (v.pos o)).2 (m i (Finset.mem_univ i))
    simp only [IntermediateField.coe_div, div_self o, v.map_one, one_pow] at a
    rw [show ∑ i, (b i).1 * z ^ i.1 = b k * ∑ i, (b i).1 / b k * z ^ i.1 by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by field_simp, v.map_mul]
    refine le_mul_of_one_le_right (v.nonneg _) (not_lt.1 fun n => a.not_gt ?_)
    rw [v.map_sub] at u
    simpa using st_lt hv u ((v.map_pow _ p).trans_lt (pow_lt_one₀ (v.nonneg _) n hp.ne_zero))
  have mL : ∀ a ∈ L, a ∈ L⟮y⟯ := fun a m => L⟮y⟯.algebraMap_mem ⟨a, m⟩
  have yL := mem_adjoin_simple_self L y
  have zL : z ∈ L⟮y⟯ := by
    rw [show z = e⁻¹ * (y - 1) by rw [← ez, inv_mul_cancel_left₀ en]]
    exact mul_mem (inv_mem (mL e eL)) (sub_mem yL (one_mem _))
  have sp : ∀ a ∈ L⟮y⟯, ∃ b : Fin p → L, a = ∑ i, (b i).1 * z ^ i.1 := fun a m => st_span (K := L) ⟨_, inv_mem eL⟩ ⟨_, add_mem (pow_mem (inv_mem eL) p) Gm⟩ rt
    ((adjoin_simple_le_iff.2 (yz ▸ add_mem (one_mem _) (mul_mem (L⟮z⟯.algebraMap_mem ⟨e, eL⟩) (mem_adjoin_simple_self L z))) : L⟮y⟯ ≤ L⟮z⟯) m)
  have fr : ∀ a ∈ L⟮y⟯, v a ≤ 1 → ∃ b ∈ L, v (a ^ p - b) < 1 := fun a m o => by
    obtain ⟨b, rfl⟩ := sp a m
    exact ⟨_, sum_mem fun i _ => mul_mem (pow_mem Gm _) (pow_mem (b i).2 _), key _ fun i => (bd b i).trans o⟩
  have r1 : ∀ a n, n ≠ 0 → v (a ^ n) ≤ 1 → v a ≤ 1 := fun a n o u => (pow_le_one_iff_of_nonneg (v.nonneg a) o).1 (v.map_pow a n ▸ u)
  have σz : v (σ z - z) * v e = v (c - 1) := by
    have : e * σ z = c * y - 1 := by rw [← hσ, ← map_one σ, ← map_sub, ← ez, map_mul, show σ e = e from σ.commutes ⟨e, eL⟩]
    rw [← v.map_mul, show (σ z - z) * e = (c - 1) * y by linear_combination this - ez, v.map_mul, y1, mul_one]
  refine ⟨⟨⟨zL, z1, fun b m => not_lt.1 fun o => ?_⟩, fun A => ?_, fun a a1 h => s3 a a1 fun n => ?_, fun o => DG (v.eq_zero.1 (by rw [vD, o, v.map_zero, mul_zero])), fun a m => ?_⟩, zd, vD, fun a m => ?_⟩
  · obtain ⟨g, gL, u⟩ := fr b m (r1 b p hp.ne_zero (st_of_sub hv o z1))
    have w := st_tr hv o u
    exact (Gr g gL).not_gt (st_tr hv (v.map_sub _ _ ▸ zd.trans_lt d1) ((st_pow hv z1 (st_of_sub hv w z1) p).trans_lt w))
  · classical
    choose b hb using fun a : L⟮y⟯.restrictScalars (Qb p) => sp a.1 a.2
    obtain ⟨N, ϖ, NL, AN, wN, hN⟩ := sN (insert ⟨e, eL⟩ (insert ⟨G, Gm⟩ (A.biUnion fun a => Finset.univ.image (b a))))
    have eN : e ∈ N := AN ⟨e, eL⟩ (by simp)
    have GN : G ∈ N := AN ⟨G, Gm⟩ (by simp)
    have sq : ∀ a ∈ N⟮z⟯, ∃ b : Fin p → N, a = ∑ i, (b i).1 * z ^ i.1 := fun a => st_span (K := N) ⟨_, inv_mem eN⟩ ⟨_, add_mem (pow_mem (inv_mem eN) p) GN⟩ rt
    have mN : ∀ f : Fin p → F, (∀ i, f i ∈ N) → ∑ i, f i * z ^ i.1 ∈ N⟮z⟯ := fun f m => sum_mem fun i _ => mul_mem (N⟮z⟯.algebraMap_mem ⟨_, m i⟩) (pow_mem (mem_adjoin_simple_self N z) _)
    refine ⟨N⟮z⟯.toSubfield, ϖ, fun a m => ?_, fun a m => hb a ▸ mN _ fun i => AN _ (by simp only [Finset.mem_insert, Finset.mem_biUnion]; exact .inr (.inr ⟨a, m, by simp⟩)),
      N⟮z⟯.algebraMap_mem ⟨_, wN⟩, fun a m => ?_⟩ <;> obtain ⟨g, rfl⟩ := sq a m
    · exact (sum_mem fun i _ => mul_mem (mL _ (NL (g i).2)) (pow_mem zL _) : _ ∈ L⟮y⟯)
    have gb : ∀ j, v (g j) ≤ v (∑ i, (g i).1 * z ^ i.1) := bd fun i => ⟨g i, NL (g i).2⟩
    refine ⟨fun o => ?_, fun o => ?_⟩
    · obtain ⟨k, -, x⟩ := Finset.univ.exists_max_image (fun i => v (g i)) ⟨⟨0, hp.pos⟩, Finset.mem_univ _⟩
      have := le_antisymm (gb k) (st_sum hv _ _ (v.nonneg _) fun i n => mul_comm (z ^ i.1) _ ▸ st_mul (st_p1 z1 _) (x i n))
      exact this ▸ (hN _ (g k).2).1 (v.pos_iff.1 (this ▸ v.pos o))
    · choose t ht using fun i => (hN _ (g i).2).2 ((gb i).trans o)
      refine ⟨fun i => ⟨_, mN _ fun j => (t i j).2⟩, abv_sum_sub_sum_lt_one hv _ _ _ fun i _ => ?_⟩
      rw [mul_comm, ← mul_sub]
      refine (st_mul (st_p1 z1 _) le_rfl).trans_lt (st_tr hv (ht i) (v.map_sub _ _ ▸ key _ fun j => r1 _ p hp.ne_zero ?_))
      exact (v.map_pow _ p).trans_le ((sb (fun j => ⟨t i j, NL (t i j).2⟩) j).trans (st_of_sub hv (ht i) ((gb i).trans o)))
  · obtain ⟨b, m, o⟩ := h (n + 1)
    have b1 := r1 b _ (pow_ne_zero _ hp.ne_zero) (st_of_sub hv o a1)
    obtain ⟨g, gL, u⟩ := fr b m b1
    rw [pow_succ', pow_mul] at o
    exact ⟨g, gL, st_tr hv o ((st_pow hv (st_p1 b1 p) (st_of_sub hv u (st_p1 b1 p)) _).trans_lt u)⟩
  · obtain ⟨b, e⟩ := sp a m
    have hb : ∀ i, v (b i) ≤ v a := e ▸ bd b
    have DL : D z ∈ L⟮y⟯ := by
      rw [(eq_inv_mul_iff_mul_eq₀ (mul_ne_zero (Nat.cast_ne_zero.2 hp.ne_zero) (pow_ne_zero _ y0))).2 Dz]
      exact mul_mem (inv_mem (mul_mem (_root_.natCast_mem _ p) (pow_mem yL _))) (mL _ (mul_mem (pow_mem eL _) (sD G Gm).1))
    rw [show D a = ∑ i, (i.1 * z ^ (i.1 - 1) * (b i * D z) + z ^ i.1 * D (b i)) by
      rw [e, map_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Derivation.leibniz_pow, Derivation.leibniz, smul_eq_mul, nsmul_eq_mul]; ring]
    refine ⟨(sum_mem fun i _ => add_mem (mul_mem (mul_mem (_root_.natCast_mem _ _) (pow_mem zL _)) (mul_mem (mL _ (b i).2) DL)) (mul_mem (pow_mem zL _) (mL _ (sD _ (b i).2).1)) : _ ∈ L⟮y⟯),
      st_sum hv _ _ (mul_nonneg (v.nonneg _) (v.nonneg _)) fun i _ => st_le hv (st_mul (st_mul (st_nat hv _) (st_p1 z1 _)) ((v.map_mul _ _).trans_le (mul_le_mul_of_nonneg_right (hb i) (v.nonneg _))))
        (st_mul (st_p1 z1 _) ((sD _ (b i).2).2.trans (mul_le_mul (hb i) (vD ▸ mul_le_of_le_one_left (v.nonneg _) d1.le) (v.nonneg _) (v.nonneg _))))⟩
  · obtain ⟨b, o⟩ := sp a m
    have hb : ∀ i, v (b i) ≤ v a := o ▸ bd b
    have ln : ∀ τ : F ≃ₐ[L] F, τ a = ∑ i, (b i).1 * τ (z ^ i.1) := fun τ => by
      rw [o, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, show τ (b i) = b i from τ.commutes _]
    refine ⟨⟨b, o, hb⟩, ?_, ?_⟩
    · have s1 : v (σ z) ≤ 1 := st_of_sub hv (v.map_sub _ _ ▸ lt_of_mul_lt_mul_right (σz.trans_lt (h1.trans_eq (one_mul _).symm)) e0.le) z1
      rw [← σz, mul_right_comm]
      refine mul_le_mul_of_nonneg_right ?_ e0.le
      rw [show σ a - a = ∑ i, (σ z ^ i.1 - z ^ i.1) * b i by
        rw [ln, sub_eq_iff_eq_add, o, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [map_pow]; ring]
      exact st_sum hv _ _ (mul_nonneg (v.nonneg _) (v.nonneg _)) fun i _ => (v.map_mul _ _).trans_le (mul_le_mul (st_pow hv s1 z1 _) (hb i) (v.nonneg _) (v.nonneg _))
    · simp only [ln]
      rw [Finset.sum_comm]
      refine st_sum hv _ _ (mul_nonneg d0 (v.nonneg _)) fun j _ => ?_
      rw [← Finset.mul_sum, v.map_mul, mul_comm]
      refine mul_le_mul ?_ (hb j) (v.nonneg _) d0
      have := congrArg v (tr j j.2)
      simp only [← ez, mul_pow, map_mul (σ ^ _), fun i : ℕ => show (σ ^ i) (e ^ j.1) = e ^ j.1 from (σ ^ i).commutes ⟨_, pow_mem eL _⟩, ← Finset.mul_sum] at this
      rw [v.map_mul, v.map_mul, v.map_pow, v.map_pow, v.map_neg, v.map_one, one_pow, one_mul, ← dd] at this
      refine le_of_mul_le_mul_left (this.trans_le ?_) (pow_pos e0 j)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one e0.le h2 (Nat.le_sub_one_of_lt j.2)) d0
end ProPGrothendieck.CurveTowers.F
