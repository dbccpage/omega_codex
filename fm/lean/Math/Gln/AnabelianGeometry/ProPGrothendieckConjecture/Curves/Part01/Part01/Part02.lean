import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part12

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Polynomial
open AbsoluteGrothendieck.L0 (Qb)
theorem a1_of (ds : P.OrdinaryDiscs) (a0 : P.A0) : P.A1 := by
  intro p hp Y T v D x fu na vc xm dx O gd ζ η G y z m G1 e ur
  have s0 := s0_holds
  have p0 := hp.out.ne_zero
  have ds' := (ds p Y T v D x fu na vc xm dx O gd).2
  have fix := tower_mem_fixedField_iff T O.toSubgroup
  have a0' := a0 p Y T v D x fu na vc xm dx O gd ζ y
  generalize fx (Qb p) T.af O.toSubgroup = L at *
  have z' := z.map_of_injective (algebraMap _ T.KK).injective
  have zc : algebraMap _ T.KK ζ - 1 = algebraMap _ _ (ζ - 1) := by rw [map_sub, map_one]
  have ym : y ^ p ∈ L := e ▸ add_mem (one_mem L) (L.smul_mem m)
  have sm := gd.1.2.2.2.2
  simp only [dx, v.map_one, mul_one] at sm
  have vs : ‖η‖ < 1 → v (y ^ p) = 1 := fun l => by
    rw [e, abv_eq_of_abv_sub_lt₂ na (b := 1), v.map_one]
    rw [add_sub_cancel_left, abv_smul_eq_norm_mul vc, norm_pow, v.map_one]
    exact mul_lt_one_of_nonneg_of_lt_one_left (by positivity) (pow_lt_one₀ (norm_nonneg _) l p0) G1
  have N : v (y ^ p) = 1 → ∀ W, IsSpecialFibrePoint₂ p v W → ∃ g ∈ L, ∃ G' ∈ ModelLocalRing L x W, ∃ μ : Qb p, y ^ p = g ^ p * (1 + μ ^ p • G') ∧ W.valuation (1 + μ ^ p • G') = 1 ∧ v g = 1 ∧
      (μ = ζ - 1 ∨ ‖ζ - 1‖ < ‖μ‖ ∧ ‖μ‖ ≤ ‖η‖ ∧ CurveTowers.F.ResidueNotPthPower v L G') := fun h W P => by
    obtain ⟨g, n, G', n', μ, f, u, o⟩ := a0' W z (fun o => by simp [o, p0] at h) ym P fun V h => ur V h.1
    rw [f, v.map_mul, a1_unit P u, mul_one, v.map_pow, pow_eq_one_iff_of_nonneg (v.nonneg _) p0] at h
    have g0 : g ≠ 0 := fun o => by simp [o] at h
    exact ⟨g, n, G', n', μ, f, u, h, o.imp_right fun o => ⟨o.1, a1_le na vc z o.1 (inv_mem n) (by simp [h]) o.2.2 G1
      (by rw [← e, f, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero p g0)]), o.2.2⟩⟩
  refine ⟨fun h h1 r => ⟨div_mem (sm G m).1 ym, fun W s P u => ?_⟩, fun h W P => ?_⟩
  · have η0 : algebraMap _ T.KK η ≠ 0 := by simpa using (norm_nonneg _).trans_lt h
    have y1 : v (y ^ p) = 1 := h1.eq_or_lt.elim (fun l => le_antisymm (e ▸ st_le na v.map_one.le (by rwa [abv_smul_eq_norm_mul vc, norm_pow, l, one_pow, one_mul])) (by
      have := r.2.2 _ (neg_mem (inv_mem (L.algebraMap_mem η)))
      rwa [show G - (-(algebraMap _ T.KK η)⁻¹) ^ p = y ^ p / algebraMap _ _ η ^ p by
        rw [(hp.out.odd_of_ne_two Y.odd).neg_pow, e, Algebra.smul_def, map_pow, inv_pow]; field_simp; ring, map_div₀, v.map_pow (algebraMap _ _ η), vc, l, one_pow, div_one] at this)) vs
    obtain ⟨g, n, G', n', μ, f, w, g1, o⟩ := N y1 W P
    obtain ⟨l1, l2⟩ := a1_lr P n'
    have k := a1_le na vc z h n g1.le r (P.1 _ l2) (e ▸ f)
    obtain ⟨-, k', r'⟩ := o.resolve_left fun o => (o ▸ h).not_ge k
    obtain ⟨A, t, φ, c, u', ft, b, -⟩ := ds' W P
    have b' : ∀ a ∈ ModelLocalRing L x W, ∃ b ∈ W, b * D t = D a := fun a n => let ⟨a', i, _⟩ := (b ⟨a, c.ge n⟩).2.2.2; ⟨a', (a1_lr P (c.le a'.2)).2, i⟩
    obtain ⟨a, aw, i⟩ := b' G' n'
    have d1 := (((s0 p _ v D L Y.odd na vc x gd.1).2 G' l1).2.1 r'.2.1).1 r'
    have t1 : v (D t) = 1 := le_antisymm ((sm _ u'.1).2.trans (P.1 _ (a1_lr P (c.le t.2)).2)) (by
      rw [dx, v.map_one, ← i] at d1
      exact d1.ge.trans (st_mul (P.1 _ aw) le_rfl))
    have q := a1_par P gd dx u u' (fun o => PowerSeries.X_ne_zero (ft.symm.trans (by rw [show t = 0 from Subtype.ext o, map_zero]))) t1 b'
    have t0 : D t ≠ 0 := fun o => by simp [o] at t1
    rw [← div_div_div_cancel_right₀ t0, ← W.valuation_le_one_iff, map_div₀, q, div_one, W.valuation_le_one_iff]
    have f' := e.symm.trans f
    simp only [Algebra.smul_def, map_pow] at f'
    obtain ⟨j, j'⟩ := a1_key na z' (by rwa [zc, vc, vc]) (by rwa [vc, vc]) g1.le G1 r'.2.1 f'
    have vp : v p < 1 := (abv_primitiveRoot_eq_one_and_abv_prime_le na z').2.trans_lt (pow_lt_one₀ (v.nonneg _) (by rw [zc, vc]; exact h.trans_le h1) (Nat.sub_ne_zero_of_lt hp.out.one_lt))
    have dp : ∀ a ∈ L, v a ≤ 1 → v (D (a ^ p)) < 1 := fun a n l => by
      rw [D.leibniz_pow, nsmul_eq_mul, mul_comm]
      exact (st_mul (st_mul (st_p1 l _) ((sm a n).2.trans l)) le_rfl).trans_lt vp
    have ν : ‖μ / η‖ ≤ 1 := by rwa [norm_div, div_le_one ((norm_nonneg _).trans_lt h)]
    rw [← map_div₀] at j'
    have H := div_mem (sub_mem n (one_mem L)) (L.algebraMap_mem η)
    have K := mul_mem (L.algebraMap_mem (μ / η)) n
    have E := st_lt na (st_lt na ((sm _ (sub_mem (sub_mem m (pow_mem H p)) (mul_mem (pow_mem K p) l1))).2.trans_lt j') (dp _ H j))
      ((st_mul r'.2.1 le_rfl).trans_lt (dp _ K (st_mul ((vc _).trans_le ν) g1.le)))
    rw [map_sub, map_sub, D.leibniz, smul_eq_mul, smul_eq_mul, ← i, show ∀ a b c d : T.KK, a - b - (c + d) + b + d = a - c from fun _ _ _ _ => by ring] at E
    have g0 : g ≠ 0 := fun o => by simp [o] at g1
    have w0 : 1 + μ ^ p • G' ≠ 0 := fun o => by simp [o] at w
    rw [show D G / y ^ p / D t = (D G - (algebraMap _ _ (μ / η) * g) ^ p * (a * D t)) / y ^ p / D t + algebraMap _ _ (μ / η) ^ p * a * (1 + μ ^ p • G')⁻¹ by
      rw [f, mul_pow]; field_simp; ring]
    refine add_mem (P.2.1 _ (by rwa [map_div₀, map_div₀, y1, t1, div_one, div_one])) (mul_mem (mul_mem (pow_mem (P.2.2.1 _ ν) p) aw) ?_)
    rw [← W.valuation_le_one_iff, map_inv₀, w, inv_one]
  · subst h
    obtain ⟨g, n, G', n', μ, f, w, g1, o⟩ := N (vs (norm_sub_one_pos_and_lt_one z).2) W P
    obtain rfl := o.resolve_right fun o => o.1.not_ge o.2.1
    refine ⟨⟨g, n, G', n', f⟩, fun d hd k => ?_⟩
    obtain ⟨A, t, φ, c, u', ft, -, b, b'⟩ := ds' W P
    obtain ⟨V, v1, v2⟩ := b 0 (by simp)
    obtain ⟨β, -, -, i⟩ := (b' V 0 v1 v2).2 ⟨G', c.ge n'⟩
    have t0 : t.1 ≠ 0 := fun o => PowerSeries.X_ne_zero (ft.symm.trans (by rw [show t = 0 from Subtype.ext o, map_zero]))
    have j := mul_lt_one_of_nonneg_of_lt_one_right ((W.valuation_le_one_iff _).2 (a1_lr P (c.le i)).2) zero_le u'.2.1
    rw [← map_mul, map_zero, sub_zero, div_mul_cancel₀ _ t0] at j
    obtain ⟨ρ, l⟩ := IsAlgClosed.exists_pow_nat_eq (1 + (ζ - 1) ^ p * β) hp.out.pos
    have g0 : g ≠ 0 := fun o => by simp [o] at g1
    have f' : (y / g) ^ p = 1 + (ζ - 1) ^ p • G' := by rw [div_pow, f, mul_div_cancel_left₀ _ (pow_ne_zero p g0)]
    have q := a1_fix (w := y / g) (r := algebraMap _ _ ρ) z' (T.af d) k (T.lin.1 d _) (T.lin.1 d _) ((fix _).1 (div_pow y g p ▸ div_mem ym (pow_mem n p)) d hd) (f' ▸ w) (by
      rw [f', ← map_pow, l, zc, Algebra.smul_def, map_add, map_one, map_mul, map_pow, add_sub_add_left_eq_sub, ← mul_sub, mul_div_cancel_left₀ _ (pow_ne_zero p (zc ▸ sub_ne_zero.2 (z'.ne_one hp.out.one_lt)))]
      exact j)
    rwa [map_div₀, (fix _).1 n d hd, div_left_inj' g0] at q
end ProPGrothendieck.CurveTowers.A.P
