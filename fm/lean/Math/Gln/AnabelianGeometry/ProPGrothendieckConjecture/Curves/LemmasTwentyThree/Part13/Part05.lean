import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part23
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part16

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open IntermediateField PowerSeries ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂ PlaceLiesInLocalDisc)
open AbsoluteGrothendieck.L0 (Qb)
theorem c1_of (_ : K.SmoothLayersFormModPower) (h0 : B.H0') : C1 := by
  intro p hp Y T v D ζ U s na vc _ sm W dk _ ϖ ϖ0 ϖ1
  have d0 := sm.2.2.2.1
  have DL : ∀ a ∈ fx (Qb p) T.af U.toSubgroup, D a ∈ fx (Qb p) T.af U.toSubgroup := fun a h => (sm.2.2.2.2 a h).1
  have tr : ∀ y, D y ≠ 0 → Transcendental (Qb p) y := fun y h => A.P.k0_tr T h
  have al : ∀ y, D y ≠ 0 → Algebra.IsAlgebraic (Qb p)⟮y⟯ T.KK := fun y h => B.isAlgebraic_adjoin_branchedGaloisCover T (tr y h)
  have em := (h0 p T.KK v D _ Y.odd na vc s (al s d0) d0).1 W dk
  have hc := em.2.1
  have aL := em.1
  have fr := em.2.2.1
  obtain ⟨hs, φ, hX, hC, bd, fd, der, dv⟩ := exists_disc_powerSeries_expansion hc dk
  have tr1 := c1_tr hs hX hC dv
  have Dx : ∀ x : T.KK, ϖ • x = s → D x ≠ 0 := fun x e o => d0 (by rw [← e, D.map_smul, o, smul_zero])
  have G : ∀ w : AbsoluteValue T.KK ℝ, LiesOverCircle T W s ‖ϖ‖ w → ∀ x, ϖ • x = s → (∀ a : Qb p, ‖a‖ ≤ 1 → w (x - algebraMap _ _ a) = 1) ∧ ∀ a : W.A, IsGreatest (Set.range fun n => ‖coeff n (φ a)‖ * ‖ϖ‖ ^ n) (w a) :=
    fun w ck x e => by
      have hx := abv_circleCoordinate_sub_const_eq_one (fun c => (ck.2.1 c).1) ϖ0 e fun c => (ck.2.1 c).2
      exact ⟨hx, isGreatest_norm_coeff_mul_pow ck.1 (fun c => (ck.2.1 c).1) hx (tr x (Dx x e)) ϖ1 e ck.2.2 tr1⟩
  refine ⟨?_, fun w x D' ck e hD => ?_⟩
  · have e : ϖ • (ϖ⁻¹ • s) = s := by rw [smul_smul, mul_inv_cancel₀ ϖ0, one_smul]
    obtain ⟨R, g, RA⟩ := c1_ring W.A φ hc hC hs hX bd ϖ0 ϖ1.le e
    obtain ⟨w, naw, vcw, wR⟩ := c1_abs (tr _ (Dx _ e)) (al _ (Dx _ e)) g
    have hx : ∀ a : Qb p, ‖a‖ ≤ 1 → w (ϖ⁻¹ • s - algebraMap _ _ a) = 1 := fun a h => by
      have k := g.2 a h
      refine le_antisymm ((wR _).2 ((R.valuation_le_one_iff _).1 k.le)) ?_
      have := (wR (ϖ⁻¹ • s - algebraMap _ _ a)⁻¹).2 ((R.valuation_le_one_iff _).1 (by rw [map_inv₀, k, inv_one]))
      rwa [map_inv₀, inv_le_one₀ (w.pos (ne_zero_of_valuation_eq_one₂ k))] at this
    exact ⟨w, naw, fun c => ⟨vcw c, c1_lin naw vcw ϖ0 e hx c⟩, fun a h => (wR a).2 (RA a h)⟩
  obtain ⟨hx, gn⟩ := G w ck x e
  obtain ⟨naw, cw, le1⟩ := id ck
  have vcw := fun c => (cw c).1
  have xL : x ∈ fx (Qb p) T.af U.toSubgroup := by
    rw [show x = ϖ⁻¹ • s by rw [← e, smul_smul, inv_mul_cancel₀ ϖ0, one_smul]]
    exact IntermediateField.smul_mem _ (aL s hs)
  have dr := normalized_derivation_abv_le naw vcw e d0 DL xL fr der gn hD
  have wx : w x = 1 := by simpa using hx 0 (by simp)
  obtain ⟨pt, un, -⟩ := id dk
  have vs : v s = 1 := by
    obtain ⟨m, φe, f1, f2⟩ := em.2.2.2
    exact le_antisymm (pt.1 _ (W.W.mem_of_valuation_le_one _ un.2.1.le)) (by simpa [f1] using (f2 ⟨s, m⟩).2.1.2 ⟨1, rfl⟩)
  have ev : W.W.valuation (s - algebraMap _ _ ϖ) = W.W.valuation s := Valuation.map_sub_eq_of_lt_left _ (valuation_lt_valuation_of_abv_lt_one pt (by rw [vc]; exact ϖ1) vs)
  have dkσ := B.disc_reparametrization_holds p T.KK v D _ Y.odd na vc s (al s d0) d0 W (s - algebraMap _ _ ϖ) (sub_mem hs (hc ϖ ϖ1.le)) dk
    ⟨sub_mem un.1 (IntermediateField.algebraMap_mem _ ϖ), ev ▸ un.2.1, fun a h l => ev ▸ un.2.2 a h l⟩
  obtain ⟨hs2, φ2, hX2, hC2, -, fd2, -, dv2⟩ := exists_disc_powerSeries_expansion hc dkσ
  have e2 : ϖ • (x - 1) = s - algebraMap _ _ ϖ := by rw [smul_sub, e, Algebra.algebraMap_eq_smul_one]
  have hx2 := abv_circleCoordinate_sub_const_eq_one vcw ϖ0 e2 fun c => by
    rw [show s - algebraMap _ T.KK ϖ - algebraMap _ _ c = s - algebraMap _ _ (ϖ + c) by rw [map_add]; ring, (cw _).2, max_norm_norm_add_eq_max]
  have DX2 : D (x - 1) ≠ 0 := by rw [map_sub, D.map_one_eq_zero, sub_zero]; exact Dx x e
  have gn2 := isGreatest_norm_coeff_mul_pow naw vcw hx2 (tr _ DX2) ϖ1 e2 le1 (c1_tr hs2 hX2 hC2 dv2)
  obtain ⟨A', le, em'⟩ := c1_em vcw ϖ0 ϖ1.le e2 aL hc hC2 hs2 hX2 fr fd2 gn2
  obtain ⟨W', dkw, inc⟩ := (h0 p T.KK w D' _ Y.odd naw vcw (x - 1) (al _ DX2) (by rw [map_sub, D'.map_one_eq_zero, sub_zero, dr.1]; exact one_ne_zero)).2 A' em'
  have i : ∀ a ∈ W.A, a ∈ W'.A := fun a h => inc a (le h) (le1 a h)
  refine ⟨⟨residueNotPthPower_of_derivation naw vcw xL wx dr, exists_discrete_subfield_with_pBasis naw vcw ϖ0 ϖ1 e aL hc hC hs hX fr bd fd gn tr1, exists_abv_sub_const_lt_one_of_near_pows naw vcw (fun c h => i _ (hc c h)) dkw, by rw [dr.1]; exact one_ne_zero,
    fun a h => ⟨(dr.2 a h).1, by rw [dr.1, map_one, mul_one]; exact (dr.2 a h).2⟩⟩, fun w' ck' a h => ?_, W', dkw, c1_sz ϖ0 ϖ1 e hc vcw le1 hx dk dkw i⟩
  have eq : ∀ a : W.A, w' a.1 = w a.1 := fun a => ((G w' ck' x e).2 a).unique (gn a)
  obtain ⟨b, bA, b0, eA⟩ := fr a h
  have := eq ⟨_, eA⟩
  rw [show ((⟨a * b, eA⟩ : W.A) : T.KK) = a * b from rfl, map_mul, map_mul, eq ⟨b, bA⟩] at this
  exact mul_right_cancel₀ (w.pos b0).ne' this
end ProPGrothendieck.CurveTowers.W
