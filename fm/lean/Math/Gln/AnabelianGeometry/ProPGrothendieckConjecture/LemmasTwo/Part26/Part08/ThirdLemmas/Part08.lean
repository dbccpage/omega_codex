import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.ThirdLemmas.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part12

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open IntermediateField PowerSeries ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.W
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open AbsoluteGrothendieck.L0 (Qb)

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v w : AbsoluteValue F ℝ}
  {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F}

theorem s2_eq {s : F} (nv : NormalizedValueCondition p w) (h : ∀ a ∈ L, w a = v a) (sm : IsSmoothWithCoordinate v D L s) : IsSmoothWithCoordinate w D L s := by
  obtain ⟨⟨sL, s1, rd⟩, sb, pc, ds, dr⟩ := sm
  refine ⟨⟨sL, by rw [h s sL]; exact s1, fun b hb => by rw [h _ (sub_mem sL (pow_mem hb p))]; exact rd b hb⟩,
    fun A => ?_, fun a a1 ha => ?_, ds, fun a ha => ⟨(dr a ha).1, by
      rw [h _ (dr a ha).1, h a ha, h _ (dr s sL).1]
      exact (dr a ha).2⟩⟩
  · obtain ⟨N, ϖ, NL, hA, hϖ, hN⟩ := sb A
    have NL' : ∀ a ∈ N, a ∈ L := fun a ha => NL ha
    refine ⟨N, ϖ, NL, hA, hϖ, fun a ha => ⟨fun a0 => by rw [h a (NL' a ha)]; exact (hN a ha).1 a0, fun a1 => ?_⟩⟩
    obtain ⟨b, hb⟩ := (hN a ha).2 (by rw [← h a (NL' a ha)]; exact a1)
    refine ⟨b, ?_⟩
    rw [h _ (sub_mem (NL' a ha) (sum_mem fun i _ => mul_mem (pow_mem sL _) (pow_mem (NL' _ (b i).2) _)))]
    exact hb
  · obtain ⟨b0, hb0, e0⟩ := ha 0
    simp only [pow_zero, pow_one] at e0
    have wb0 : w b0 ≤ 1 := st_of_sub nv.1 e0 a1
    have e0' : w (b0 - a) < 1 := by rwa [w.map_sub]
    obtain ⟨c, hc⟩ := pc b0 (by rw [← h b0 hb0]; exact wb0) (fun n => by
      obtain ⟨b, hb, e⟩ := ha n
      refine ⟨b, hb, ?_⟩
      rw [← h _ (sub_mem hb0 (pow_mem hb _))]
      exact st_tr nv.1 e0' e)
    exact ⟨c, st_tr nv.1 e0 (by rw [h _ (sub_mem hb0 (IntermediateField.algebraMap_mem L c))]; exact hc)⟩

theorem s2_circ {W : ResidueDisc₂ F} {s x : F} {ϖ : Qb p} (odd : p ≠ 2) (na : IsNonarchimedean v)
    (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (naw : IsNonarchimedean w) (vcw : ∀ c : Qb p, w (algebraMap _ F c) = ‖c‖)
    (al : ∀ y, D y ≠ 0 → Algebra.IsAlgebraic (Qb p)⟮y⟯ F) (tr : ∀ y, D y ≠ 0 → Transcendental (Qb p) y)
    (DL : ∀ a ∈ L, D a ∈ L) (d0 : D s ≠ 0) (dk : IsDiscParameter₂ v D L W s) (ϖ0 : ϖ ≠ 0) (ϖ1 : ‖ϖ‖ < 1)
    (lin : ∀ c : Qb p, w (s - algebraMap _ F c) = max ‖ϖ‖ ‖c‖) (le1 : ∀ a ∈ W.A, w a ≤ 1) (e : ϖ • x = s) :
    IsSmoothWithCoordinate w D L x := by
  have h0 := ProPGrothendieck.CurveTowers.T.B.h0_of
  have em := (h0 p F v D L odd na vc s (al s d0) d0).1 W dk
  have hc := em.2.1
  have aL := em.1
  have fr := em.2.2.1
  obtain ⟨hs, φ, hX, hC, bd, fd, der, dv⟩ := exists_disc_powerSeries_expansion hc dk
  have tr1 := c1_tr hs hX hC dv
  have Dx : D x ≠ 0 := fun o => d0 (by rw [← e, D.map_smul, o, smul_zero])
  have hx := abv_circleCoordinate_sub_const_eq_one vcw ϖ0 e lin
  have gn := isGreatest_norm_coeff_mul_pow naw vcw hx (tr x Dx) ϖ1 e le1 tr1
  have xL : x ∈ L := by
    rw [show x = ϖ⁻¹ • s by rw [← e, smul_smul, inv_mul_cancel₀ ϖ0, one_smul]]
    exact IntermediateField.smul_mem _ (aL s hs)
  have dr := normalized_derivation_abv_le naw vcw e d0 DL xL fr der gn (rfl : (D x)⁻¹ • D = (D x)⁻¹ • D)
  have wx : w x = 1 := by simpa using hx 0 (by simp)
  obtain ⟨pt, un, -⟩ := id dk
  have vs : v s = 1 := by
    obtain ⟨m, φe, f1, f2⟩ := em.2.2.2
    exact le_antisymm (pt.1 _ (W.W.mem_of_valuation_le_one _ un.2.1.le)) (by simpa [f1] using (f2 ⟨s, m⟩).2.1.2 ⟨1, rfl⟩)
  have ev : W.W.valuation (s - algebraMap _ _ ϖ) = W.W.valuation s :=
    Valuation.map_sub_eq_of_lt_left _ (valuation_lt_valuation_of_abv_lt_one pt (by rw [vc]; exact ϖ1) vs)
  have dkσ := ProPGrothendieck.CurveTowers.T.B.disc_reparametrization_holds p F v D L odd na vc s (al s d0) d0 W (s - algebraMap _ _ ϖ) (sub_mem hs (hc ϖ ϖ1.le)) dk
    ⟨sub_mem un.1 (IntermediateField.algebraMap_mem _ ϖ), ev ▸ un.2.1, fun a h l => ev ▸ un.2.2 a h l⟩
  obtain ⟨hs2, φ2, hX2, hC2, -, fd2, -, dv2⟩ := exists_disc_powerSeries_expansion hc dkσ
  have e2 : ϖ • (x - 1) = s - algebraMap _ _ ϖ := by rw [smul_sub, e, Algebra.algebraMap_eq_smul_one]
  have hx2 := abv_circleCoordinate_sub_const_eq_one vcw ϖ0 e2 fun c => by
    rw [show s - algebraMap _ F ϖ - algebraMap _ _ c = s - algebraMap _ _ (ϖ + c) by rw [map_add]; ring, lin, max_norm_norm_add_eq_max]
  have DX2 : D (x - 1) ≠ 0 := by
    rw [map_sub, D.map_one_eq_zero, sub_zero]
    exact Dx
  have gn2 := isGreatest_norm_coeff_mul_pow naw vcw hx2 (tr _ DX2) ϖ1 e2 le1 (c1_tr hs2 hX2 hC2 dv2)
  obtain ⟨A', le, em'⟩ := c1_em vcw ϖ0 ϖ1.le e2 aL hc hC2 hs2 hX2 fr fd2 gn2
  obtain ⟨W', dkw, inc⟩ := (h0 p F w ((D x)⁻¹ • D) L odd naw vcw (x - 1) (al _ DX2) (by
    rw [map_sub, Derivation.map_one_eq_zero, sub_zero, dr.1]
    exact one_ne_zero)).2 A' em'
  have i : ∀ a ∈ W.A, a ∈ W'.A := fun a h => inc a (le h) (le1 a h)
  refine ⟨residueNotPthPower_of_derivation naw vcw xL wx dr, exists_discrete_subfield_with_pBasis naw vcw ϖ0 ϖ1 e aL hc hC hs hX fr bd fd gn tr1,
    exists_abv_sub_const_lt_one_of_near_pows naw vcw (fun c h => i _ (hc c h)) dkw, Dx, fun a h => ⟨DL a h, ?_⟩⟩
  have h5 := (dr.2 a h).2
  rw [Derivation.smul_apply, smul_eq_mul, map_mul, map_inv₀, inv_mul_le_iff₀ (w.pos Dx), mul_comm] at h5
  exact h5
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
