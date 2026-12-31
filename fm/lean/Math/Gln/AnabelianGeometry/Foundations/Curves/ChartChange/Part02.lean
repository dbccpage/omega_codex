import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChartChange.AgreementOfCharts
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.SpecialFibreReduction
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TraceAlongCover.PlaceComap
import Gln.AnabelianGeometry.Foundations.Valuations.Defectless.InverseCoordinateModel
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreLift.Expansions
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDescent.PointDescent
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

namespace ReductionAddSub
section C
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem red_add' (M : GaussModel b F) {i : Fin M.n} {x y : F} (hx : x ∈ M.V i) (hy : y ∈ M.V i) :
    M.red i (x + y) = M.red i x + M.red i y := by
  simp only [GaussModel.red, dif_pos (add_mem hx hy), dif_pos hx, dif_pos hy, ← map_add]; rfl

theorem red_sub' (M : GaussModel b F) {i : Fin M.n} {x y : F} (hx : x ∈ M.V i) (hy : y ∈ M.V i) :
    M.red i (x - y) = M.red i x - M.red i y := by
  simp only [GaussModel.red, dif_pos (sub_mem hx hy), dif_pos hx, dif_pos hy, ← map_sub]; rfl

theorem red_one' (M : GaussModel b F) (i : Fin M.n) : M.red i 1 = 1 := by
  simp only [GaussModel.red, dif_pos (one_mem (M.V i))]
  exact map_one (M.R i)

theorem red_eval_eq_aeval_red (M : GaussModel b F) (i : Fin M.n) {x : F} (hx : x ∈ M.V i) (q : Polynomial b.O) :
    q.eval₂ (ArtinSchreierPicard.up b.O) x ∈ M.V i ∧ M.red i (q.eval₂ (ArtinSchreierPicard.up b.O) x) = aeval (M.red i x) (q.map b.r) := by
  induction q using Polynomial.induction_on with
  | C a =>
    rw [eval₂_C, Polynomial.map_C, aeval_C]
    exact algebraMap_mem_and_red_algebraMap M i a
  | add p q hp hq =>
    rw [eval₂_add, Polynomial.map_add, map_add]
    exact ⟨add_mem hp.1 hq.1, by rw [red_add' M hp.1 hq.1, hp.2, hq.2]⟩
  | monomial n a _ =>
    rw [eval₂_mul, eval₂_C, eval₂_X_pow, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, map_mul, aeval_C, map_pow, aeval_X]
    have h1 := algebraMap_mem_and_red_algebraMap M i a
    have h2 := pow_mem_and_red_pow₂ M hx (n + 1)
    have h3 := mul_mem_and_red_mul₂ M h1.1 h2.1
    exact ⟨h3.1, by show M.red i ((algebraMap Ω F) ↑a * x ^ (n + 1)) = _; rw [h3.2, h1.2, h2.2]⟩

theorem aeval_mem {L : Type} [Field L] [Algebra κ L] (P : HPlace κ L) (g : κ[X]) {x : L} (hx : x ∈ P.1) :
    aeval x g ∈ P.1 := by
  induction g using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact P.2.1 a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a _ => rw [map_mul, aeval_C, map_pow, aeval_X]; exact mul_mem (P.2.1 a) (pow_mem hx _)

theorem v1_of_mul {L : Type} [Field L] [Algebra κ L] (P : HPlace κ L) {x y : L} (hx : x ∈ P.1) (hy : y ∈ P.1)
    (e : x * y = 1) : P.1.valuation x = 1 := by
  have h1 : P.1.valuation x ≤ 1 := (P.1.valuation_le_one_iff _).2 hx
  have h2 : P.1.valuation y ≤ 1 := (P.1.valuation_le_one_iff _).2 hy
  have h3 : P.1.valuation x * P.1.valuation y = 1 := by rw [← map_mul, e, map_one]
  by_contra hne
  have h4 := lt_of_le_of_lt (mul_le_of_le_one_right' h2) (lt_of_le_of_ne h1 hne)
  exact absurd h3 (ne_of_lt h4)

theorem mem_integralOverChart_eval_monic (m : Polynomial b.O) (hm : m.Monic) (hd : 0 < m.natDegree) (t : F) :
    t ∈ IntegralOverChart b (m.eval₂ (ArtinSchreierPicard.up b.O) t) := by
  have hmF : (m.map (ArtinSchreierPicard.up b.O : b.O →+* F)).Monic := hm.map _
  have hdeg : (C (m.eval₂ (ArtinSchreierPicard.up b.O) t) : F[X]).degree < (m.map (ArtinSchreierPicard.up b.O : b.O →+* F)).degree := by
    rw [hm.degree_map]
    exact lt_of_le_of_lt degree_C_le (natDegree_pos_iff_degree_pos.1 hd)
  refine IntegralClosureMembership.closed b (m.map (ArtinSchreierPicard.up b.O : b.O →+* F) - (C (m.eval₂ (ArtinSchreierPicard.up b.O) t) : F[X])) (hmF.sub_of_left hdeg) (fun i => ?_) ?_
  · rw [coeff_sub, coeff_map, coeff_C]
    split_ifs
    · rw [sub_eq_add_neg]
      exact IntegralClosureMembership.add b (IntegralClosureMembership.const b (m.coeff i).2) (IntegralClosureMembership.neg b (IntegralClosureMembership.gen b _))
    · rw [sub_zero]; exact IntegralClosureMembership.const b (m.coeff i).2
  · rw [eval_sub, eval_map, eval_C, sub_self]

end C
end ReductionAddSub

namespace ReductionAddSub
section G
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem Gs_eval_monic (M : GaussModel b F) (m : Polynomial b.O) (hm : m.Monic) (hd : 0 < m.natDegree) (i : Fin M.n) :
    LiesOverGaussPoint₂ b (m.eval₂ (ArtinSchreierPicard.up b.O) M.t) (M.V i) := by
  refine ⟨(gs_param_V M i).1, fun c hc => ?_⟩
  have hmc : (m - C (⟨c, hc⟩ : b.O)).Monic :=
    hm.sub_of_left (lt_of_le_of_lt degree_C_le (natDegree_pos_iff_degree_pos.1 hd))
  have e : m.eval₂ (ArtinSchreierPicard.up b.O) M.t - algebraMap Ω F c = (m - C (⟨c, hc⟩ : b.O)).eval₂ (ArtinSchreierPicard.up b.O) M.t := by
    rw [eval₂_sub, eval₂_C]; rfl
  obtain ⟨h, eR⟩ := residue_eval_param_eq_aeval M i (m - C (⟨c, hc⟩ : b.O))
  have hne := aeval_reduced_param_ne_zero M i _ (hmc.map b.r).ne_zero
  have : IsLocalHom (M.R i) := (M.rd i).2.1
  have hu : IsUnit (⟨_, h⟩ : M.V i) := isUnit_of_map_unit (M.R i) _ (by rw [eR]; exact hne.isUnit)
  rw [e]
  exact ((M.V i).valuation_eq_one_iff _).1 hu

theorem Gs_of_Gs_eval_monic {t : F} (m : Polynomial b.O) (hm : m.Monic) (hd : 0 < m.natDegree) {U : ValuationSubring F}
    (hG : LiesOverGaussPoint₂ b (m.eval₂ (ArtinSchreierPicard.up b.O) t) U) : LiesOverGaussPoint₂ b t U := by
  have hsU : m.eval₂ (ArtinSchreierPicard.up b.O) t ∈ U := by
    have h1 := hG.2 0 b.O.zero_mem
    rw [map_zero, sub_zero] at h1
    exact (U.valuation_le_one_iff _).1 h1.le
  have htU : t ∈ U := by
    refine mem_valuationSubring_of_isIntegral_closure U _ ?_ t (mem_integralOverChart_eval_monic m hm hd t)
    rintro z (rfl | ⟨c, hc, rfl⟩)
    · exact hsU
    · exact (hG.1 c).2 hc
  refine ⟨hG.1, fun c hc => ?_⟩
  have hcU : algebraMap Ω F c ∈ U := (hG.1 c).2 hc
  have hle : U.valuation (t - algebraMap Ω F c) ≤ 1 := (U.valuation_le_one_iff _).2 (sub_mem htU hcU)
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  let φ : b.O →+* U := (ArtinSchreierPicard.up b.O : b.O →+* F).codRestrict U.toSubring (fun x => (hG.1 x).2 x.2)
  have hcomp : U.toSubring.subtype.comp φ = (ArtinSchreierPicard.up b.O : b.O →+* F) := RingHom.ext fun x => rfl
  obtain ⟨z, hz⟩ := Polynomial.sub_dvd_eval_sub (⟨t, htU⟩ : U) ⟨_, hcU⟩ (m.map φ)
  have ev1 : ((Polynomial.eval (⟨t, htU⟩ : U) (m.map φ) : U) : F) = m.eval₂ (ArtinSchreierPicard.up b.O) t := by
    rw [Polynomial.eval_map]
    have := Polynomial.hom_eval₂ m φ U.toSubring.subtype ⟨t, htU⟩
    rw [hcomp] at this
    exact this
  have hcφ : (⟨_, hcU⟩ : U) = φ ⟨c, hc⟩ := rfl
  have ev2 : ((Polynomial.eval (⟨_, hcU⟩ : U) (m.map φ) : U) : F) = algebraMap Ω F ((Polynomial.eval (⟨c, hc⟩ : b.O) m : b.O) : Ω) := by
    rw [Polynomial.eval_map, hcφ, Polynomial.eval₂_at_apply]
    rfl
  have hz' : m.eval₂ (ArtinSchreierPicard.up b.O) t - algebraMap Ω F ((Polynomial.eval (⟨c, hc⟩ : b.O) m : b.O) : Ω) = (t - algebraMap Ω F c) * (z : F) := by
    rw [← ev1, ← ev2]
    exact congrArg (fun x : U => (x : F)) hz
  have h1 := hG.2 _ (Polynomial.eval (⟨c, hc⟩ : b.O) m).2
  rw [hz', map_mul] at h1
  have hz1 : U.valuation (z : F) ≤ 1 := (U.valuation_le_one_iff _).2 z.2
  have := lt_of_le_of_lt (mul_le_of_le_one_right' hz1) hlt
  rw [h1] at this
  exact lt_irrefl _ this

theorem chartChange_gauss_prolongations (M : GaussModel b F) (m : Polynomial b.O) (hm : m.Monic) (hd : 0 < m.natDegree) :
    IsFunField Ω F ∧ Transcendental Ω (m.eval₂ (ArtinSchreierPicard.up b.O) M.t)⁻¹ ∧ Function.Injective M.V ∧
      ∀ U, LiesOverGaussPoint₂ b (m.eval₂ (ArtinSchreierPicard.up b.O) M.t)⁻¹ U ↔ ∃ i, M.V i = U := by
  refine ⟨M.ff.1, ?_, M.ff.2.2.1, fun U => ⟨fun hU => ?_, ?_⟩⟩
  · have hs : Transcendental Ω (m.eval₂ (ArtinSchreierPicard.up b.O) M.t) := by
      have e : m.eval₂ (ArtinSchreierPicard.up b.O) M.t = aeval M.t (m.map b.O.subtype) := by
        rw [aeval_def, eval₂_map]; rfl
      rw [e]
      refine M.ff.2.1.aeval _ ?_ ?_
      · rw [hm.natDegree_map]; exact hd.ne'
      · rw [(hm.map _).leadingCoeff]; exact one_mem _
    exact fun ha => hs (IsAlgebraic.inv_iff.1 ha)
  · have h1 := liesOverGaussPoint_inv_coordinate (b := b) hU
    rw [inv_inv] at h1
    exact (M.ff.2.2.2 U).1 (Gs_of_Gs_eval_monic m hm hd h1)
  · rintro ⟨i, rfl⟩
    exact liesOverGaussPoint_inv_coordinate (b := b) (Gs_eval_monic M m hm hd i)

end G
end ReductionAddSub

namespace ReductionAddSub
section H
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem lead_of (p : F[X]) (d : ℕ) (c : F) (hle : p.natDegree ≤ d) (hc : p.coeff d = c) (hc0 : c ≠ 0) :
    p.natDegree = d ∧ p.leadingCoeff = c := by
  have h := natDegree_eq_of_le_of_coeff_ne_zero hle (hc ▸ hc0)
  exact ⟨h, by rw [leadingCoeff, h, hc]⟩

theorem red_zero' (M : GaussModel b F) (i : Fin M.n) : M.red i 0 = 0 := by
  simp only [GaussModel.red, dif_pos (zero_mem (M.V i))]
  exact map_zero (M.R i)

theorem case_b (M : GaussModel b F) (m : Polynomial b.O) (hm : m.Monic) (hd : 0 < m.natDegree) (i : Fin M.n)
    (P : HPlace κ (M.Fb i)) (hA : M.red i M.t ∉ P.1) :
    (∀ Q, GaussModel.PlaceReducesTo₂ {M with t := (m.eval₂ (ArtinSchreierPicard.up b.O) M.t)⁻¹, ff := chartChange_gauss_prolongations M m hm hd} Q ⟨i, P⟩ ↔ M.PlaceReducesTo₂ Q ⟨i, P⟩) ∧
    (∀ w', GaussModel.SameChartValues {M with t := (m.eval₂ (ArtinSchreierPicard.up b.O) M.t)⁻¹, ff := chartChange_gauss_prolongations M m hm hd} ⟨i, P⟩ w' ↔ M.SameChartValues ⟨i, P⟩ w') ∧
    (GaussModel.Gd {M with t := (m.eval₂ (ArtinSchreierPicard.up b.O) M.t)⁻¹, ff := chartChange_gauss_prolongations M m hm hd} ⟨i, P⟩ ↔ M.Gd ⟨i, P⟩) := by
  set s := m.eval₂ (ArtinSchreierPicard.up b.O) M.t with hs_def
  have ht := ModelPlaceValues.t_unit M i
  have hgs := Gs_eval_monic M m hm hd i
  have hs1 : (M.V i).valuation s = 1 := by simpa using hgs.2 0 b.O.zero_mem
  have hs0 : s ≠ 0 := by intro h0; rw [h0, map_zero] at hs1; exact zero_ne_one hs1
  have hgs' := liesOverGaussPoint_inv_coordinate (b := b) hgs
  have hs'V : s⁻¹ ∈ M.V i := by
    have h1 := hgs'.2 0 b.O.zero_mem
    rw [map_zero, sub_zero] at h1
    exact ((M.V i).valuation_le_one_iff _).1 h1.le
  have hd1 : 1 ≤ m.natDegree := hd
  have hch : M.ch ⟨i, P⟩ = M.t⁻¹ := by unfold GaussModel.ch; exact if_neg hA
  have hry : M.red i M.t⁻¹ = (M.red i M.t)⁻¹ := ModelPlaceValues.red_inv_t M i
  have hrt0 : M.red i M.t ≠ 0 := fun h0 => hA (h0 ▸ P.1.zero_mem)
  have hvy : P.1.valuation (M.red i M.t⁻¹) < 1 := by
    rw [hry]
    have h1 : 1 < P.1.valuation (M.red i M.t) :=
      lt_of_not_ge fun h => hA ((P.1.valuation_le_one_iff _).1 h)
    exact (Valuation.one_lt_val_iff _ hrt0).1 h1
  have hyP : M.red i M.t⁻¹ ∈ P.1 := (P.1.valuation_le_one_iff _).1 hvy.le
  set δ := m.reverse.eval₂ (ArtinSchreierPicard.up b.O) M.t⁻¹ with hδ_def
  have hid0 : δ * M.t ^ m.natDegree = s := by
    let _ : Invertible M.t := invertibleOfNonzero ht.2.2
    have := Polynomial.eval₂_reverse_mul_pow (ArtinSchreierPicard.up b.O : b.O →+* F) M.t m
    rwa [invOf_eq_inv] at this
  have hδ0 : δ ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hid0; exact hs0 hid0.symm
  have hid : δ * s⁻¹ = M.t⁻¹ ^ m.natDegree := by
    rw [← hid0, mul_inv, ← mul_assoc, mul_inv_cancel₀ hδ0, one_mul, inv_pow]
  have hδV := red_eval_eq_aeval_red M i ht.2.1 m.reverse
  have hvδ : P.1.valuation (M.red i δ) = 1 := by
    rw [hδV.2]
    have hg0 : (m.reverse.map b.r).coeff 0 = 1 := by
      rw [coeff_map, coeff_zero_reverse, hm.leadingCoeff, map_one]
    obtain ⟨q, hq⟩ := Polynomial.X_dvd_sub_C (p := m.reverse.map b.r)
    have e : aeval (M.red i M.t⁻¹) (m.reverse.map b.r) = 1 + M.red i M.t⁻¹ * aeval (M.red i M.t⁻¹) q := by
      have := congrArg (aeval (M.red i M.t⁻¹)) hq
      rw [map_sub, aeval_C, hg0, map_one, map_mul, aeval_X] at this
      rw [← this]; ring
    rw [e]
    have hlt : P.1.valuation (M.red i M.t⁻¹ * aeval (M.red i M.t⁻¹) q) < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' ((P.1.valuation_le_one_iff _).2 (aeval_mem P q hyP))) hvy
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact hlt), map_one]
  have hs'δ : M.red i δ * M.red i s⁻¹ = M.red i M.t⁻¹ ^ m.natDegree := by
    rw [← (mul_mem_and_red_mul₂ M hδV.1 hs'V).2, hid, (pow_mem_and_red_pow₂ M ht.2.1 _).2]
  have hvs' : P.1.valuation (M.red i s⁻¹) < 1 := by
    have := congrArg P.1.valuation hs'δ
    rw [map_mul, hvδ, one_mul, map_pow] at this
    rw [this]
    exact pow_lt_one₀ zero_le hvy (by omega)
  have hB : M.red i s⁻¹ ∈ P.1 := (P.1.valuation_le_one_iff _).1 hvs'.le
  have hch' : GaussModel.ch {M with t := s⁻¹, ff := chartChange_gauss_prolongations M m hm hd} ⟨i, P⟩ = s⁻¹ := by
    unfold GaussModel.ch; exact if_pos hB
  set δ' := 1 - algebraMap Ω F ((m.coeff 0 : b.O) : Ω) * s⁻¹ with hδ'_def
  have hc0V := algebraMap_mem_and_red_algebraMap M i (m.coeff 0)
  have hmV := mul_mem_and_red_mul₂ M hc0V.1 hs'V
  have hvδ' : P.1.valuation (M.red i δ') = 1 := by
    rw [hδ'_def, red_sub' M (one_mem _) hmV.1, red_one', hmV.2, hc0V.2, sub_eq_add_neg]
    have hlt : P.1.valuation (-(algebraMap κ (M.Fb i) (b.r (m.coeff 0)) * M.red i s⁻¹)) < 1 := by
      rw [Valuation.map_neg, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((P.1.valuation_le_one_iff _).2 (P.2.1 _))) hvs'
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact hlt), map_one]
  have hδ'0 : δ' ≠ 0 := by
    intro h0; rw [h0, red_zero', map_zero] at hvδ'; exact zero_ne_one hvδ'
  refine AgreementOfCharts.both M s⁻¹ (chartChange_gauss_prolongations M m hm hd) ⟨i, P⟩ (δ := δ) (δ' := δ') ?_ hvδ ?_ ?_ hvδ' ?_
  · rw [hch]; exact IntegralClosureMembership.ev b m.reverse (IntegralClosureMembership.gen b _)
  · rw [hch, hch', hid]; exact IntegralClosureMembership.pow b (IntegralClosureMembership.gen b _) _
  · rw [hch', hδ'_def, sub_eq_add_neg]
    exact IntegralClosureMembership.add b (IntegralClosureMembership.one b _) (IntegralClosureMembership.neg b (IntegralClosureMembership.mul b (IntegralClosureMembership.const b (m.coeff 0).2) (IntegralClosureMembership.gen b _)))
  · rw [hch, hch']
    set pp : F[X] := X ^ m.natDegree - C s⁻¹ * m.reverse.map (ArtinSchreierPicard.up b.O : b.O →+* F) with hpp
    have hcoef : pp.coeff m.natDegree = δ' := by
      rw [hpp, coeff_sub, coeff_X_pow_self, coeff_C_mul, coeff_map, coeff_reverse, revAt_le le_rfl,
        Nat.sub_self, hδ'_def, mul_comm]
      rfl
    have hle : pp.natDegree ≤ m.natDegree := by
      rw [hpp]
      refine (natDegree_sub_le _ _).trans (max_le (natDegree_X_pow_le _) ?_)
      exact (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (reverse_natDegree_le _))
    obtain ⟨hnd, hlc⟩ := lead_of pp _ _ hle hcoef hδ'0
    have key := IntegralClosureMembership.lead b (u := s⁻¹) (x := M.t⁻¹) pp (by rw [hnd]; exact hd1) ?_ ?_
    · rwa [hlc] at key
    · intro j
      rw [hpp, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_map]
      split_ifs
      · rw [sub_eq_add_neg]
        exact IntegralClosureMembership.add b (IntegralClosureMembership.one b _) (IntegralClosureMembership.neg b (IntegralClosureMembership.mul b (IntegralClosureMembership.gen b _) (IntegralClosureMembership.const b (m.reverse.coeff j).2)))
      · rw [zero_sub]; exact IntegralClosureMembership.neg b (IntegralClosureMembership.mul b (IntegralClosureMembership.gen b _) (IntegralClosureMembership.const b (m.reverse.coeff j).2))
    · rw [hpp, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_map, ← hδ_def, mul_comm, hid, sub_self]

theorem at_w (M : GaussModel b F) (m : Polynomial b.O) (hm : m.Monic) (hd : 0 < m.natDegree) (w : M.SpecialFibrePlace) :
    (∀ Q, GaussModel.PlaceReducesTo₂ {M with t := (m.eval₂ (ArtinSchreierPicard.up b.O) M.t)⁻¹, ff := chartChange_gauss_prolongations M m hm hd} Q w ↔ M.PlaceReducesTo₂ Q w) ∧
    (∀ w', GaussModel.SameChartValues {M with t := (m.eval₂ (ArtinSchreierPicard.up b.O) M.t)⁻¹, ff := chartChange_gauss_prolongations M m hm hd} w w' ↔ M.SameChartValues w w') ∧
    (GaussModel.Gd {M with t := (m.eval₂ (ArtinSchreierPicard.up b.O) M.t)⁻¹, ff := chartChange_gauss_prolongations M m hm hd} w ↔ M.Gd w) := by
  obtain ⟨i, P⟩ := w
  set s := m.eval₂ (ArtinSchreierPicard.up b.O) M.t with hs_def
  have ht := ModelPlaceValues.t_unit M i
  have hsV := red_eval_eq_aeval_red M i ht.1 m
  have hgs := Gs_eval_monic M m hm hd i
  have hs1 : (M.V i).valuation s = 1 := by simpa using hgs.2 0 b.O.zero_mem
  have hs0 : s ≠ 0 := by intro h0; rw [h0, map_zero] at hs1; exact zero_ne_one hs1
  have hgs' := liesOverGaussPoint_inv_coordinate (b := b) hgs
  have hs'V : s⁻¹ ∈ M.V i := by
    have h1 := hgs'.2 0 b.O.zero_mem
    rw [map_zero, sub_zero] at h1
    exact ((M.V i).valuation_le_one_iff _).1 h1.le
  have hss : M.red i s⁻¹ * M.red i s = 1 := by
    rw [← (mul_mem_and_red_mul₂ M hs'V hsV.1).2, inv_mul_cancel₀ hs0, red_one']
  have hd1 : 1 ≤ m.natDegree := hd
  by_cases hA : M.red i M.t ∈ P.1
  · have hch : M.ch ⟨i, P⟩ = M.t := by unfold GaussModel.ch; exact if_pos hA
    have hsP : M.red i s ∈ P.1 := by rw [hsV.2]; exact aeval_mem P _ hA
    by_cases hB : M.red i s⁻¹ ∈ P.1
    · have hch' : GaussModel.ch {M with t := s⁻¹, ff := chartChange_gauss_prolongations M m hm hd} ⟨i, P⟩ = s⁻¹ := by
        unfold GaussModel.ch; exact if_pos hB
      have hv : P.1.valuation (M.red i s) = 1 := v1_of_mul P hsP hB (by rw [mul_comm]; exact hss)
      have hv' : P.1.valuation (M.red i s⁻¹) = 1 := v1_of_mul P hB hsP hss
      refine AgreementOfCharts.both M s⁻¹ (chartChange_gauss_prolongations M m hm hd) ⟨i, P⟩ (δ := s) (δ' := s⁻¹) ?_ hv ?_ ?_ hv' ?_
      · rw [hch]; exact IntegralClosureMembership.ev b m (IntegralClosureMembership.gen b _)
      · rw [hch, hch', mul_inv_cancel₀ hs0]; exact IntegralClosureMembership.one b _
      · rw [hch']; exact IntegralClosureMembership.gen b _
      · rw [hch, hch']
        set pp : F[X] := C s⁻¹ * m.map (ArtinSchreierPicard.up b.O : b.O →+* F) - C 1 with hpp
        have hcoef : pp.coeff m.natDegree = s⁻¹ := by
          rw [hpp, coeff_sub, coeff_C_mul, coeff_map, hm.coeff_natDegree, coeff_C, if_neg (by omega),
            map_one, mul_one, sub_zero]
        have hle : pp.natDegree ≤ m.natDegree := by
          rw [hpp]
          refine (natDegree_sub_le _ _).trans (max_le ?_ (by rw [natDegree_C]; exact Nat.zero_le _))
          exact (natDegree_C_mul_le _ _).trans natDegree_map_le
        obtain ⟨hnd, hlc⟩ := lead_of pp _ _ hle hcoef (inv_ne_zero hs0)
        have key := IntegralClosureMembership.lead b (u := s⁻¹) (x := M.t) pp (by rw [hnd]; exact hd1) ?_ ?_
        · rwa [hlc] at key
        · intro j
          rw [hpp, coeff_sub, coeff_C_mul, coeff_map, coeff_C]
          split_ifs
          · rw [sub_eq_add_neg]
            exact IntegralClosureMembership.add b (IntegralClosureMembership.mul b (IntegralClosureMembership.gen b _) (IntegralClosureMembership.const b (m.coeff j).2)) (IntegralClosureMembership.neg b (IntegralClosureMembership.one b _))
          · rw [sub_zero]; exact IntegralClosureMembership.mul b (IntegralClosureMembership.gen b _) (IntegralClosureMembership.const b (m.coeff j).2)
        · rw [hpp, eval_sub, eval_mul, eval_C, eval_map, eval_C, ← hs_def, inv_mul_cancel₀ hs0, sub_self]
    · have hch' : GaussModel.ch {M with t := s⁻¹, ff := chartChange_gauss_prolongations M m hm hd} ⟨i, P⟩ = s := by
        unfold GaussModel.ch; exact (if_neg hB).trans (inv_inv s)
      have hv1 : P.1.valuation (M.red i 1) = 1 := by rw [red_one', map_one]
      refine AgreementOfCharts.both M s⁻¹ (chartChange_gauss_prolongations M m hm hd) ⟨i, P⟩ (δ := 1) (δ' := 1) ?_ hv1 ?_ ?_ hv1 ?_
      · exact IntegralClosureMembership.one b _
      · rw [hch, hch', one_mul]; exact IntegralClosureMembership.ev b m (IntegralClosureMembership.gen b _)
      · exact IntegralClosureMembership.one b _
      · rw [hch, hch', one_mul]; exact mem_integralOverChart_eval_monic m hm hd M.t
  · exact case_b M m hm hd i P hA

end H
end ReductionAddSub

theorem chartChange_holds : M6 := by
  intro l _ Ω κ F _ _ _ _ b M m hm hd
  exact ⟨ReductionAddSub.chartChange_gauss_prolongations M m hm hd, fun w => ⟨(ReductionAddSub.at_w M m hm hd w).1, (ReductionAddSub.at_w M m hm hd w).2.2⟩⟩

end PadicSections.G.LocalCurveModels
