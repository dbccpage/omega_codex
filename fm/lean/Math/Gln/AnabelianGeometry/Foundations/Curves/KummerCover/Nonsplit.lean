import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerCover.RootOfUnity
noncomputable section
open Classical
namespace PadicSections.G.LtL_Kcd_K
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.LtL_Kcd_A PadicSections.G.LtL_Kcd_B PadicSections.G.LtL_Kcd_C
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem core (h2 : M2) (h4 : M4) (h7 : M7) {l : ℕ} [Fact l.Prime] {Ω κ F F' : Type} [Field Ω] [Field κ] [Field F] [Field F']
    [Algebra Ω F] [Algebra Ω F'] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (M' : GaussModel b F') (q : F →ₐ[Ω] F') (ht : M'.t = q M.t)
    (j0 : Fin M'.n) (p : ℕ) (hp : p.Prime) (hpl : p ≠ l) (hch : CharP κ l) (ze : b.O) (hze : IsPrimitiveRoot ze.1 p)
    (f : F) (th : F') (hth : th ^ p = q f) (σ : F' →ₐ[Ω] F') (hσq : ∀ a, σ (q a) = q a)
    (hσ : σ th = algebraMap Ω F' ze.1 * th) (hgen : ∀ V : ValuationSubring F', (∀ a, q a ∈ V) → th ∈ V → V = ⊤)
    (hR : HasRootExponents M p ze f 0) : False := by
  obtain ⟨yy, hhf, hy, hh, hhc, hyh⟩ := hR
  choose ii hii using down M M' q ht
  have hq7 : ∀ j, ∃ q' : M.Fb (ii j) →ₐ[κ] M'.Fb j, ∀ a, M'.red j (q a) = q' (M.red (ii j) a) := fun j => by
    obtain ⟨-, h7'⟩ := h7 l Ω κ F' b M' F M q j
    obtain ⟨q', hq', -⟩ := h7' (ii j) (hii j).symm
    exact ⟨q', hq'⟩
  choose qq hqq using hq7
  have hz : ∀ j, Transcendental κ (qq j (M.red (ii j) M.t)) := fun j => by
    rw [← hqq, ← ht]; exact tr_red M' j
  let D : M'.SpecialFibrePlace → M.SpecialFibrePlace := fun w => ⟨ii w.1, ⟨w.2.1.comap (qq w.1).toRingHom, fun c => by
      rw [ValuationSubring.mem_comap]; change qq w.1 (algebraMap κ _ c) ∈ w.2.1; rw [AlgHom.commutes]; exact w.2.2.1 c,
    place_down (M'.rd w.1).1 (qq w.1) _ (hz w.1) w.2.1 w.2.2.2⟩⟩
  have DN : ∀ (w : M'.SpecialFibrePlace) (a : F) (c : κ), Val (D w).2 (M.red (ii w.1) a) c ↔ Val w.2 (M'.red w.1 (q a)) c := by
    intro w a c
    change ((w.2.1.comap (qq w.1).toRingHom).valuation (M.red (ii w.1) a - algebraMap κ _ c) < 1) ↔
      w.2.1.valuation (M'.red w.1 (q a) - algebraMap κ _ c) < 1
    rw [cm_lt]; change w.2.1.valuation (qq w.1 (M.red (ii w.1) a - algebraMap κ _ c)) < 1 ↔ _
    rw [map_sub, AlgHom.commutes, ← hqq]
  have hch : ∀ w : M'.SpecialFibrePlace, q (M.ch (D w)) = M'.ch w := by
    intro w
    have hiff : M.red (ii w.1) M.t ∈ (D w).2.1 ↔ M'.red w.1 M'.t ∈ w.2.1 := by
      change qq w.1 (M.red (ii w.1) M.t) ∈ w.2.1 ↔ _
      rw [← hqq, ← ht]
    unfold GaussModel.ch
    split_ifs with h1 h3 h3
    · exact ht.symm
    · exact absurd (hiff.1 h1) h3
    · exact absurd (hiff.2 h3) h1
    · rw [map_inv₀, ht]
  have C1 : ∀ w1 w2 : M'.SpecialFibrePlace, M'.SameChartValues w1 w2 → M.SameChartValues (D w1) (D w2) := by
    intro w1 w2 hs a ha
    obtain ⟨c, c1, c2⟩ := hs (q a) (by rw [← hch]; exact map_mem_integralOverChart b q ha)
    exact ⟨c, (DN w1 a c).2 c1, (DN w2 a c).2 c2⟩
  have hallq : ∀ V : ValuationSubring F', V.comap q.toRingHom = ⊤ → ∀ a, q a ∈ V := fun V hV a => by
    have : a ∈ V.comap q.toRingHom := by rw [hV]; trivial
    exact this
  let Qd : HPlace Ω F' → HPlace Ω F := fun Q => ⟨Q.1.comap q.toRingHom, fun c => by
      rw [ValuationSubring.mem_comap]; change q (algebraMap Ω F c) ∈ Q.1; rw [q.commutes]; exact Q.2.1 c,
    fun htop => Q.2.2 (hgen Q.1 (hallq Q.1 htop)
      (pow_mem Q.1 hp.ne_zero (by rw [hth]; exact hallq Q.1 htop f)))⟩
  have C2 : ∀ (Q : HPlace Ω F') (w : M'.SpecialFibrePlace), M'.PlaceReducesTo₂ Q w → M.PlaceReducesTo₂ (Qd Q) (D w) := by
    intro Q w hO a ha
    obtain ⟨c, c1, c2⟩ := hO (q a) (by rw [← hch]; exact map_mem_integralOverChart b q ha)
    refine ⟨c, ?_, (DN w a _).2 c2⟩
    change (Q.1.comap q.toRingHom).valuation (a - algebraMap Ω F c.1) < 1
    rw [cm_lt]; change Q.1.valuation (q (a - algebraMap Ω F c.1)) < 1
    rw [map_sub, q.commutes]; exact c1
  have hf0 : f ≠ 0 := by
    intro h0; have := (hy (ii j0)).2
    rw [h0, div_zero, zero_sub, Valuation.map_neg, map_one] at this; exact lt_irrefl _ this
  have hth0 : th ≠ 0 := fun h0 => hf0 (by
    have e := hth; rw [h0, zero_pow hp.ne_zero] at e; exact (map_eq_zero q).1 e.symm)
  have hze1 : ∀ j, ∃ ζ : b.O, ζ ^ p = 1 ∧ (M'.V j).valuation (th / q (yy (ii j)) - algebraMap Ω F' ζ.1) < 1 :=
    fun j => zeta M M' q p hp ze hze f th hth (ii j) j (hii j) (yy (ii j)) (hy (ii j)).2
  choose ζ hζp hζ using hze1
  have hrz : ∀ j, b.r (ζ j) ≠ 0 := fun j h0 => by
    have := congrArg b.r (hζp j); rw [map_pow, h0, zero_pow hp.ne_zero, map_one] at this; exact zero_ne_one this
  have m2 := h2 l Ω κ F' b M'
  have key : ∀ w1 w2 : M'.SpecialFibrePlace, M'.SameChartValues w1 w2 → b.r (ζ w1.1) = b.r (ζ w2.1) := by
    intro w1 w2 hs
    have hpa : (q (hhf (D w1)) / th) ^ p = q (hhf (D w1) ^ p / f) := by rw [div_pow, hth, map_div₀, map_pow]
    have hA1 : ∀ Q, M'.PlaceReducesTo₂ Q w1 → q (hhf (D w1)) / th ∈ Q.1 := by
      intro Q hO
      apply pow_mem _ hp.ne_zero; rw [hpa]
      exact (hh (D w1)).2 (Qd Q) (C2 Q w1 hO)
    have hA2 : ∀ w'', M'.SameChartValues w1 w'' → q (hhf (D w1)) / th ∈ M'.V w''.1 := by
      intro w'' hs'
      apply pow_mem _ hp.ne_zero; rw [hpa]
      have := ((hh (D w1)).1 (D w'') (C1 w1 w'' hs')).1
      change hhf (D w1) ^ p / f ∈ M.V (ii w''.1) at this
      rw [hii] at this; exact this
    obtain ⟨c, hc, -⟩ := (m2.2.2 w1).2.2 (q (hhf (D w1)) / th) hA1 hA2
    have one : ∀ w'', M'.SameChartValues w1 w'' → c * b.r (ζ w''.1) = 1 := by
      intro w'' hs'
      have e1 : hhf (D w1) = hhf (D w'') := hhc _ _ (C1 w1 w'' hs')
      obtain ⟨hgm, hgv⟩ := hyh (D w'')
      rw [← e1] at hgm hgv
      have hgv' : Val (D w'').2 (M.red (ii w''.1) (yy (ii w''.1) / hhf (D w1))) 1 := by
        split_ifs at hgv <;> simpa using hgv
      have hg1 := (DN w'' _ 1).1 hgv'
      set j := w''.1 with hj
      set hD := hhf (D w1) with hhD
      set Y := yy (ii j) with hY
      have hgne : q (Y / hD) ≠ 0 := by
        intro h0; rw [h0, red_zero] at hg1
        change w''.2.1.valuation (0 - algebraMap κ _ 1) < 1 at hg1
        rw [zero_sub, Valuation.map_neg, map_one, map_one] at hg1; exact lt_irrefl _ hg1
      rw [map_div₀] at hgne
      have hY0 : q Y ≠ 0 := left_ne_zero_of_mul (by rwa [div_eq_mul_inv] at hgne)
      have hD0 : q hD ≠ 0 := fun h0 => hgne (by rw [h0, div_zero])
      have hu := hζ j
      have hum : th / q Y ∈ M'.V j := by
        have e : th / q Y = (th / q Y - algebraMap Ω F' (ζ j).1) + algebraMap Ω F' (ζ j).1 := by ring
        rw [e]; exact add_mem (((M'.V j).valuation_le_one_iff _).1 hu.le) (const_mem M' j _)
      have hgm' : q (Y / hD) ∈ M'.V j := by
        change Y / hD ∈ M.V (ii j) at hgm; rw [hii] at hgm; exact hgm
      have ham : q hD / th ∈ M'.V j := hA2 w'' hs'
      have ident : q (Y / hD) * (q hD / th) * (th / q Y) = 1 := by
        rw [map_div₀]; field_simp
      have hred : M'.red j (q (Y / hD)) * M'.red j (q hD / th) * M'.red j (th / q Y) = 1 := by
        rw [← red_mul M' _ hgm' ham, ← red_mul M' _ (mul_mem hgm' ham) hum, ident, red_one]
      have hru : M'.red j (th / q Y) = algebraMap κ _ (b.r (ζ j)) := red_near M' j hum (ζ j) hu
      have hcw := hc w'' hs'
      have V1 := val_mul w''.2 (mem_of_near w''.2 hg1) hg1 hcw
      have V2 := val_mul w''.2 (mul_mem (mem_of_near w''.2 hg1) (mem_of_near w''.2 hcw)) V1
        (show w''.2.1.valuation (algebraMap κ _ (b.r (ζ j)) - algebraMap κ _ (b.r (ζ j))) < 1 by
          rw [sub_self, map_zero]; exact zero_lt_one)
      rw [← hru, hred] at V2
      have := val_uniq w''.2 V2 (show w''.2.1.valuation (1 - algebraMap κ _ 1) < 1 by
        rw [map_one, sub_self, map_zero]; exact zero_lt_one)
      simpa using this
    have e1 := one w1 (m2.1.refl w1)
    have e2 := one w2 hs
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one e1) (e1.trans e2.symm)
  have hS := h4 l Ω κ F' b M' {j | b.r (ζ j) = b.r (ζ j0)} (fun w w' hs hw => by
      simp only [Set.mem_ofPred_eq] at hw ⊢; rw [← key w w' hs]; exact hw)
  have hall : ∀ j, b.r (ζ j) = b.r (ζ j0) := by
    intro j
    rcases hS with hS | hS
    · have : j0 ∈ ({j | b.r (ζ j) = b.r (ζ j0)} : Set (Fin M'.n)) := rfl
      rw [hS] at this; exact absurd this (Set.notMem_empty _)
    · have : j ∈ ({j | b.r (ζ j) = b.r (ζ j0)} : Set (Fin M'.n)) := by rw [hS]; trivial
      exact this
  have hσt : σ M'.t = M'.t := by rw [ht, hσq]
  obtain ⟨j1, hj1⟩ := (M'.ff.2.2.2 _).1 (Gs_comap M' σ hσt j0)
  have hi : ii j1 = ii j0 := by
    apply M.ff.2.2.1
    rw [hii, hii, hj1]
    ext x; simp only [ValuationSubring.mem_comap]
    change σ (q x) ∈ M'.V j0 ↔ q x ∈ M'.V j0; rw [hσq]
  have z1 := hζ j1
  rw [hi, hj1, cm_lt] at z1
  change (M'.V j0).valuation (σ (th / q (yy (ii j0)) - algebraMap Ω F' (ζ j1).1)) < 1 at z1
  rw [map_sub, map_div₀, hσ, hσq, σ.commutes] at z1
  have z0 := hζ j0
  have hZm : algebraMap Ω F' ze.1 ∈ M'.V j0 := const_mem M' j0 ze
  have z0' : (M'.V j0).valuation (algebraMap Ω F' ze.1 * (th / q (yy (ii j0)) - algebraMap Ω F' (ζ j0).1)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (((M'.V j0).valuation_le_one_iff _).2 hZm)) z0
  have hd : (M'.V j0).valuation (algebraMap Ω F' (ze * ζ j0 - ζ j1).1) < 1 := by
    have e : algebraMap Ω F' (ze * ζ j0 - ζ j1).1 = (algebraMap Ω F' ze.1 * th / q (yy (ii j0)) - algebraMap Ω F' (ζ j1).1) -
        algebraMap Ω F' ze.1 * (th / q (yy (ii j0)) - algebraMap Ω F' (ζ j0).1) := by
      rw [show (ze * ζ j0 - ζ j1).1 = ze.1 * (ζ j0).1 - (ζ j1).1 from rfl, map_sub, map_mul]; ring
    rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt z1 z0')
  have hr := rz b _ (nonunit_of_lt M'.t (M'.V j0) (gs M' j0) _ hd)
  rw [map_sub, map_mul, hall j1, sub_eq_zero] at hr
  have hr1 : b.r ze = 1 := by
    exact mul_right_cancel₀ (hrz j0) (hr.trans (one_mul _).symm)
  have hsum : (∑ i ∈ Finset.range p, ze ^ i) = 0 := Subtype.ext (by simpa using hze.geom_sum_eq_zero hp.one_lt)
  have hs2 := congrArg b.r hsum
  rw [map_sum, map_zero] at hs2
  simp only [map_pow, hr1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hs2
  have hdvd := (CharP.cast_eq_zero_iff κ l p).1 hs2
  exact hpl ((Nat.prime_dvd_prime_iff_eq (Fact.out) hp).1 hdvd).symm

end PadicSections.G.LtL_Kcd_K
