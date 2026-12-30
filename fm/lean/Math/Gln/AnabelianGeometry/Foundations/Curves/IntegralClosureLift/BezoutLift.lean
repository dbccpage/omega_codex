import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.IntegralClosureLift.Statement
import Gln.AnabelianGeometry.Foundations.Curves.IntegralClosureLift.Subalgebra
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
namespace ReductionPolynomialEval
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
lemma red_add {i : Fin M.n} {a c : F} (ha : a ∈ M.V i) (hc : c ∈ M.V i) : M.red i (a + c) = M.red i a + M.red i c := by
  rw [IntegralClosureSubalgebra.red_of (add_mem ha hc), IntegralClosureSubalgebra.red_of ha, IntegralClosureSubalgebra.red_of hc, ← map_add]; rfl
lemma up_eq (c : b.O) : ArtinSchreierPicard.up b.O c = algebraMap Ω F c.1 := rfl
lemma red_alg (i : Fin M.n) (c : b.O) : M.red i (algebraMap Ω F c.1) = algebraMap κ (M.Fb i) (b.r c) := by
  rw [IntegralClosureSubalgebra.red_of (IntegralClosureSubalgebra.alg_mem i c)]; exact (M.rd i).2.2.2 c _
lemma eval_mem_gaussValuation (i : Fin M.n) (q : Polynomial b.O) {v : F} (hv : v ∈ M.V i) : q.eval₂ (ArtinSchreierPicard.up b.O) v ∈ M.V i := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  exact sum_mem (fun k _ => mul_mem (IntegralClosureSubalgebra.alg_mem i _) (pow_mem hv k))
lemma red_eval (i : Fin M.n) (q : Polynomial b.O) {v : F} (hv : v ∈ M.V i) :
    M.red i (q.eval₂ (ArtinSchreierPicard.up b.O) v) = q.eval₂ ((algebraMap κ (M.Fb i)).comp b.r) (M.red i v) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval₂_add, Polynomial.eval₂_add, red_add (eval_mem_gaussValuation i p hv) (eval_mem_gaussValuation i q hv), hp, hq]
  | monomial n c =>
    rw [Polynomial.eval₂_monomial, Polynomial.eval₂_monomial, up_eq, IntegralClosureSubalgebra.red_mul (IntegralClosureSubalgebra.alg_mem i c) (pow_mem hv n),
      IntegralClosureSubalgebra.red_pow hv, red_alg, RingHom.comp_apply]
lemma eval_residue_mem_place (w : M.SpecialFibrePlace) (q : Polynomial b.O) {x : M.Fb w.1} (hx : x ∈ w.2.1) :
    q.eval₂ ((algebraMap κ (M.Fb w.1)).comp b.r) x ∈ w.2.1 := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  exact sum_mem (fun k _ => mul_mem (w.2.2.1 _) (pow_mem hx k))
end ReductionPolynomialEval
open IntegralClosureSubalgebra ReductionPolynomialEval in
theorem reductionFromIntegral_isAwayFromConstantTerms (hM1 : M1) (hM2 : M2) (hM3 : M3) (hSh : IntegralShift) : ReductionFromIntegral := by
  intro l _ Ω κ F _ _ _ _ b M hG m a ha hred
  have ht0 := t_ne M
  have m1u := (hM1 l Ω κ F b M M.t⁻¹ (Or.inr rfl)).1
  have haN := (((hM1 l Ω κ F b M M.t (Or.inl rfl)).1 a).1 ha).1
  obtain ⟨hbad, mc, h3⟩ := hM3 l Ω κ F b M
  have hres : ∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∈ w.2.1 → ∀ x ∈ IntegralOverChart b M.t, ∃ c : b.O, ArtinSchreierPicard.Val w.2 (M.red w.1 x) (b.r c) := by
    intro w hw x hx
    obtain ⟨Q, hQ⟩ := ((hM2 l Ω κ F b M).2.2 w).1
    have hch : M.ch w = M.t := by unfold GaussModel.ch; rw [if_pos hw]
    obtain ⟨c, -, hc⟩ := hQ x (by rw [hch]; exact hx)
    exact ⟨c, hc⟩
  have hvm : ∀ (w : M.SpecialFibrePlace) (x : M.Fb w.1) (c : κ), ArtinSchreierPicard.Val w.2 x c → x ∈ w.2.1 := by
    intro w x c h
    have h' : w.2.1.valuation (x - algebraMap κ _ c) < 1 := h
    have h2 := add_mem ((ValuationSubring.valuation_le_one_iff _ _).1 (le_of_lt h')) (w.2.2.1 c)
    rwa [sub_add_cancel] at h2
  have hcw0 : ∀ w : M.SpecialFibrePlace, ∃ c : b.O, M.red w.1 M.t ∈ w.2.1 → ArtinSchreierPicard.Val w.2 (M.red w.1 M.t) (b.r c) := by
    intro w
    by_cases hw : M.red w.1 M.t ∈ w.2.1
    · obtain ⟨c, hc⟩ := hres w hw M.t (mem_u M.t)
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose cw hcw using hcw0
  obtain ⟨Pt, hPtd⟩ : ∃ Pt : Polynomial b.O, Pt = ∏ w ∈ hbad.toFinset, (1 - Polynomial.C (cw w) * Polynomial.X) ^ mc := ⟨_, rfl⟩
  obtain ⟨e, he⟩ := hSh l Ω κ F b M.t a ht0 ha
  have hue : M.t⁻¹ ^ (e + m) * a ∈ IntegralOverChart b M.t⁻¹ := he _ (Nat.le_add_right e m)
  obtain ⟨y', hy', hy'r⟩ := h3 M.t⁻¹ (Or.inr rfl)
    (fun i => M.red i (Pt.eval₂ (ArtinSchreierPicard.up b.O) M.t⁻¹) * M.red i (M.t⁻¹ ^ m * a)) (by
    intro w hwu
    have hPt : M.red w.1 (Pt.eval₂ (ArtinSchreierPicard.up b.O) M.t⁻¹) ∈ w.2.1 := by
      rw [red_eval w.1 Pt (u_mem w.1)]; exact eval_residue_mem_place w Pt hwu
    have hA : M.red w.1 (M.t⁻¹ ^ m * a) ∈ w.2.1 := by
      by_cases hwt : M.red w.1 M.t ∈ w.2.1
      · obtain ⟨c, hc⟩ := hres w hwt a ha
        rw [red_mul (pow_mem (u_mem _) m) (haN _), red_pow (u_mem _)]
        exact mul_mem (pow_mem hwu _) (hvm w _ _ hc)
      · exact hred w hwt
    refine ⟨mul_mem hPt hA, fun hbw s hs => ?_⟩
    have hwB : w ∈ hbad.toFinset := hbad.mem_toFinset.2 hbw
    have hwt : M.red w.1 M.t ∈ w.2.1 := by by_contra h; exact hbw (hG w h)
    rw [map_mul]
    refine le_trans (mul_le_of_le_one_right' ((ValuationSubring.valuation_le_one_iff _ _).2 hA)) ?_
    rw [red_eval w.1 Pt (u_mem w.1), hPtd]
    simp only [Polynomial.eval₂_finsetProd, Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_one,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, RingHom.comp_apply, map_prod, map_pow]
    rw [← Finset.mul_prod_erase _ _ hwB]
    refine le_trans (mul_le_of_le_one_right' (Finset.prod_le_one' (fun w' _ => ?_))) ?_
    · exact pow_le_one' ((ValuationSubring.valuation_le_one_iff _ _).2 (sub_mem (one_mem _) (mul_mem (w.2.2.1 _) hwu))) _
    · refine pow_le_pow_left' ?_ mc
      have h1 : M.red w.1 M.t⁻¹ * M.red w.1 M.t = 1 := by
        rw [← red_mul (u_mem _) (t_mem _), inv_mul_cancel₀ ht0, red_one]
      have e1 : (1 : M.Fb w.1) - algebraMap κ (M.Fb w.1) (b.r (cw w)) * M.red w.1 M.t⁻¹ =
          M.red w.1 M.t⁻¹ * (M.red w.1 M.t - algebraMap κ (M.Fb w.1) (b.r (cw w))) := by
        linear_combination (-1 : M.Fb w.1) * h1
      rw [e1, map_mul]
      refine le_trans (mul_le_of_le_one_left' ((ValuationSubring.valuation_le_one_iff _ _).2 hwu)) ?_
      exact hs.2 _ (hcw w hwt))
  have hX : IsCoprime (Polynomial.X : Polynomial b.O) Pt := by
    have h0 : Pt.eval 0 = 1 := by rw [hPtd, Polynomial.eval_prod]; simp
    obtain ⟨Q, hQ⟩ : Polynomial.X ∣ Pt - 1 := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_zero_eq_eval_zero, h0, Polynomial.coeff_one_zero, sub_self]
    exact ⟨-Q, 1, by linear_combination hQ⟩
  obtain ⟨A, B, hAB⟩ := hX.pow_left (m := e)
  have hAB' : A.eval₂ (ArtinSchreierPicard.up b.O) M.t⁻¹ * M.t⁻¹ ^ e + B.eval₂ (ArtinSchreierPicard.up b.O) M.t⁻¹ * Pt.eval₂ (ArtinSchreierPicard.up b.O) M.t⁻¹ = 1 := by
    have h := congrArg (Polynomial.eval₂ (ArtinSchreierPicard.up b.O) M.t⁻¹) hAB
    simpa only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, Polynomial.eval₂_one] using h
  refine ⟨A.eval₂ (ArtinSchreierPicard.up b.O) M.t⁻¹ * (M.t⁻¹ ^ (e + m) * a) + B.eval₂ (ArtinSchreierPicard.up b.O) M.t⁻¹ * y',
    (I b M.t⁻¹).add_mem ((I b M.t⁻¹).mul_mem (mem_eval _ _) hue) ((I b M.t⁻¹).mul_mem (mem_eval _ _) hy'), fun i => ?_⟩
  have hAV := eval_mem_gaussValuation i A (u_mem i)
  have hBV := eval_mem_gaussValuation i B (u_mem i)
  have hPV := eval_mem_gaussValuation i Pt (u_mem i)
  have hueV := ((m1u _).1 hue).1 i
  have hy'V := ((m1u _).1 hy').1 i
  have hmV : M.t⁻¹ ^ m * a ∈ M.V i := mul_mem (pow_mem (u_mem i) m) (haN i)
  rw [red_add (mul_mem hAV hueV) (mul_mem hBV hy'V), red_mul hAV hueV, red_mul hBV hy'V, hy'r i]
  have eu : M.t⁻¹ ^ (e + m) * a = M.t⁻¹ ^ e * (M.t⁻¹ ^ m * a) := by ring
  rw [eu, red_mul (pow_mem (u_mem i) e) hmV]
  have h1 : M.red i (A.eval₂ (ArtinSchreierPicard.up b.O) M.t⁻¹) * M.red i (M.t⁻¹ ^ e) +
      M.red i (B.eval₂ (ArtinSchreierPicard.up b.O) M.t⁻¹) * M.red i (Pt.eval₂ (ArtinSchreierPicard.up b.O) M.t⁻¹) = 1 := by
    rw [← red_mul hAV (pow_mem (u_mem i) e), ← red_mul hBV hPV,
      ← red_add (mul_mem hAV (pow_mem (u_mem i) e)) (mul_mem hBV hPV), hAB', red_one]
  linear_combination (M.red i (M.t⁻¹ ^ m * a)) * h1
end PadicSections.G.LocalCurveModels
