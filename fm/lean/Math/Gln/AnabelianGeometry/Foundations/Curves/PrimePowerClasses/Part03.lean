import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PrimePowerClasses.RootIntegrality
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem exists_eq_add_of_mem_componentClassSpan {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
    {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F) (p : ℕ) {s : BadPlace M → ZMod p} (hs : s ∈ ComponentClassSpan M p) :
    ∃ (c1 : Fin M.n → ZMod p) (c2 : BadPlaceClasses M → ZMod p), ∀ e, s e = c1 e.1.1 + c2 (BadPlaceClass M e) := by
  induction hs using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact ⟨c, 0, fun e => by simp⟩
    · exact ⟨0, c, fun e => by simp⟩
  | zero => exact ⟨0, 0, fun e => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a1, a2, ha⟩ := hx
    obtain ⟨d1, d2, hd⟩ := hy
    exact ⟨a1 + d1, a2 + d2, fun e => by simp only [Pi.add_apply, ha, hd]; ring⟩
  | neg x _ hx =>
    obtain ⟨a1, a2, ha⟩ := hx
    exact ⟨-a1, -a2, fun e => by simp only [Pi.neg_apply, ha]; ring⟩

theorem pow_mod_eq_of_pow_eq_one₂ {G : Type} [Monoid G] {Z : G} {p : ℕ} (hZ : Z ^ p = 1) (m : ℕ) : Z ^ (m % p) = Z ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m p, pow_add, pow_mul, hZ, one_pow, one_mul]

theorem pow_val_add_of_pow_eq_one {G : Type} [Monoid G] {Z : G} {p : ℕ} [NeZero p] (hZ : Z ^ p = 1) (x y : ZMod p) :
    Z ^ (x + y).val = Z ^ x.val * Z ^ y.val := by
  rw [ZMod.val_add, pow_mod_eq_of_pow_eq_one₂ hZ, pow_add]

theorem rootExponentsQuotientSpan_of (hM2 : M2) : RootExponentsQuotientSpan := by
  intro l _ Ω κ F _ _ _ _ b M p ze hp hpl hze f f' s s' hR hR' hB
  obtain ⟨y, h, hy, hh, hhc, hv⟩ := hR
  obtain ⟨y', h', hy', hh', hhc', hv'⟩ := hR'
  obtain ⟨hEq, -, hM2w⟩ := hM2 l Ω κ F b M
  have hp0 : p ≠ 0 := hp.ne_zero
  have : NeZero p := ⟨hp0⟩
  obtain ⟨c1, c2, hc⟩ := exists_eq_add_of_mem_componentClassSpan M p hB
  have hzeO : IsPrimitiveRoot ze p :=
    (IsPrimitiveRoot.map_iff_of_injective (f := b.O.subtype) Subtype.val_injective).1 hze
  set Z : F := algebraMap Ω F ze.1 with hZ
  have hZp : Z ^ p = 1 := by rw [hZ, ← map_pow, hze.pow_eq_one, map_one]
  have hZm : ∀ i, Z ∈ M.V i := fun i => algebraMap_integer_mem_V M i ze
  have hζp : b.r ze ^ p = 1 := by rw [← map_pow, hzeO.pow_eq_one, map_one]
  have hζ0 : b.r ze ≠ 0 := by intro e; rw [e, zero_pow hp0] at hζp; exact zero_ne_one hζp
  let E : ZMod p → F := fun x => Z ^ x.val
  have hE : ∀ x x', E (x + x') = E x * E x' := fun x x' => pow_val_add_of_pow_eq_one hZp x x'
  have hEp : ∀ x, E x ^ p = 1 := fun x => by
    simp only [E]; rw [← pow_mul, mul_comm, pow_mul, hZp, one_pow]
  have hE0 : ∀ x, E x ≠ 0 := fun x h0 => by have := hEp x; rw [h0, zero_pow hp0] at this; exact zero_ne_one this
  have hEm : ∀ i x, E x ∈ M.V i := fun i x => pow_mem (hZm i) _
  have hEr : ∀ i x, M.red i (E x) = algebraMap κ (M.Fb i) (b.r ze ^ x.val) := fun i x => by
    simp only [E]; rw [(pow_mem_and_red_pow M (hZm i) _).2, hZ, LtL_valuationRingModelStatement_bH_cred M i ze, map_pow]
  let d : M.SpecialFibrePlace → ZMod p := fun w => if hw : M.Gd w then -c1 w.1 else c2 (BadPlaceClass M ⟨w, hw⟩)
  let Y : Fin M.n → F := fun i => y i / y' i * E (-c1 i)
  let H : M.SpecialFibrePlace → F := fun w => h w / h' w * E (d w)
  refine ⟨Y, H, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨mul_ne_zero (div_ne_zero (hy i).1 (hy' i).1) (hE0 _), ?_⟩
    have e : Y i ^ p / (f / f') = (y i ^ p / f) / (y' i ^ p / f') := by
      simp only [Y]; rw [mul_pow, hEp, mul_one, div_pow]; ring
    rw [e]; exact valuation_div_sub_one_lt_one₂ _ (hy i).2 (hy' i).2
  · intro w
    have e : H w ^ p / (f / f') = (h w ^ p / f) / (h' w ^ p / f') := by
      simp only [H]; rw [mul_pow, hEp, mul_one, div_pow]; ring
    rw [e]
    refine ⟨fun w' hw' => ?_, fun Q hQ => ?_⟩
    · obtain ⟨hBm, hBv⟩ := (hh w).1 w' hw'
      obtain ⟨hBm', hBv'⟩ := (hh' w).1 w' hw'
      have hv1 := valuation_eq_one_of_Val_ne_zero w'.2 hBv' one_ne_zero
      have hr0 : M.red w'.1 (h' w ^ p / f') ≠ 0 := by intro e0; rw [e0, map_zero] at hv1; exact zero_ne_one hv1
      obtain ⟨hBi, hBir⟩ := inv_mem_and_red_inv₂ M hBm' hr0
      rw [div_eq_mul_inv]
      obtain ⟨hm, hr⟩ := mul_mem_and_red_mul M hBm hBi
      refine ⟨hm, ?_⟩
      rw [hr, hBir, ← div_eq_mul_inv]
      have := Val_div₂ w'.2 hBv hBv' one_ne_zero
      rwa [div_one] at this
    · obtain ⟨c, hc1, hc2⟩ := (hM2w w).2.2 (h' w ^ p / f') (hh' w).2 (fun w' hw' => ((hh' w).1 w' hw').1)
      have hcone : c = 1 := Val_unique₂ w.2 (hc1 w (hEq.refl w)) ((hh' w).1 w (hEq.refl w)).2
      obtain ⟨c', hc'v, hc'r⟩ := hc2 Q hQ
      have hc'0 : (c'.1 : Ω) ≠ 0 := by
        intro e0; have : c' = 0 := Subtype.ext e0
        rw [this, map_zero, hcone] at hc'r; exact zero_ne_one hc'r
      have hv1 := valuation_eq_one_of_Val_ne_zero Q hc'v hc'0
      rw [← ValuationSubring.valuation_le_one_iff, map_div₀, hv1, div_one]
      exact (ValuationSubring.valuation_le_one_iff _ _).2 ((hh w).2 Q hQ)
  · intro w w' hww
    simp only [H]
    rw [hhc w w' hww, hhc' w w' hww]
    by_cases hw : M.Gd w
    · have := hw.1 w' hww; subst this; rfl
    by_cases hw' : M.Gd w'
    · have := hw'.1 w (hEq.symm hww); subst this; rfl
    have hcl : BadPlaceClass M ⟨w, hw⟩ = BadPlaceClass M ⟨w', hw'⟩ := by
      apply Subtype.ext
      show {x | M.SameChartValues w x} = {x | M.SameChartValues w' x}
      ext x
      exact ⟨fun h1 => hEq.trans (hEq.symm hww) h1, fun h1 => hEq.trans hww h1⟩
    simp only [d, dif_neg hw, dif_neg hw', hcl]
  · intro w
    have hgoal : (if hw : M.Gd w then (1 : κ) else b.r ze ^ ((0 : BadPlace M → ZMod p) ⟨w, hw⟩).val) = 1 := by
      split_ifs <;> simp
    rw [hgoal]
    let σ : M.SpecialFibrePlace → (BadPlace M → ZMod p) → ZMod p := fun w0 t => if hw : M.Gd w0 then 0 else t ⟨w0, hw⟩
    have hvs : ∀ (t : BadPlace M → ZMod p) (x : F) (hx : x ∈ M.V w.1),
        ArtinSchreierPicard.Val w.2 (M.red w.1 x) (if hw : M.Gd w then 1 else b.r ze ^ (t ⟨w, hw⟩).val) →
        ArtinSchreierPicard.Val w.2 (M.red w.1 x) (b.r ze ^ (σ w t).val) := by
      intro t x _ hx
      by_cases hw : M.Gd w
      · rw [dif_pos hw] at hx; simp only [σ, dif_pos hw, ZMod.val_zero, pow_zero]; exact hx
      · rw [dif_neg hw] at hx; simp only [σ, dif_neg hw]; exact hx
    obtain ⟨hUm, hUv⟩ := hv w
    obtain ⟨hUm', hUv'⟩ := hv' w
    have hU := hvs s _ hUm hUv
    have hU' := hvs s' _ hUm' hUv'
    have hα' : b.r ze ^ (σ w s').val ≠ 0 := pow_ne_zero _ hζ0
    have hv1 := valuation_eq_one_of_Val_ne_zero w.2 hU' hα'
    have hr0 : M.red w.1 (y' w.1 / h' w) ≠ 0 := by intro e0; rw [e0, map_zero] at hv1; exact zero_ne_one hv1
    obtain ⟨hUi, hUir⟩ := inv_mem_and_red_inv₂ M hUm' hr0
    have hEa : E (-c1 w.1) = E (-c1 w.1 - d w) * E (d w) := by rw [← hE, sub_add_cancel]
    have e : Y w.1 / H w = y w.1 / h w * (y' w.1 / h' w)⁻¹ * E (-c1 w.1 - d w) := by
      simp only [Y, H]
      rw [hEa, ← mul_assoc, mul_div_mul_right _ _ (hE0 _)]
      ring
    rw [e]
    obtain ⟨hm1, hr1⟩ := mul_mem_and_red_mul M hUm hUi
    obtain ⟨hm2, hr2⟩ := mul_mem_and_red_mul M hm1 (hEm w.1 (-c1 w.1 - d w))
    refine ⟨hm2, ?_⟩
    rw [hr2, hr1, hUir, hEr, ← div_eq_mul_inv]
    have := Val_mul_algebraMap w.2 (Val_div₂ w.2 hU hU' hα') (b.r ze ^ (-c1 w.1 - d w).val)
    convert this using 1
    have hsum : σ w s + (-c1 w.1 - d w) = σ w s' := by
      by_cases hw : M.Gd w
      · simp only [σ, d, dif_pos hw]; ring
      · simp only [σ, d, dif_neg hw]
        have := hc ⟨w, hw⟩
        simp only [Pi.sub_apply] at this
        linear_combination this
    rw [div_mul_eq_mul_div, ← pow_val_add_of_pow_eq_one hζp, hsum, div_self hα']
end PadicSections.G.LocalCurveModels
