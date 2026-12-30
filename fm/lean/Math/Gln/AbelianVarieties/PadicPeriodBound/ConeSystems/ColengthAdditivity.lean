import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.IntegralStability
import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.PrimeSets.PrimeIdealPowerGenerator

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PP ValLat
open PeriodBoundJetGap (Fld)
open PeriodBoundJetGap.Lq (zM cast_integralMatrix_eq_rationalMatrix)
namespace Gw
open Classical
variable {L : Type} [Field L] [NumberField L] {A : Arith} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem chartLaws_holds : ChartLaws L := HeightLimitLattices.head.2.2.1 L
omit [Fintype ι] in
theorem sc_cast (a : 𝓞 L) : intCastMatrix₂ ℚ (sc ι a) = ratM (diagonal fun _ : ι => (a : L)) := by
  rw [sc, cast_integralMatrix_eq_rationalMatrix, diagonal_map (map_zero _)]
theorem sc_mul (a b : 𝓞 L) : sc ι (a * b) = sc ι a * sc ι b := by
  refine Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective ?_
  change intCastMatrix₂ ℚ _ = intCastMatrix₂ ℚ _
  rw [show intCastMatrix₂ ℚ (sc ι a * sc ι b) = intCastMatrix₂ ℚ (sc ι a) * intCastMatrix₂ ℚ (sc ι b) from Matrix.map_mul (f := Int.castRingHom ℚ),
    sc_cast, sc_cast, sc_cast, ← chartLaws_holds.rat_mul, diagonal_mul_diagonal]
  rfl
omit [Fintype ι] in
theorem sc_nat (q : ℕ) : sc ι (q : 𝓞 L) = (q : ℤ) • 1 := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  by_cases e : a = a'
  · simp only [sc, zM, e, diagonal_apply_eq, ← nsmul_eq_mul, map_nsmul]
    simp [one_apply, Finsupp.single_apply, eq_comm]
  · simp [sc, zM, e]
variable {S S' : A.M.Sub (ι × B L)}
theorem img_sc (s : Stable S) {a : 𝓞 L} (h : a ≠ 0) : Arith.img (sc ι a) S = S := by
  have a1 : (a : L) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 h
  rw [Arith.img, sc_cast]
  refine le_antisymm (s _) (le_trans (le_of_eq ?_) (Sub.map_mono _ (s (a : L)⁻¹)))
  rw [Sub.map_map, ← chartLaws_holds.rat_mul, diagonal_mul_diagonal]
  simp only [mul_inv_cancel₀ a1]
  rw [diagonal_one, chartLaws_holds.rat_one, Sub.map_one]
theorem red_le (P) {t : Matrix κ ι ℤ} {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : S.map (intCastMatrix₂ ℚ t) ≤ S') :
    (A.red P S).map (intCastMatrix₂ _ t) ≤ A.red P S' := (A.red_map P t S).1.trans ((A.red P).monotone h)
theorem integrallyStable_reduction (P) (s : Stable S) : IsStableUnderIntegers (A.red P S) := fun a => red_le P (by rw [sc_cast]; exact s _)
theorem red_lo (dg : Degree A) (P) (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (w : A.Word S) :
    lg (Arith.img t S) ≤ lg (M := (A.res P).M) ((A.red P S).map (intCastMatrix₂ _ t)) + A.tauAt P t S := by
  have := ENNReal.toReal_mono (Arith.tauAtE_ne_top P (dg.summable t S w)) (A.red_map P t S).2
  rw [toReal_rel, rel, inf_eq_right.2 (A.red_map P t S).1, val_eq_length, A.reduction_length] at this
  exact sub_le_iff_le_add'.1 this
section
variable (dg : Degree A) (s : Stable S) (w : A.Word S) (l : Nat.Primes)
include dg s w
theorem tau_mul {a b : 𝓞 L} (ha : a ≠ 0) (hb : b ≠ 0) :
    A.tauAt l (sc ι (a * b)) S = A.tauAt l (sc ι a) S + A.tauAt l (sc ι b) S := by
  have h := Arith.tauAtE_mul l (sc ι a) (sc ι b) S
  have k : Arith.ker (sc ι a) S = ⊥ := RkLat.eq_bot_of_val (by
    have := length_eq_map_add_ker (intCastMatrix₂ ℚ (sc ι a)) S
    rw [show S.map _ = S from img_sc s ha] at this
    change lg _ ≤ 0
    linarith)
  rw [img_sc s hb, k, Arith.bar_bot, (A.pl l).T.rel_of_le bot_le, add_zero, ← sc_mul] at h
  simp only [Arith.tauAt_eq]
  rw [h, ENNReal.toReal_add (Arith.tauAtE_ne_top l (dg.summable _ S w)) (Arith.tauAtE_ne_top l (dg.summable _ S w))]
omit dg s w in
theorem tau_nat {q : ℕ} (h : q ≠ 0) : A.tauAt l (sc ι (q : 𝓞 L)) S = padicValNat l q * lg S := by
  rw [sc_nat, Arith.tauAt_eq, Arith.tauAtE_smul l (Int.natCast_ne_zero.2 h), Arith.tauAtE_split l (mul_one 1), zero_add,
    Arith.img, show intCastMatrix₂ ℚ (1 : Matrix (ι × B L) _ ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, Sub.map_one,
    padicValInt.of_nat]
  exact ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (RkLat.val_nonneg S))
theorem tau_dvd {a b : 𝓞 L} {m : ℕ} (e : a * b = m) (h : ¬l.1 ∣ m) : A.tauAt l (sc ι a) S = 0 := by
  have m0 : m ≠ 0 := fun z => h (z ▸ dvd_zero _)
  have n := mul_ne_zero_iff.1 (e.trans_ne (Nat.cast_ne_zero.2 m0))
  have := tau_mul dg s w l n.1 n.2
  rw [e, tau_nat l m0, padicValNat.eq_zero_of_not_dvd h] at this
  have a₁ := PeriodBoundJetGap.Gq.tauAt_nonneg l (sc ι a) S
  have a₂ := PeriodBoundJetGap.Gq.tauAt_nonneg l (sc ι b) S
  simp only [Nat.cast_zero, zero_mul] at this
  linarith
theorem tau_cop {u : 𝓞 L} (h₀ : u ≠ 0) (h : IsCoprime u l.1) : A.tauAt l (sc ι u) S = 0 := by
  haveI : Fact l.1.Prime := ⟨l.2⟩
  haveI : Fintype (𝓞 L ⧸ Ideal.span {u}) := @Fintype.ofFinite _ (Ideal.finiteQuotientOfFreeOfNeBot _ (by simpa using h₀))
  obtain ⟨b, e⟩ : u ∣ (card (𝓞 L ⧸ Ideal.span {u}) : ℕ) := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 (by
    rw [map_natCast, Nat.cast_card_eq_zero]))
  refine tau_dvd dg s w l e.symm fun d => not_isUnit_prime_of_dvd_card d ?_
  have := h.map (Ideal.Quotient.mk (Ideal.span {u}))
  rwa [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self u), isCoprime_zero_left, map_natCast] at this
theorem tau_pow {a : 𝓞 L} (h : a ≠ 0) : ∀ n : ℕ, A.tauAt l (sc ι (a ^ n)) S = n * A.tauAt l (sc ι a) S
  | 0 => by simpa using tau_nat (S := S) l one_ne_zero
  | n + 1 => by rw [pow_succ, tau_mul dg s w l (pow_ne_zero _ h) h, tau_pow h n]; push_cast; ring
end
variable {v : Plc L} (D : ResidueQuotientAtPlace v)
def reductionAtPrime (S : A.M.Sub (ι × B L)) : (A.res v.p).M.Sub (ι × D.rp.B) := (A.red v.p S).map (D.Q ι)
theorem reductionAtPrime_mono (h : S ≤ S') : reductionAtPrime D S ≤ reductionAtPrime D S' := Sub.map_mono _ ((A.red _).monotone h)
theorem length_reductionAtPrime_mul_card (dg : Degree A) (s : Stable S) (w : A.Word S) : lg (reductionAtPrime D S) * card (B L) = card D.rp.B * lg S := by
  haveI : Fact v.p.1.Prime := ⟨v.p.2⟩
  obtain ⟨Ta, ⟨C, -, Fl⟩, -⟩ := HeightLimitLattices.head.2.2.2 A dg
  obtain ⟨a, a', u', π, π', u, h, h0, aI, a'I, e₁, c₁, e₂, c₂, e₃, nm⟩ := MumfordTateTateForms.N.exists_generator_prime_ideal_pow v.p.1 v.p.2 v.I v.max v.mem v.unr
  have p0 : (v.p.1 : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.2 v.p.2.ne_zero
  have nu : ∀ x : 𝓞 L, IsCoprime x v.p.1 → x ≠ 0 := fun x c z =>
    v.max.ne_top (Ideal.eq_top_of_isUnit_mem _ v.mem (isCoprime_zero_left.1 (z ▸ c)))
  have n₁ := mul_ne_zero_iff.1 (e₁.trans_ne (mul_ne_zero p0 (nu _ c₁)))
  have n₂ := mul_ne_zero_iff.1 (e₃.trans_ne (pow_ne_zero _ p0))
  have t₁ := tau_mul dg s w v.p n₁.1 n₁.2
  rw [e₁, tau_mul dg s w v.p p0 (nu _ c₁), tau_cop dg s w v.p (nu _ c₁) c₁, tau_nat _ v.p.2.ne_zero, padicValNat_self] at t₁
  have t₂ := tau_pow dg s w v.p n₁.1 h
  rw [e₂, tau_mul dg s w v.p n₂.1 (nu _ c₂), tau_cop dg s w v.p (nu _ c₂) c₂] at t₂
  have t₃ := (Fl L).index ι S π w s (RingOfIntegers.coe_ne_zero_iff.2 n₂.1)
  rw [← sc_cast, (Ta.int _ S w).1, Arith.tau, tsum_eq_single v.p fun l hl => by
    rw [tau_dvd dg s w l (e₃.trans (Nat.cast_pow _ _).symm) fun d =>
      hl (Subtype.ext ((Nat.prime_dvd_prime_iff_eq l.2 v.p.2).1 (l.2.dvd_of_dvd_pow d))), mul_zero], ← Rat.cast_abs, nm,
    show Nat.card (𝓞 L ⧸ v.I) = _ from D.card, eq_div_iff (Nat.cast_ne_zero.2 card_ne_zero)] at t₃
  push_cast at t₃
  rw [Real.log_pow, Real.log_pow] at t₃
  have r₁ := red_lo dg v.p (sc ι a) w
  have r₂ := red_lo dg v.p (sc ι a') w
  rw [img_sc s n₁.1] at r₁
  obtain ⟨R, hR⟩ := Q_fac D (ι := ι) fun x e => a'I x ((rho_zero v).1 e)
  rw [img_sc s n₁.2, hR, ← Sub.map_map] at r₂
  have r₃ := length_map_le₆ (M := (A.res v.p).M) R (reductionAtPrime D S)
  have r₄ := length_eq_map_add_ker (M := (A.res v.p).M) (D.Q ι) (A.red v.p S)
  have r₅ := length_strictMono.monotone (le_inf (integrallyStable_reduction v.p s a) (sc_ker D ((rho_zero v).2 aI)))
  rw [A.reduction_length] at r₄
  have k : lg (reductionAtPrime D S) = A.tauAt v.p (sc ι a) S := by
    unfold reductionAtPrime at r₃ ⊢
    simp only [Nat.cast_one] at t₁
    linarith
  have q0 : 0 < Real.log v.p.1 := Real.log_pos (by exact_mod_cast v.p.2.one_lt)
  refine mul_left_cancel₀ (mul_ne_zero q0.ne' (Nat.cast_ne_zero.2 h0.ne' : (h : ℝ) ≠ 0)) ?_
  rw [k]
  rw [add_zero] at t₂
  rw [t₂] at t₃
  linarith

theorem sum_def (D : ∀ v : Plc L, ResidueQuotientAtPlace v) (Ps : Finset Nat.Primes) (Q : Finset (Plc L)) : (∀ v ∈ Q, v.p ∈ Ps) →
    ∀ X X' : ∀ P, (A.res P).M.Sub (ι × B L), (∀ P, IsStableUnderIntegers (X P) ∧ IsStableUnderIntegers (X' P) ∧ X' P ≤ X P) →
    ∑ v ∈ Q, Real.log v.p.1 * (lg (M := (A.res v.p).M) ((X v.p).map ((D v).Q ι)) - lg (M := (A.res v.p).M) ((X' v.p).map ((D v).Q ι))) ≤
      ∑ P ∈ Ps, Real.log P.1 * (lg (X P) - lg (X' P)) := by
  induction Q using Finset.induction_on with
  | empty => exact fun _ X X' h => Finset.sum_nonneg fun P _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (sub_nonneg.2 (length_strictMono.monotone (h P).2.2))
  | insert v Q n ih =>
    intro m X X' h
    let u := fun X : ∀ P, (A.res P).M.Sub (ι × B L) => Function.update X v.p (X v.p ⊓ Sub.comap ((D v).Q ι) ⊥)
    have key : ∀ X : ∀ P, (A.res P).M.Sub (ι × B L), (∀ P, IsStableUnderIntegers (X P)) → ∀ w ∈ Q, (u X w.p).map ((D w).Q ι) = (X w.p).map ((D w).Q ι) := by
      intro X h w hw
      by_cases e : w.p = v.p
      · have ne : w ≠ v := fun z => n (z ▸ hw)
        obtain ⟨p, I, _, _, _⟩ := v
        obtain ⟨p', I', _, _, _⟩ := w
        cases e
        obtain ⟨c, hc, c', hc', e⟩ := Ideal.isCoprime_iff_exists.1 (Ideal.isCoprime_iff_sup_eq.2
          (Ideal.IsMaximal.coprime_of_ne ‹I.IsMaximal› ‹I'.IsMaximal› fun z => ne (by cases z; rfl)))
        simp only [u, Function.update_self]
        refine le_antisymm (Sub.map_mono _ inf_le_left) ((sc_one _ (c := c) ?_).ge.trans (Sub.map_mono _ (le_inf (h _ c) (sc_ker _ ((rho_zero _).2 hc)))))
        rw [eq_sub_of_add_eq e, map_sub, map_one, (rho_zero _).2 hc', sub_zero]
      · simp only [u, Function.update_of_ne e]
    have i := ih (fun w a => m w (Finset.mem_insert_of_mem a)) (u X) (u X') fun P => by
      by_cases e : P = v.p
      · subst e
        simp only [u, Function.update_self]
        exact ⟨(h _).1.ker _, (h _).2.1.ker _, inf_le_inf_right _ (h _).2.2⟩
      · simpa only [u, Function.update_of_ne e] using h P
    have mv := m v (Finset.mem_insert_self _ _)
    rw [Finset.sum_congr rfl fun w a => by rw [key X (fun P => (h P).1) w a, key X' (fun P => (h P).2.1) w a],
      ← Finset.add_sum_erase _ _ mv, Finset.sum_congr rfl (s₂ := Ps.erase v.p) (g := fun P => Real.log P.1 * (lg (X P) - lg (X' P)))
        fun P a => by simp only [u, Function.update_of_ne (Finset.ne_of_mem_erase a)]] at i
    simp only [u, Function.update_self] at i
    rw [Finset.sum_insert n, ← Finset.add_sum_erase _ _ mv, length_eq_map_add_ker ((D v).Q ι) (X v.p), length_eq_map_add_ker ((D v).Q ι) (X' v.p)]
    linarith

end Gw
end PeriodBoundConeSystems
