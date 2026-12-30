import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.IsotypicPicard.LogarithmicDerivative
import Gln.AnabelianGeometry.Foundations.Curves.FunctionSubfields.TameSymbols

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem fixedElementOfNonprincipal_of (hAu0 : CurveAutomorphismProperties) (hDe : DerivationStatement) (hDe2 : DerivationStatementTwo) (hInducedJacobianMapProperty : InducedJacobianMapProperty) (hPv : PlaceDivisorSecondStatement) (hKth : Kth) (hKtd : Ktd)
    (hKtf : Ktf) (hKta : Kta) (hKtb : Ktb) (hKtc : Ktc) (hneg : ThetaPullbackAlongNeg) : FixedElementOfNonprincipal := by
  intro p k Ω _ _ _ hp hU C₀ C' hC₀ hC' Δ' T₀ Φ d η i hJ hT₀ hh T hT r ι pr hPw hPwK π' hM G _ _ ρ ρ'
    hcard hAu hAu' u hu ε hε1 hε2 hε3 t hpr a e D hae hKc hD
  obtain ⟨hMt, hMw, huJ, hMe⟩ :=
    morphism_equivariance_of_jacobian_action (hh := hh) hAu0 hDe hInducedJacobianMapProperty hPv hp hU hC₀ hC' hJ hT₀ hPwK hM ρ ρ' hAu hAu' u hu t hpr
  obtain ⟨D₀, -, e₀, hv₀, -⟩ := hKta p k k Ω hp hU C' hC' C₀.g T₀ hT₀ _ hMw a
  have hK0 : HasThetaPullbackDatum C' T₀ (fun V => pr t (π' V - π' C'.inf)) a D₀ := ⟨e₀, hv₀⟩
  obtain ⟨hKe, hKw⟩ := fR4_L34 hAu0 hDe hInducedJacobianMapProperty hPv hKth hKtd hKtf hKta hKtb hKtc hneg hp hU hC₀ hC' hJ hT₀
    hPwK hM ρ ρ' hAu hAu' u hu t hpr ε a D₀ hK0
  have hDD' := ((hKtb p k k Ω hp hU C' hC' C₀.g T₀ hT₀ _ (hMe ε) a D hKc).2 _).mp hKe
  have hKwD := ((hKtb p k k Ω hp hU C' hC' C₀.g T₀ hT₀ _ hMw _ _ hKw).2 D).mpr
    (by simpa using neg_mem hDD')
  have heD := sum_smul_push_sub_card_smul_mem_prin ρ' ε hε2 hε3 D D₀ hDD'
  have hmul : ∀ (πm : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T₀), Mor k C' T₀ πm → ∀ (b : T₀.M) (E : C'.Dv), HasThetaPullbackDatum C' T₀ πm b E →
      ∀ n : ℕ, HasThetaPullbackDatum C' T₀ πm (n • b) (n • E) := by
    intro πm hπm b E hb n
    have := hasThetaPullbackDatum_sum_smul_point hKta hKtb hKtc hKtf hp hU hC' hT₀ hπm (Finset.univ : Finset Unit)
      (fun _ => (n : ℤ)) (fun _ => b) (fun _ => E) (fun _ => hb)
    simpa [natCast_zsmul] using this
  have hKp := hmul _ (hMe ε) a D hKc (p ^ e)
  have hK0' : HasThetaPullbackDatum C' T₀ (fun V => ∑ x, ε x • u x (pr t (π' V - π' C'.inf))) (p ^ e • a) 0 :=
    hKtf p k k Ω hp hU C' hC' C₀.g T₀ hT₀ _ (hMe ε) _ (Or.inl hae)
  have hpe : p ^ e • D ∈ B.Prin Ω C'.F := by
    have := ((hKtb p k k Ω hp hU C' hC' C₀.g T₀ hT₀ _ (hMe ε) _ _ hK0').2 _).mp hKp
    simpa using neg_mem this
  have hex : ∃ m : ℕ, p ^ m • D ∈ B.Prin Ω C'.F := ⟨e, hpe⟩
  have hm := Nat.find_spec hex
  have hm0 : Nat.find hex ≠ 0 := by
    intro h; rw [h, pow_zero, one_smul] at hm; exact hD hm
  have hjm : Nat.find hex - 1 + 1 = Nat.find hex := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)
  set j := Nat.find hex - 1 with hjdef
  have hj : p ^ j • D ∉ B.Prin Ω C'.F := Nat.find_min hex (by omega)
  have hj1 : p ^ (j + 1) • D ∈ B.Prin Ω C'.F := by rw [hjm]; exact hm
  have hKwj := hmul _ hMw _ D hKwD (p ^ j)
  have hKtj : HasThetaPullbackDatum C' T₀ (fun V => pr t (π' V)) (p ^ j • ∑ x, ε x • DegreeZeroDivisorPushHom i (ka (ρ x⁻¹)) a) (p ^ j • D) := by
    refine hasThetaPullbackDatum_of_sub_const hKtd hKtf hp hU hC' hT₀ hMw hMt ?_ _ _ hKwj
    intro V V'
    simp only [map_sub]
    abel
  let as : Fin (r + 1) → T₀.M := fun s => if s = t then p ^ j • ∑ x, ε x • DegreeZeroDivisorPushHom i (ka (ρ x⁻¹)) a else 0
  let Ds : Fin (r + 1) → C'.Dv := fun s => if s = t then p ^ j • D else 0
  obtain ⟨A, hA⟩ := QuotientAddGroup.mk_surjective (∑ s, ι s (ZarhinThetaJacobians.cl T₀ (as s)))
  have hMs := (hPwK.1 C' π' as A Ds hC' hM hA).1
  have hKA := (hPwK.1 C' π' as A Ds hC' hM hA).2 (fun s => by
    by_cases hs : s = t
    · subst hs; simp only [as, Ds, if_true]; exact hKtj
    · simp only [as, Ds, hs, if_false]
      exact hKtf p k k Ω hp hU C' hC' C₀.g T₀ hT₀ _ (hMs s) 0 (Or.inl T₀.Λ.zero_mem))
  have hsumD : ∑ s, Ds s = p ^ j • D := by simp [Ds]
  rw [hsumD] at hKA
  obtain ⟨f, hf0, hfD⟩ := hj1
  have hfD' : B.IsDivOf Ω C'.F f (p • (p ^ j • D)) := by
    rw [smul_smul, ← pow_succ']; exact hfD
  refine ⟨Δ'.dl f, Submodule.subset_span ⟨A, p ^ j • D, f, hKA, hf0, hfD', rfl⟩, ?_, ?_⟩
  · intro h0
    have hdr : Δ'.dr f = 0 := by
      simp only [CoordinateDerivation₂.dl, div_eq_zero_iff] at h0
      exact h0.resolve_right hf0
    obtain ⟨g, rfl⟩ := ((hDe2 p k k Ω hp hU C' hC' Δ').1 f).mp hdr
    apply hj
    refine ⟨g, fun hg => hf0 (by rw [hg, zero_pow hp.ne_zero]), fun V τ hτ => ?_⟩
    have h1 := hfD' V τ hτ
    rw [map_pow] at h1
    have e1 : V.1.valuation τ ^ ((p • p ^ j • D) V) = (V.1.valuation τ ^ ((p ^ j • D) V)) ^ p := by
      rw [← zpow_natCast, ← zpow_mul]
      congr 1
      simp only [Finsupp.smul_apply, smul_eq_mul, nsmul_eq_mul]
      ring
    rw [e1] at h1
    exact (pow_left_inj₀ zero_le' zero_le' hp.ne_zero).mp h1
  · have hsh : ∀ x, Δ'.sh (ρ' x) (Δ'.dl f) = Δ'.dl (ρ' x f) := fun x =>
      (hAu0 p k k Ω hp hU C' hC' Δ' (ρ' x) (hAu' x)).2.2.2.2.1 f
    simp only [hsh]
    have hγf : ∀ x, ρ' x f ≠ 0 := fun x => by simpa using hf0
    have hdlF := dlog_prod_zpow₂ Δ' Finset.univ (fun x => ρ' x f) ε hγf
    have hFdiv : ∀ s : Finset G, B.IsDivOf Ω C'.F (∏ x ∈ s, (ρ' x f) ^ ε x)
        (∑ x ∈ s, ε x • B.HDiv.push (ka (ρ' x)) (p ^ (j + 1) • D)) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty, Finset.sum_empty]
        intro V τ _
        simp
      | insert x s hx ih =>
        rw [Finset.prod_insert hx, Finset.sum_insert hx]
        exact isDivOf_mul_add₁₂
          (isDivOf_zpow_smul₂ (PadicSections.G.SUnitsModPowers.isDivOf_push (ka (ρ' x)) hfD) (ε x)) ih
    obtain ⟨g₀, hg₀, hg₀D⟩ := heD
    have hR := isDivOf_mul_add₁₂ (isDivOf_mul_add₁₂ (hFdiv Finset.univ)
      (isDivOf_inv_neg₈ (isDivOf_zpow_smul₂ hfD (Fintype.card G : ℤ))))
      (isDivOf_inv_neg₈ (isDivOf_zpow_smul₂ hg₀D ((p ^ (j + 1) : ℕ) : ℤ)))
    have hR0 : (∑ x, ε x • B.HDiv.push (ka (ρ' x)) (p ^ (j + 1) • D)) + -((Fintype.card G : ℤ) • (p ^ (j + 1) • D)) +
        -(((p ^ (j + 1) : ℕ) : ℤ) • ((∑ y, ε y • B.HDiv.push (ka (ρ' y)) D) - Fintype.card G • D)) = 0 := by
      simp only [map_nsmul, smul_sub, natCast_zsmul, Finset.smul_sum]
      simp only [smul_comm (p ^ (j + 1)) (ε _), smul_comm (p ^ (j + 1)) (Fintype.card G)]
      abel
    rw [hR0] at hR
    haveI : IsAlgClosed Ω := hU.2.2.1
    obtain ⟨-, -, -, hL, -⟩ := PadicSections.V.CBaseT_base Ω C'.F hC'.1
    obtain ⟨c, hc⟩ := PadicSections.V.exists_eq_const_of_isDivOf_zero hL hR
    have hfz : f ^ (Fintype.card G : ℤ) ≠ 0 := zpow_ne_zero _ hf0
    have hgz : g₀ ^ (((p ^ (j + 1) : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ hg₀
    have hFz : (∏ x, (ρ' x f) ^ ε x) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun x _ => zpow_ne_zero _ (hγf x))
    have hdlR := congrArg Δ'.dl hc
    rw [dlog_algebraMap, dlog_mul₂ Δ' (mul_ne_zero hFz (inv_ne_zero hfz)) (inv_ne_zero hgz),
      dlog_mul₂ Δ' hFz (inv_ne_zero hfz), dlog_inv₃ Δ' hfz, dlog_inv₃ Δ' hgz, dlog_zpow₃ Δ' hf0,
      dlog_zpow₃ Δ' hg₀, hdlF] at hdlR
    have hp0 : (p : C'.F) = 0 := by
      rw [← map_natCast (algebraMap Ω C'.F), ← map_natCast (algebraMap k Ω)]
      haveI : CharP k p := hU.1
      rw [CharP.cast_eq_zero, map_zero, map_zero]
    have hq0 : (((p ^ (j + 1) : ℕ) : ℤ) : C'.F) = 0 := by push_cast; rw [hp0, zero_pow (Nat.succ_ne_zero j)]
    rw [hq0, zero_mul, neg_zero, add_zero] at hdlR
    simp only [Algebra.smul_def, map_intCast, map_natCast]
    push_cast at hdlR ⊢
    linear_combination hdlR

end PadicSections.G.Mv
