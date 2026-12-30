import Gln.ArtinConjecture.GaloisFields.Assembly.PrimeRankTowers.SatakeShape
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.PowerSums
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.g1true
open DworkFamily.St ArtinGalois ArtinGalois.FieldTowers ArtinGalois.PW

variable {k : Fld} [NumberField k] [IsCMField k]

theorem smul_diag_pow_trace {n : ℕ} (z : ℂ) (d : Fin (2 * n + 1) → ℂ) (m : ℕ) :
    ((z • Matrix.diagonal d) ^ m).trace = ∑ a, (z * d a) ^ m := by
  rw [← Matrix.diagonal_smul, Matrix.diagonal_pow, Matrix.trace_diagonal]
  simp

theorem zeta_spec (hM : MemShape) (hk : BaseField k) (Tw : Tower2 k) (n : ℕ) (hN : Tw.N = 2 * n + 1) (i : Fam Tw)
    (v : (places k).V) (hv : v.1 ∉ Tw.S) :
    ∀ t ∈ i.2.1, (satAt Tw t v.1).prod = (zeta Tw i v : ℂ) ^ Tw.N := by
  obtain ⟨t₀, ht₀, hF⟩ := i.2.2
  have hP : ∀ t ∈ i.2.1, (satAt Tw t v.1).prod = (satAt Tw t₀ v.1).prod := fun t ht => by
    rw [hF] at ht
    exact (prod_sameFam Tw ht.2 v.1 hv).symm
  have hnorm : ‖(satAt Tw t₀ v.1).prod‖ = 1 := by
    have h1 := (hM k Tw n i.1 hk hN t₀ ht₀ v.1 hv).1
    generalize satAt Tw t₀ v.1 = s at h1
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.prod_cons, norm_mul, h1 a (Multiset.mem_cons_self _ _), one_mul]
      exact ih fun z hz => h1 z (Multiset.mem_cons_of_mem hz)
  have hex : ∃ z : Circle, ∀ t ∈ i.2.1, (satAt Tw t v.1).prod = (z : ℂ) ^ Tw.N := by
    refine ⟨Circle.exp (Complex.arg (satAt Tw t₀ v.1).prod / Tw.N), fun t ht => ?_⟩
    rw [hP t ht, Circle.coe_exp, ← Complex.exp_nat_mul]
    have hN0 : (Tw.N : ℂ) ≠ 0 := by
      rw [Nat.cast_ne_zero]
      omega
    have e := Complex.norm_mul_exp_arg_mul_I (satAt Tw t₀ v.1).prod
    rw [hnorm, Complex.ofReal_one, one_mul] at e
    conv_lhs => rw [← e]
    congr 1
    push_cast
    field_simp
  intro t ht
  rw [zeta, dif_pos hex]
  exact hex.choose_spec t ht

variable {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem trace_eq_satake_power_sum (hM : MemShape) (hk : BaseField k) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ)
    (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : WeightMassData T Tw) (hN : Tw.N = 2 * n + 1) (i : Fam Tw) (τ : Mem Tw i)
    (p : (places k).P) (hp : wOf p ∉ Tw.S) :
    (worldOfWeightMass T Tw n gc D).tracePowerAtPrime i p ((worldOfWeightMass T Tw n gc D).ev i τ).2 =
      ((satAt Tw τ.1 (wOf p)).map (· ^ ArtinGalois.AW.Places.deg p)).sum := by
  have ht : τ.1 ∈ Tw.Floor i.1 := by
    obtain ⟨t₀, -, hF⟩ := i.2.2
    exact ((Set.ext_iff.1 hF τ.1).1 τ.2.1).1
  obtain ⟨⟨v, b, m⟩, hbm⟩ := p
  have hv : v.1 ∉ Tw.S := by
    intro h
    apply hp
    simp only [wOf]
    split_ifs
    · exact (conjOf_mem_iff Tw _).2 h
    · exact h
  obtain ⟨hnorm, hconj, hshape⟩ := hM k Tw n i.1 hk hN τ.1 ht v.1 hv
  have hcard : (satAt Tw τ.1 v.1).card = 2 * n + 1 := (satAt_card Tw ht _ hv).trans hN
  show (if (places k).split v then
      (if b = true then (starRingEnd ℂ) (((zeta Tw i v : ℂ) • (pointAt Tw n i τ.1 v).val.val) ^ (m : ℕ)).trace
        else (((zeta Tw i v : ℂ) • (pointAt Tw n i τ.1 v).val.val) ^ (m : ℕ)).trace)
    else ((pointAt Tw n i τ.1 v).val.val ^ (m : ℕ)).trace) = _
  by_cases hs : (places k).split v
  · rw [if_pos hs]
    have hz0 : (zeta Tw i v : ℂ) ≠ 0 := Circle.coe_ne_zero _
    have hd : ∀ a : Fin (2 * n + 1), ‖(satAt Tw τ.1 v.1).toList.getD a.val 1‖ = 1 := by
      intro a
      have hl : a.val < (satAt Tw τ.1 v.1).toList.length := by rw [Multiset.length_toList, hcard]; exact a.isLt
      rw [List.getD_eq_getElem _ _ hl]
      exact hnorm _ (Multiset.mem_toList.1 (List.getElem_mem hl))
    have hU : Matrix.diagonal (fun a : Fin (2 * n + 1) =>
        ((zeta Tw i v : ℂ))⁻¹ * ((satAt Tw τ.1 v.1).toList.getD a.val 1)) ∈ ArtinGalois.AW.OddUnitaryGroup n := by
      refine diagonal_mem_UN _ fun a => ?_
      rw [norm_mul, hd a, norm_inv, Circle.norm_coe, inv_one, one_mul]
    have hG : (⟨_, hU⟩ : ArtinGalois.AW.OddUnitaryGroup n) ∈ ArtinGalois.AW.grp n ((places k).split v) := by
      show if (places k).split v then _ else _
      rw [if_pos hs]
      show Matrix.det (Matrix.diagonal _) = 1
      rw [Matrix.det_diagonal, Finset.prod_mul_distrib, prod_getD _ hcard, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, zeta_spec hM hk Tw n hN i v hv τ.1 τ.2.1, hN, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hz0)]
    have hval : (pointAt Tw n i τ.1 v).val.val = Matrix.diagonal (fun a : Fin (2 * n + 1) =>
        ((zeta Tw i v : ℂ))⁻¹ * ((satAt Tw τ.1 v.1).toList.getD a.val 1)) := by
      rw [pointAt, if_pos hs]
      exact mkG_val _ _ hU hG
    rw [hval, smul_diag_pow_trace]
    simp only [mul_inv_cancel_left₀ hz0]
    rw [sum_getD _ hcard]
    cases b
    · rfl
    · rw [if_pos rfl, conj_sum hnorm, ← hconj]
      rfl
  · rw [if_neg hs]
    have hb : b = false := by
      cases b
      · rfl
      · exact absurd (hbm rfl) hs
    subst hb
    have hfix : conjOf v.1 = v.1 := not_not.1 hs
    have hex := hshape hfix
    have hl : ∀ j, ‖hex.choose j‖ = 1 := by
      intro j
      apply hnorm
      refine (congrArg (hex.choose j ∈ ·) hex.choose_spec).mpr ?_
      exact Multiset.mem_add.2 (Or.inr (Multiset.mem_sum.2 ⟨j, Finset.mem_univ _, by simp⟩))
    have hval : (pointAt Tw n i τ.1 v).val.val = Matrix.diagonal (dfun hex.choose) := by
      rw [pointAt, if_neg hs, dif_pos hex]
      obtain ⟨hU, hG⟩ := diagonal_dfun_mem_grp ((places k).split v) hs hex.choose hl
      exact mkG_val _ _ hU hG
    rw [hval, Matrix.diagonal_pow, Matrix.trace_diagonal]
    simp only [Pi.pow_apply]
    rw [sum_dfun_pow, ← pair_sum]
    exact (congrArg (fun s : Multiset ℂ => (s.map (· ^ (m : ℕ))).sum) hex.choose_spec).symm

theorem term_eq (s φd u : ℂ) (q m : ℕ) (hq : 0 < q) (hm : 0 < m) :
    φd / (Real.sqrt ((m : ℝ) * (q : ℝ) ^ m) : ℂ) * ((q ^ m : ℕ) : ℂ) ^ (-u) * (s / (Real.sqrt (m : ℝ) : ℂ)) =
      s * φd / ((m : ℂ) * (q : ℂ) ^ ((m : ℂ) * (1 / 2 + u))) := by
  have hQ : (q : ℂ) ^ ((m : ℂ) * (1 / 2 + u)) = (Real.sqrt ((q : ℝ) ^ m) : ℂ) * ((q ^ m : ℕ) : ℂ) ^ u := by
    rw [Complex.natCast_cpow_natCast_mul, Complex.cpow_add _ _ (pow_ne_zero _ (Nat.cast_ne_zero.2 hq.ne')),
      Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast
    ring
  have hm' : (Real.sqrt (m : ℝ) : ℂ) * (Real.sqrt (m : ℝ) : ℂ) = (m : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast]
  rw [hQ, Real.sqrt_mul (by positivity), Complex.ofReal_mul, Complex.cpow_neg, ← hm']
  ring

end ArtinGaloisProofs.g1true

namespace ArtinGalois.PW
open DworkFamily.St ArtinGalois.FieldTowers ArtinGaloisProofs.g1true

theorem g1trueF_holds : G1trueF := by
  intro hM k k' L K _ _ _ _ hS T Tw n gc D hk hN hC
  have hWN : (worldOfWeightMass T Tw n gc D).N = Tw.N := hN.symm
  have hG : ∀ (i : Fam Tw) (τ : Mem Tw i), τ ∈ (worldOfWeightMass T Tw n gc D).good i →
      ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ContinuedTwistedLFunction T Tw τ.1 = G ∧
        (∀ u : ℂ, 1 < u.re → G u = ArtinGalois.TwistedNonvanishingTowers₂.TwistedPartialEulerProduct Tw.toTower T.Sig T.φd τ.1 u) ∧
        ∀ M : ℕ, 1 ≤ M → ∀ u : ℂ, -(M : ℝ) ≤ u.re →
          ‖G u‖ ≤ gc.CM M * (Tw.toTower.X i.1 * (1 + ‖u‖) ^ Tw.N) ^ (gc.C₀ * M) := by
    intro i τ hτ
    obtain ⟨G, hd, he, hb, -⟩ := hτ
    have hex : ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ u : ℂ, 1 < u.re → G u = ArtinGalois.TwistedNonvanishingTowers₂.TwistedPartialEulerProduct Tw.toTower T.Sig T.φd τ.1 u :=
      ⟨G, hd, he⟩
    refine ⟨G, hd, ?_, he, hb⟩
    have h1 : ContinuedTwistedLFunction T Tw τ.1 = hex.choose := funext fun u => by rw [ContinuedTwistedLFunction, dif_pos hex]
    rw [h1]
    refine AnalyticOnNhd.eq_of_eventuallyEq (z₀ := (2 : ℂ)) (fun z _ => hex.choose_spec.1.analyticAt z)
      (fun z _ => hd.analyticAt z) ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with u hu
    exact (hex.choose_spec.2 u hu).trans (he u hu).symm
  refine ⟨fun i τ hτ => ?_, fun i τ hτ u hu => ?_, fun M hM1 => ⟨gc.CM M, fun i τ hτ u hu => ?_⟩⟩
  · obtain ⟨G, hd, hL, -⟩ := hG i τ hτ
    show Differentiable ℂ (ContinuedTwistedLFunction T Tw τ.1)
    rw [hL]; exact hd
  · obtain ⟨G, -, hL, he, -⟩ := hG i τ hτ
    show ContinuedTwistedLFunction T Tw τ.1 u = _
    rw [hL, he u hu, ArtinGalois.TwistedNonvanishingTowers₂.TwistedPartialEulerProduct, tsum_pairs Tw]
    refine congrArg Complex.exp (tsum_congr fun p => ?_)
    have hm : 0 < ArtinGalois.AW.Places.deg p := p.1.2.2.pos
    by_cases hp : wOf p ∈ Tw.S
    · rw [dif_pos hp]
      have h0 : (worldOfWeightMass T Tw n gc D).φ p = 0 := if_pos ((wOf_mem_iff Tw p).2 hp)
      show 0 = (worldOfWeightMass T Tw n gc D).φ p * _ * _
      rw [h0, zero_mul, zero_mul]
    · rw [dif_neg hp, trace_eq_satake_power_sum hM hk T Tw n gc D hN i τ p hp]
      have hpl : ArtinGalois.AW.Places.pl p ∉ PlacesOfRealSubfield Tw := fun h => hp ((wOf_mem_iff Tw p).1 h)
      have hφ : ArtinGalois.AW.Places.sh (worldOfWeightMass T Tw n gc D).φ u p =
          (if wOf p ∈ T.Sig then 0 else T.φd (wOf p) (ArtinGalois.AW.Places.deg p) /
            (Real.sqrt ((ArtinGalois.AW.Places.deg p : ℝ) * (Ideal.absNorm (wOf p).asIdeal : ℝ) ^ ArtinGalois.AW.Places.deg p) : ℂ)) *
            ((Ideal.absNorm (wOf p).asIdeal ^ ArtinGalois.AW.Places.deg p : ℕ) : ℂ) ^ (-u) := by
        rw [← absNorm_wOf p]
        exact congrArg (· * _) (if_neg hpl)
      rw [hφ, Nat.sub_add_cancel hm]
      by_cases hSig : wOf p ∈ T.Sig
      · simp [hSig]
      · rw [if_neg hSig, if_neg hSig]
        have hq : 0 < Ideal.absNorm (wOf p).asIdeal :=
          Nat.pos_of_ne_zero fun e => (wOf p).ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
        refine Eq.trans ?_ (term_eq _ _ _ _ _ hq hm).symm
        have hc : ((ArtinGalois.AW.Places.deg p - 1 : ℕ) : ℂ) + 1 = (ArtinGalois.AW.Places.deg p : ℂ) := by
          exact_mod_cast Nat.sub_add_cancel hm
        simp only [hc, RamanujanSelberg.q, satAt, dif_pos hp, Complex.ofReal_natCast]
        rfl
  · obtain ⟨G, -, hL, -, hb⟩ := hG i τ hτ
    show ‖ContinuedTwistedLFunction T Tw τ.1 u‖ ≤ _
    rw [hL]
    have h := hb M hM1 u hu
    have hX : (worldOfWeightMass T Tw n gc D).X i = Tw.toTower.X i.1 := by
      show Tw.T i.1 ^ (worldOfWeightMass T Tw n gc D).N = Tw.T i.1 ^ Tw.N
      rw [hWN]
    rw [hX, hWN]
    show _ ≤ gc.CM M * (Tw.toTower.X i.1 * (1 + ‖u‖) ^ Tw.N) ^ ((T.d * Module.finrank ℚ k) * M)
    rw [← hC]
    exact h

end ArtinGalois.PW
