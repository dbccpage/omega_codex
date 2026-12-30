import Gln.ArtinConjecture.GaloisFields.LFunctions.FamilyEulerProduct.RootBounds
import Gln.ArtinConjecture.GaloisFields.Statements.ConditionalForms.Part04
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Topology
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.TensorFunctionalEquation
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGaloisProofs.g1true

section lseq
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K}

def LogEulerProductTerm (Tw : Tower2 k) (t : Tw.Dat) (g : RamanujanSelberg.Form k) (s : ℂ) (q : {w : RamanujanSelberg.Pl k // w ∉ Tw.S} × ℕ) : ℂ :=
  psm (t q.1) (q.2 + 1) * psm (ArtinGalois.PW.roots g q.1) (q.2 + 1) * (((LocalCorrespondence.lf q.1.1).q : ℂ) ^ (-s)) ^ (q.2 + 1) /
    ((q.2 : ℂ) + 1)

theorem partialL_term_eq_logEulerProductTerm (hM : ArtinGalois.PW.MemShape) (hk : BaseField k) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ)
    (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (hN : Tw.N = 2 * n + 1) (i : Fam Tw) (τ : Mem Tw i) (π : (base T).Form) (u : ℂ)
    (p : (places k).P) :
    ArtinGalois.AW.Places.sh ((ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).dat π) u p *
      ((ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).tracePowerAtPrime i p ((ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).ev i τ).2 / (Real.sqrt (ArtinGalois.AW.Places.deg p) : ℂ)) =
    if h : wOf p ∈ Tw.S then 0 else LogEulerProductTerm Tw τ.1 π.out.1 (1 / 2 + u) (⟨wOf p, h⟩, ArtinGalois.AW.Places.deg p - 1) := by
  have hm : 0 < ArtinGalois.AW.Places.deg p := p.1.2.2.pos
  by_cases hp : wOf p ∈ Tw.S
  · rw [dif_pos hp]
    have h0 : (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).dat π p = 0 := if_pos ((wOf_mem_iff Tw p).2 hp)
    simp only [ArtinGalois.AW.Places.sh, h0, zero_mul]
  · rw [dif_neg hp]
    have ht : (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).tracePowerAtPrime i p ((ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).ev i τ).2 =
        ((satAt Tw τ.1 (wOf p)).map (· ^ ArtinGalois.AW.Places.deg p)).sum :=
      trace_eq_satake_power_sum hM hk T Tw n gc ⟨fun _ _ _ => 0, fun _ _ => 0⟩ hN i τ p hp
    have hpl : ArtinGalois.AW.Places.pl p ∉ PlacesOfRealSubfield Tw := fun h => hp ((wOf_mem_iff Tw p).1 h)
    have hd : (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).dat π p = ArtinGalois.PW.normalizedPowerSumDatum π.out.1 p := if_neg hpl
    have hq : 0 < Ideal.absNorm (wOf p).asIdeal :=
      Nat.pos_of_ne_zero fun e => (wOf p).ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
    rw [ht]
    unfold ArtinGalois.AW.Places.sh
    have hnm : ((ArtinGalois.AW.Places.nm (B := (base T).toPlaces) p : ℕ) : ℂ) =
        ((Ideal.absNorm (wOf p).asIdeal ^ ArtinGalois.AW.Places.deg p : ℕ) : ℂ) := by
      exact_mod_cast absNorm_wOf p
    rw [hd, hnm]
    unfold ArtinGalois.PW.normalizedPowerSumDatum
    rw [term_eq _ _ _ _ _ hq hm]
    have hsat : satAt Tw τ.1 (wOf p) = τ.1 ⟨wOf p, hp⟩ := by unfold satAt; rw [dif_pos hp]
    have hc : ((ArtinGalois.AW.Places.deg p - 1 : ℕ) : ℂ) + 1 = (ArtinGalois.AW.Places.deg p : ℂ) := by
      exact_mod_cast Nat.sub_add_cancel hm
    unfold LogEulerProductTerm
    simp only [hc, Nat.sub_add_cancel hm, hsat]
    have hq0 : ((Ideal.absNorm (wOf p).asIdeal : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    rw [← Complex.cpow_nat_mul, show ((ArtinGalois.AW.Places.deg p : ℕ) : ℂ) * (-(1 / 2 + u)) =
      -((ArtinGalois.AW.Places.deg p : ℂ) * (1 / 2 + u)) by ring, Complex.cpow_neg]
    show _ = psm _ _ * psm _ _ * (((Ideal.absNorm (wOf p).asIdeal : ℕ) : ℂ) ^ _)⁻¹ / _
    simp only [psm]
    field_simp

theorem partialL_eq_exp_tsum_logEulerProductTerm (hM : ArtinGalois.PW.MemShape) (hk : BaseField k) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ)
    (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (hN : Tw.N = 2 * n + 1) (i : Fam Tw) (τ : Mem Tw i) (π : (base T).Form) (u : ℂ) :
    ArtinGalois.AsaiFamilyMasses.PartialRankinSelbergEulerProduct T Tw n gc i τ π u = Complex.exp (∑' q, LogEulerProductTerm Tw τ.1 π.out.1 (1 / 2 + u) q) := by
  unfold ArtinGalois.AsaiFamilyMasses.PartialRankinSelbergEulerProduct
  rw [tsum_pairs Tw]
  exact congrArg Complex.exp (tsum_congr fun p => partialL_term_eq_logEulerProductTerm hM hk T Tw n gc hN i τ π u p)
end lseq
section PartialLSummability
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K}

theorem norm_powerSum_le_card₂ {s : Multiset ℂ} (h : ∀ z ∈ s, ‖z‖ = 1) (m : ℕ) : ‖psm s m‖ ≤ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp [psm]
  | cons a s ih =>
    have ih' := ih fun z hz => h z (Multiset.mem_cons_of_mem hz)
    have ha : ‖a ^ m‖ = 1 := by rw [norm_pow, h a (Multiset.mem_cons_self a s), one_pow]
    simp only [psm, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one] at ih' ⊢
    calc ‖a ^ m + (Multiset.map (fun x => x ^ m) s).sum‖ ≤ ‖a ^ m‖ + ‖(Multiset.map (fun x => x ^ m) s).sum‖ :=
          norm_add_le _ _
      _ ≤ 1 + (Multiset.card s : ℝ) := by rw [ha]; linarith
      _ = (Multiset.card s : ℝ) + 1 := by ring

theorem summable_logEulerProductTerm (hP : ArtinGaloisProofs.TensorFunctionalEquation.FamilyFunctionalEquationHypotheses) (hA4 : ArtinGalois.PW.A4true) (hPl : ArtinGalois.PW.PlAx) (hk : BaseField k)
    (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (hN : Tw.N = 2 * n + 1) (i : Fam Tw)
    (τ : Mem Tw i) (π : (base T).Form) (u : ℂ) (hu : 1 / 2 < u.re) :
    Summable (LogEulerProductTerm Tw τ.1 π.out.1 (1 / 2 + u)) := by
  have hM : ArtinGalois.PW.MemShape := hP.2.2.2.2.2.2.2.2.2.1
  have ht := mem_floor Tw i τ
  set x : ℝ := (u.re - 1 / 2) / 2 with hx
  have hx0 : 0 < x := by rw [hx]; linarith
  obtain ⟨A₀, hA⟩ := hA4 k k' L K hS T hk
  obtain ⟨C, -, hC⟩ := hA (max A₀ ((base T).rank π)) (le_max_left _ _)
  have h4 := hC 0 Tw n gc ⟨fun _ _ _ => 0, fun _ _ => 0⟩
  have hR : (base T).rank π ≤ (⟨max A₀ ((base T).rank π), 0, C⟩ : ArtinGalois.AW.Consts).R := by
    simp only [ArtinGalois.AW.Consts.R]; omega
  have hsq : Summable fun p => ‖ArtinGalois.AW.Places.sh ((ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).dat π) (x : ℂ) p‖ ^ 2 :=
    h4.summ π hR x hx0
  have hnm : Summable fun p : (base T).P => ((ArtinGalois.AW.Places.nm p : ℕ) : ℝ) ^ (-(2 * (u.re - x))) :=
    ArtinGaloisProofs.a4b.summable_primePowerNorm_rpow_neg (hPl k) (by rw [hx]; linarith)
  set Tm : (base T).P → ℂ := fun p => ArtinGalois.AW.Places.sh ((ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).dat π) u p *
      ((ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).tracePowerAtPrime i p ((ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).ev i τ).2 / (Real.sqrt (ArtinGalois.AW.Places.deg p) : ℂ))
  have hb : ∀ p, ‖Tm p‖ ≤ (‖ArtinGalois.AW.Places.sh ((ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).dat π) (x : ℂ) p‖ ^ 2 +
      (Tw.N : ℝ) ^ 2 * ((ArtinGalois.AW.Places.nm p : ℕ) : ℝ) ^ (-(2 * (u.re - x)))) / 2 := by
    intro p
    have hnm0 : 0 < ArtinGalois.AW.Places.nm (B := (base T).toPlaces) p := by
      show 0 < ArtinGalois.AW.Places.nm (B := ArtinGalois.PW.places k) p
      rw [absNorm_wOf (k := k) p]
      exact pow_pos (Nat.pos_of_ne_zero fun e => (wOf p).ne_bot (Ideal.absNorm_eq_zero_iff.1 e)) _
    have hnmR : (0 : ℝ) < ((ArtinGalois.AW.Places.nm (B := (base T).toPlaces) p : ℕ) : ℝ) := by exact_mod_cast hnm0
    by_cases hp : wOf p ∈ Tw.S
    · have h0 : Tm p = 0 := by
        have := partialL_term_eq_logEulerProductTerm hM hk T Tw n gc hN i τ π u p
        rw [dif_pos hp] at this
        exact this
      rw [h0, norm_zero]
      positivity
    · set a := (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).dat π p
      have htr : ‖(ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).tracePowerAtPrime i p ((ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).ev i τ).2 /
          (Real.sqrt (ArtinGalois.AW.Places.deg p) : ℂ)‖ ≤ Tw.N := by
        have htr0 : (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).tracePowerAtPrime i p ((ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).ev i τ).2 =
            ((satAt Tw τ.1 (wOf p)).map (· ^ ArtinGalois.AW.Places.deg p)).sum :=
          trace_eq_satake_power_sum hM hk T Tw n gc ⟨fun _ _ _ => 0, fun _ _ => 0⟩ hN i τ p hp
        rw [htr0, norm_div]
        have hsq1 : (1 : ℝ) ≤ ‖(Real.sqrt (ArtinGalois.AW.Places.deg p) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
          have : (1 : ℝ) ≤ ArtinGalois.AW.Places.deg p := by exact_mod_cast p.1.2.2.pos
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ _ := Real.sqrt_le_sqrt this
        have hp1 := norm_powerSum_le_card₂ (hM k Tw n i.1 hk hN τ.1 ht (wOf p) hp).1 (ArtinGalois.AW.Places.deg p)
        rw [satAt_card Tw ht (wOf p) hp] at hp1
        calc _ ≤ ‖psm (satAt Tw τ.1 (wOf p)) (ArtinGalois.AW.Places.deg p)‖ / 1 :=
              div_le_div_of_nonneg_left (norm_nonneg _) one_pos hsq1
          _ ≤ Tw.N := by rw [div_one]; exact hp1
      have e1 : ‖ArtinGalois.AW.Places.sh ((ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).dat π) u p‖ =
          ‖ArtinGalois.AW.Places.sh ((ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).dat π) (x : ℂ) p‖ *
            ((ArtinGalois.AW.Places.nm p : ℕ) : ℝ) ^ (-(u.re - x)) := by
        unfold ArtinGalois.AW.Places.sh
        rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hnm0, Complex.norm_natCast_cpow_of_pos hnm0,
          mul_assoc, ← Real.rpow_add hnmR]
        congr 2
        simp only [Complex.neg_re, Complex.ofReal_re]
        ring
      calc ‖Tm p‖ ≤ ‖ArtinGalois.AW.Places.sh ((ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).dat π) (x : ℂ) p‖ *
            ((Tw.N : ℝ) * ((ArtinGalois.AW.Places.nm p : ℕ) : ℝ) ^ (-(u.re - x))) := by
            show ‖_ * _‖ ≤ _
            rw [norm_mul, e1, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right htr (Real.rpow_nonneg hnmR.le _)
        _ ≤ (‖ArtinGalois.AW.Places.sh ((ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).dat π) (x : ℂ) p‖ ^ 2 +
            ((Tw.N : ℝ) * ((ArtinGalois.AW.Places.nm p : ℕ) : ℝ) ^ (-(u.re - x))) ^ 2) / 2 := by
            nlinarith [sq_nonneg (‖ArtinGalois.AW.Places.sh ((ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).dat π) (x : ℂ) p‖ -
              (Tw.N : ℝ) * ((ArtinGalois.AW.Places.nm p : ℕ) : ℝ) ^ (-(u.re - x)))]
        _ = _ := by
            have e2 : (((ArtinGalois.AW.Places.nm p : ℕ) : ℝ) ^ (-(u.re - x))) ^ 2 =
                ((ArtinGalois.AW.Places.nm p : ℕ) : ℝ) ^ (-(2 * (u.re - x))) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hnmR.le]
              congr 1; push_cast; ring
            rw [mul_pow, e2]
  have hTm : Summable Tm := by
    refine Summable.of_norm_bounded (((hsq.add (hnm.mul_left ((Tw.N : ℝ) ^ 2))).div_const 2)) hb
  let G : RamanujanSelberg.Pl k × ℕ → ℂ := fun q => if h : q.1 ∈ Tw.S then 0 else LogEulerProductTerm Tw τ.1 π.out.1 (1 / 2 + u) (⟨q.1, h⟩, q.2)
  let e := Equiv.ofBijective _ (toPlaceNat_bij (k := k))
  have hG : Summable G := by
    refine e.summable_iff.1 ?_
    have e3 : (G ∘ ⇑e) = fun p => Tm p := funext fun p => (partialL_term_eq_logEulerProductTerm hM hk T Tw n gc hN i τ π u p).symm
    rw [e3]; exact hTm
  have hinj : Function.Injective fun q : {w : RamanujanSelberg.Pl k // w ∉ Tw.S} × ℕ => ((q.1 : RamanujanSelberg.Pl k), q.2) :=
    fun a b h => Prod.ext (Subtype.ext (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
  have := hG.comp_injective hinj
  have e4 : LogEulerProductTerm Tw τ.1 π.out.1 (1 / 2 + u) = G ∘ fun q : {w : RamanujanSelberg.Pl k // w ∉ Tw.S} × ℕ => ((q.1 : RamanujanSelberg.Pl k), q.2) :=
    funext fun q => by simp only [Function.comp_apply, G, dif_neg q.1.2]
  rw [e4]; exact this
end PartialLSummability

end ArtinGaloisProofs.TensorFunctionalEquation
