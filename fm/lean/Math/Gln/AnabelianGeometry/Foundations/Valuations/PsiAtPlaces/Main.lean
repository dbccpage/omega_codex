import Gln.AnabelianGeometry.Foundations.Valuations.PsiAtPlaces.ReducedImageModule
import Gln.AnabelianGeometry.Foundations.Valuations.PsiAtPlaces.FractionalIdealImage
import Gln.AnabelianGeometry.Foundations.Valuations.PsiAtPlaces.LocalOrbit
import Gln.AnabelianGeometry.Foundations.Valuations.PsiAtPlaces.OrderAtCusp

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open FrobeniusLevelData NilpotenceDefinitions PsiThetaBasic ThetaIterateLinear FrobeniusIteratesInSpan ThetaStableTorsionSubmodule WithZero

theorem theta_iterate_mem_image_add_prime_ideal : ThetaNilpotence.A8P := by
  intro X hX n0 x0 hG La S hC D hD a ha
  classical
  have hded := isDedekindDomain_integralClosure_adjoin₂ hX
  set R := X.q ^ n0 with hRdef
  set T := X.ThetaOperator₂ n0 x0 (x0 X.ist) with hT
  set ThB := ResidueTheta hX n0 x0 (x0 X.ist) with hThB
  set M1 := ReducedThetaImage X n0 x0 D La with hM1
  set b := X.red (T a) with hbdef
  obtain ⟨f, hf1, hqf⟩ := PAdicIdealPowers.q_eq hX
  have hp2 : 2 ≤ X.p := (PAdicIdealPowers.prime hX).two_le
  have hq2 : 2 ≤ X.q := by
    rw [hqf]
    calc 2 ≤ X.p := hp2
      _ = X.p ^ 1 := (pow_one _).symm
      _ ≤ X.p ^ f := Nat.pow_le_pow_right (by omega) hf1
  have hk1 := PAdicIdealPowers.one_le hX
  have hn0 : 1 ≤ n0 := by
    by_contra h
    have h0 : n0 = 0 := by omega
    have hd := hG.2.1
    rw [h0, pow_zero] at hd
    have h3 : X.q ^ X.κ ∣ 1 := dvd_trans (Dvd.intro_left _ rfl) hd
    have h4 := Nat.le_of_dvd one_pos h3
    have h5 : X.q ≤ X.q ^ X.κ := Nat.le_self_pow (by omega) _
    omega
  have hR2 : 2 ≤ R := le_trans hq2 (Nat.le_self_pow (by omega) _)
  set OOs : Set X.K := {x | x ∈ IntegralClosureAdjoin₂ X} with hOOs
  have h1 : (1 : X.K) ∈ OOs := (IntegralClosureAdjoin₂ X).one_mem
  have hOOm : ∀ x ∈ OOs, ∀ y ∈ OOs, x * y ∈ OOs := fun x hx y hy => (IntegralClosureAdjoin₂ X).mul_mem hx hy
  have hm0 : (0 : X.K) ∈ M1 := zero_mem_reducedThetaImage hX n0 x0 D
  have hmadd : ∀ z z' : X.K, z ∈ M1 → z' ∈ M1 → z + z' ∈ M1 := fun z z' hz hz' =>
    add_mem_reducedThetaImage hX n0 x0 D hz hz'
  have hmmul : ∀ r ∈ OOs, ∀ z ∈ M1, r * z ∈ M1 := fun r hr z hz =>
    mul_mem_reducedThetaImage hX n0 x0 D hC hG hr hz
  have hmTh : ∀ z ∈ M1, ThB z ∈ M1 := fun z hz => residueTheta_mem_reducedThetaImage hX n0 x0 D hC hz
  obtain ⟨j, hj⟩ := exists_pow_mul_mem_reducedThetaImage hX n0 x0 D hC hG ha
  have hSne : X.red S ≠ 0 := hC.2.2.2.2.1
  have hSOO : X.red S ∈ IntegralClosureAdjoin₂ X := by
    obtain ⟨s, hs, rfl⟩ := s_ex hC
    exact reduction_mem_integralClosureAdjoin hX hC (pow_mem' hC hs _)
  have hThm : ∀ a x : X.K, ThB (a ^ R * x) = a * ThB x := residueTheta_pow_mul hX n0 x0 _
  let I : ℕ → Ideal (IntegralClosureAdjoin₂ X) := fun J =>
    { carrier := {r | (r : X.K) * ThB^[J] b ∈ M1}
      add_mem' := fun {r r'} hr hr' => by
        show ((r + r' : IntegralClosureAdjoin₂ X) : X.K) * _ ∈ M1
        rw [Subalgebra.coe_add, add_mul]; exact hmadd _ _ hr hr'
      zero_mem' := by
        show ((0 : IntegralClosureAdjoin₂ X) : X.K) * _ ∈ M1
        rw [Subalgebra.coe_zero, zero_mul]; exact hm0
      smul_mem' := fun c {r} hr => by
        show ((c • r : IntegralClosureAdjoin₂ X) : X.K) * _ ∈ M1
        rw [smul_eq_mul, Subalgebra.coe_mul, mul_assoc]; exact hmmul _ c.2 _ hr }
  have hI : ∀ J (r : IntegralClosureAdjoin₂ X), r ∈ I J ↔ (r : X.K) * ThB^[J] b ∈ M1 := fun J r => Iff.rfl
  have hmono : Monotone I := by
    apply monotone_nat_of_le_succ
    intro J r hr
    rw [hI] at hr ⊢
    rw [Function.iterate_succ_apply', ← hThm]
    apply hmTh
    rw [show (r : X.K) ^ R * ThB^[J] b = (r : X.K) ^ (R - 1) * ((r : X.K) * ThB^[J] b) by
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]]
    exact hmmul _ (pow_mem r.2 _) _ hr
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian (IntegralClosureAdjoin₂ X) (IntegralClosureAdjoin₂ X)) ⟨I, hmono⟩
  have hI0 : (⟨X.red S, hSOO⟩ : IntegralClosureAdjoin₂ X) ^ j ∈ I 0 := by
    rw [hI, SubmonoidClass.coe_pow]; exact hj
  have htop : (1 : IntegralClosureAdjoin₂ X) ∈ I n := by
    by_contra hne
    have hne' : I n ≠ ⊤ := (Ideal.ne_top_iff_one _).2 hne
    obtain ⟨mx, hmx, hle⟩ := Ideal.exists_le_maximal _ hne'
    have hsm : (⟨X.red S, hSOO⟩ : IntegralClosureAdjoin₂ X) ∈ mx :=
      hmx.isPrime.mem_of_pow_mem j (hle (hmono (Nat.zero_le n) hI0))
    have hmb : mx ≠ ⊥ := fun h => hSne (by
      rw [h] at hsm
      exact congrArg Subtype.val ((Submodule.mem_bot _).1 hsm))
    obtain ⟨w, t, ht, hle1, hlt1, hloc, V, hVt, hVO, hVlt, hVeq⟩ := exists_valuation_of_isMaximal hX mx hmx hmb
    let yA : Algebra.adjoin X.k {X.red X.Dt.y} := ⟨X.red X.Dt.y, Algebra.subset_adjoin rfl⟩
    have hyV : X.red X.Dt.y ∈ V := hVO ⟨X.red X.Dt.y, isIntegral_algebraMap (x := yA)⟩
    have hcusp : X.Cusp V :=
      (hC.2.2.2.2.2.1 V hVt hyV).1 ((hVlt _).2 ((hlt1 ⟨_, hSOO⟩).2 hsm))
    have hgood := hG.2.2.2.2.1 V hcusp
    set g := X.red (∏ j, X.H j ^ (Function.update x0 X.ist (x0 X.ist)) j) with hgdef
    have hg0 : g ≠ 0 := red_prod_ne_zero x0
    set og := -(log (w g)) with hogdef
    have hg : w g = exp (-og) := by
      rw [hogdef, neg_neg]; exact (exp_log ((Valuation.ne_zero_iff w).2 hg0)).symm
    obtain ⟨o1, ho1⟩ := psi_image_uniformizerPowBall (add_pow_frobenius_exponent hX) (isPowerBasisOverPowers_reduction_coordinate hX) frobenius_exponent_pos w ht
    obtain ⟨O, hO1, hO2⟩ := theta_image_valuation_ball w ht frobenius_exponent_pos ho1 n0 hg
    have hO : ¬ ((R : ℤ) - 1 ∣ O) := by
      intro hdvd
      have h2 := hO2 (by rw [hRdef] at hdvd; push_cast at hdvd; exact hdvd)
      exact not_pow_sub_one_dvd_mul_order_at_cusp w ht x0 n0 hn0 (fun u => fun hu => hgood u ((hVeq _).2 hu)) og hg h2
    have hTh : ∀ N, ThB '' UniformizerPowBall w N = UniformizerPowBall w (CeilSubDiv R O N) := hO1
    have hloc' : ∀ x : X.K, w x ≤ 1 → ∃ a ∈ OOs, ∃ s ∈ OOs, w s = 1 ∧ x = a / s := by
      intro x hx
      obtain ⟨a, s, hs, he⟩ := hloc x hx
      exact ⟨a, a.2, s, s.2, le_antisymm (hle1 s) (not_lt.1 fun h => hs ((hlt1 s).1 h)), he⟩
    obtain ⟨J0, hJ0⟩ := exists_unit_mul_theta_iterate_mem w ht ThB R hR2 O hO hTh hThm OOs h1 hOOm hloc' M1 hm0 hmmul
      hmTh b ⟨X.red S ^ j, pow_ne_zero _ hSne, hj⟩
    obtain ⟨s, hs, hs1, hsM⟩ := hJ0 (max n J0) (le_max_right _ _)
    have hsI : (⟨s, hs⟩ : IntegralClosureAdjoin₂ X) ∈ I n := by
      have e : I n = I (max n J0) := hn (max n J0) (le_max_left _ _)
      rw [e, hI]; exact hsM
    have hlt := (hlt1 ⟨s, hs⟩).2 (hle hsI)
    have e1 : w ((⟨s, hs⟩ : IntegralClosureAdjoin₂ X) : X.K) = 1 := hs1
    rw [e1] at hlt
    exact lt_irrefl _ hlt
  have hfin : ThB^[n] b ∈ M1 := by
    have := (hI n 1).1 htop
    rwa [Subalgebra.coe_one, one_mul] at this
  obtain ⟨o, ho, hoe⟩ := hfin
  have hred : X.red (T^[n + 1] a) = X.red (X.ThetaOperator₂ n0 x0 0 o) := by
    rw [Function.iterate_succ_apply, reduction_theta_iterate_eq_residueTheta_iterate hX]; exact hoe
  have hmem : T^[n + 1] a - X.ThetaOperator₂ n0 x0 0 o ∈ X.pA := by
    rw [← X.ker_reduction_of_isFrobeniusLevelData hX, RingHom.mem_ker, map_sub, hred, sub_self]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hmem
  refine ⟨n + 1, X.ThetaOperator₂ n0 x0 0 o, c, Th_zero_mem_Om hX n0 x0 D La ho, ?_⟩
  have e2 : X.pk • c = T^[n + 1] a - X.ThetaOperator₂ n0 x0 0 o := by
    rw [Algebra.smul_def, mul_comm, hc]
  rw [e2]; abel

end Hzk
end G
end PadicSections
