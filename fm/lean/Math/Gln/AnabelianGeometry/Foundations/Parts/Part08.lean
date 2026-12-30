import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSpecialization.LeadingCoefficients

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem parts_lemma53 {Ω : Type} [Field Ω] (q a' s1 σ c G : Ω) (hq : q ≠ 0) (ha : a' ≠ 0)
    (hG : G ≠ 0) (hs : σ ≠ 0) (hσσ : σ * σ = 1) :
    q / a' * (s1 * σ * (a' * c) / (q / (G * σ))) = s1 * (c * G) := by
  have : q / a' * (s1 * σ * (a' * c) / (q / (G * σ))) = s1 * (c * G) * (σ * σ) := by
    field_simp
  rw [this, hσσ, mul_one]

theorem THEJ7cPfM_key : KeyFramesAndQuadraticFactor := by
  intro hGn hCr hLd hQb p K k Ω _ _ _ _ _ _ _ hp hU C hC Φ s u rd rp hOv hRj
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨T, Ψ, Φ₁, hT, hΦ₁t, hΨt, hΨD, hΦ₁D, hΦ₁lt, hΨlt⟩ :=
    exists_compatible_frames hGn hCr p K k Ω hp hU C hC Φ s u rd rp hOv hRj
  have hinj : ∀ x W : C.CurvePlace₂, rp W = rp x → C.vl W (T (rp x)) = C.vl x (T (rp x)) → W = x := by
    intro x W hW e
    have hTL := mem_functionsOver_of_mem_baseForm C (k0 K k Ω) (hT (rp x)).1
    exact (hCr p K k Ω hp hU C hC s u rd rp hOv hRj x (T (rp x)) hTL (hT _).2.1
      (hT _).2.2).1.2 W hW e
  have := Φ.strictTotalOrder
  let b : C.CurvePlace₂ → C.CurvePlace₂ → Ωˣ := fun x W =>
    Units.mk0 (QuadraticFactorPairValue C rp Φ.lt T x W) (quadraticFactorPairValue_ne C rp Φ.lt T hinj x W)
  have hb : ∀ V W, b V W = b W V := fun V W => Units.ext (quadraticFactorPairValue_symm C rp Φ.lt T V W)
  obtain ⟨Q, hQ, hQ1, hQr⟩ := exists_quadratic_of_symmetric_pair_values hQb b hb Φ.D₀
  refine ⟨Ψ, Φ₁, Q, hΨD, hΦ₁D, hQ, hQ1, ?_⟩
  intro dΨ Z h hZ hRr hh0
  obtain ⟨a, ha⟩ := hRj.2.2.2.2.1 h
  have hainj : Function.Injective (algebraMap Ω C.F) := (algebraMap Ω C.F).injective
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at ha
    exact hh0 ((Valuation.zero_iff _).1 ha)
  have haF : algebraMap Ω C.F a ≠ 0 := fun e => ha0 (hainj (by rw [e, map_zero]))
  have hval : u.valuation ((algebraMap Ω C.F a)⁻¹ * h) = 1 := by
    rw [map_mul, map_inv₀, ha, inv_mul_cancel₀]
    exact (Valuation.ne_zero_iff u.valuation).2 haF
  have hh₁u : (algebraMap Ω C.F a)⁻¹ * h ∈ u := (u.valuation_le_one_iff _).1 (le_of_eq hval)
  have hunit : IsUnit (⟨_, hh₁u⟩ : u) := (u.valuation_eq_one_iff _).2 hval
  have hIn : B.InL Z ((algebraMap Ω C.F a)⁻¹ * h) := by
    have := RiemannRochSpaceMembership₂.mem_riemannRochSpace_iff_inL₅.1 hRr.1
    intro V t ht
    rw [map_mul, map_inv₀, PadicSections.G.UniformizerValuationBounds.vc V ha0, inv_one, one_mul]
    exact this V t ht
  obtain ⟨hmemL, hcore⟩ := reduction_mem_lsp_mapDomain hCr hLd p K k Ω hp hU C hC s u rd rp hOv hRj T hT Ψ Φ₁
    hΦ₁t hΨt Z _ hh₁u hIn
  have hh''0 : rd ⟨_, hh₁u⟩ ≠ 0 := (hunit.map rd).ne_zero
  refine ⟨(Q Z : Ω) / a, div_ne_zero (Units.ne_zero _) ha0, rd ⟨_, hh₁u⟩, hh''0, hmemL,
    fun x => ?_⟩
  have hsg := sg_eq_sg_mapDomain_mul_neg_one_pow rp Φ Ψ Φ₁ hΨlt hΦ₁lt Z x
  have hbp := prod_fibre_difference_zpow_eq C rp Φ.lt T Z x
  have hZprod : ((Z.prod fun W n => b x W ^ n : Ωˣ) : Ω) =
      ∏ W ∈ Z.support, QuadraticFactorPairValue C rp Φ.lt T x W ^ Z W := by
    rw [Finsupp.prod, Units.coe_prod]
    apply Finset.prod_congr rfl
    intro W _
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0]
  have hprod_ne : ∏ W ∈ Z.support, QuadraticFactorPairValue C rp Φ.lt T x W ^ Z W ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun W _ => zpow_ne_zero _ (quadraticFactorPairValue_ne C rp Φ.lt T hinj x W))
  have hQx : (Q (Z - C.pnt x) : Ω) =
      (Q Z : Ω) / ∏ W ∈ Z.support, QuadraticFactorPairValue C rp Φ.lt T x W ^ Z W := by
    have e := congrArg Units.val (hQr Z x)
    rw [Units.val_mul, hZprod] at e
    rw [← e, mul_div_cancel_right₀ _ hprod_ne]
    rfl
  have hcf : C.cf x (Ψ.t x) (Z x) h = a * C.cf x (Ψ.t x) (Z x) ((algebraMap Ω C.F a)⁻¹ * h) := by
    have e : h = a • ((algebraMap Ω C.F a)⁻¹ * h) + (0 : Ω) • ((algebraMap Ω C.F a)⁻¹ * h) := by
      rw [zero_smul, add_zero, Algebra.smul_def, ← mul_assoc, mul_inv_cancel₀ haF, one_mul]
    conv_lhs => rw [e]
    rw [laurentCoeff_smul_add_smul p K k Ω hp hU C hC (Ψ.ht x)]
    ring
  have hfil : ∏ W ∈ Z.support, (if rp W = rp x ∧ W ≠ x then
        C.vl x (T (rp x)) - C.vl W (T (rp x)) else 1) ^ Z W =
      ∏ W ∈ (Z.support.filter (fun W => rp W = rp x)).erase x,
        (C.vl x (T (rp x)) - C.vl W (T (rp x))) ^ Z W := by
    have e1 : ∀ W ∈ Z.support, (if rp W = rp x ∧ W ≠ x then
        C.vl x (T (rp x)) - C.vl W (T (rp x)) else 1) ^ Z W =
        if rp W = rp x ∧ W ≠ x then (C.vl x (T (rp x)) - C.vl W (T (rp x))) ^ Z W else 1 :=
      fun W _ => by split_ifs <;> simp
    rw [Finset.prod_congr rfl e1, ← Finset.prod_filter]
    congr 1
    ext W
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  have hG0 : ∏ W ∈ (Z.support.filter (fun W => rp W = rp x)).erase x,
      (C.vl x (T (rp x)) - C.vl W (T (rp x))) ^ Z W ≠ 0 := by
    rw [← hfil]
    refine Finset.prod_ne_zero_iff.2 (fun W hW => zpow_ne_zero _ ?_)
    split_ifs with hc
    · intro e; exact hc.2 (hinj x W hc.1 (sub_eq_zero.1 e).symm)
    · exact one_ne_zero
  have hσ0 : (-1 : Ω) ^ (∑ W ∈ Z.support with (rp W = rp x ∧ Φ.lt W x), Z W) ≠ 0 :=
    zpow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
  have hσσ : (-1 : Ω) ^ (∑ W ∈ Z.support with (rp W = rp x ∧ Φ.lt W x), Z W) *
      (-1 : Ω) ^ (∑ W ∈ Z.support with (rp W = rp x ∧ Φ.lt W x), Z W) = 1 := by
    rw [← zpow_add₀ (neg_ne_zero.2 one_ne_zero), ← two_mul, zpow_mul]
    norm_num
  have heq : (Q Z : Ω) / a * (dΨ (Z - C.pnt x) / (Q (Z - C.pnt x) : Ω)) =
      Cv.sg Φ₁ (Finsupp.mapDomain rp Z) (rp x) *
        (C.cf x (Ψ.t x) (Z x) ((algebraMap Ω C.F a)⁻¹ * h) *
          ∏ W ∈ (Z.support.filter (fun W => rp W = rp x)).erase x,
            (C.vl x (T (rp x)) - C.vl W (T (rp x))) ^ Z W) := by
    rw [hRr.2 x, hcf, hQx, hsg, hbp, hfil]
    exact parts_lemma53 _ _ _ _ _ _ (Units.ne_zero _) ha0 hG0 hσ0 hσσ
  rw [heq]
  have hs1 : s.SpecializesTo₂ (Cv.sg Φ₁ (Finsupp.mapDomain rp Z) (rp x))
      (Cv.sg Φ₁ (Finsupp.mapDomain rp Z) (rp x)) := by
    unfold Cv.sg; exact to_sign s _
  exact specializesTo_mul₃ s hs1 (hcore x)

end PadicSections.G.ThetaVarieties
