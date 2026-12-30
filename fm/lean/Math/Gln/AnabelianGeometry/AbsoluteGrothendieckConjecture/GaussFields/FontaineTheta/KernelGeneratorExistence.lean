import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.FontaineTheta.KernelGenerator

namespace AbsoluteGrothendieck.GaussFields.H1

open WittVector Ideal

noncomputable section

variable (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (span {(p : R)}) R]

theorem wittVector_mem_nonZeroDivisors_of_coeff_zero (ξ : WittVector p (PreTilt R p)) (h0 : ξ.coeff 0 ∈ nonZeroDivisors (PreTilt R p)) :
    ξ ∈ nonZeroDivisors (WittVector p (PreTilt R p)) := by
  have key : ∀ n (a : WittVector p (PreTilt R p)), a * ξ = 0 →
      a ∈ Ideal.span {(p : WittVector p (PreTilt R p)) ^ n} := by
    intro n
    induction n with
    | zero => intro a _; simp
    | succ n ih =>
      intro a ha
      have hc : a.coeff 0 = 0 := by
        have : a.coeff 0 * ξ.coeff 0 = 0 := by
          rw [← constantCoeff_apply, ← constantCoeff_apply, ← map_mul, ha, map_zero]
        exact (mem_nonZeroDivisors_iff.mp h0).2 _ this
      rw [← mem_span_p_iff_coeff_zero_eq_zero] at hc
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hc
      have hb : b * ξ = 0 := by
        apply eq_zero_of_p_mul_eq_zero
        rw [← ha]; ring
      obtain ⟨c, hc'⟩ := Ideal.mem_span_singleton'.mp (ih b hb)
      refine Ideal.mem_span_singleton'.mpr ⟨c, ?_⟩
      rw [← hc', pow_succ]; ring
  have hz : ∀ a : WittVector p (PreTilt R p), a * ξ = 0 → a = 0 := by
    intro a ha
    ext m
    have := (mem_span_p_pow_iff_le_coeff_eq_zero a (m + 1)).mp (key (m + 1) a ha) m
      (Nat.lt_succ_self m)
    simpa using this
  exact mem_nonZeroDivisors_iff.mpr ⟨fun a ha => hz a (by rw [mul_comm]; exact ha), hz⟩

theorem af1_XiSquare_thm : af1_XiSquare R p := by
  intro ξ hT hF hξ h0
  have hker := af1_KerTheta_thm R p ξ hT hξ
  have hnzd := wittVector_mem_nonZeroDivisors_of_coeff_zero R p ξ h0
  have hsurj := surjective_fontaineTheta (R := R) (p := p) hF
  have hkill : ∀ a ∈ Ideal.span {ξ ^ 2}, fontaineTheta R p a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, map_pow, hξ.1]; ring
  let θ₂ := Ideal.Quotient.lift (Ideal.span {ξ ^ 2}) (fontaineTheta R p) hkill
  have hθ₂ : ∀ a, θ₂ (Ideal.Quotient.mk _ a) = fontaineTheta R p a := fun a =>
    Ideal.Quotient.lift_mk _ _ _
  have hmemker : ∀ a, fontaineTheta R p a = 0 ↔ a ∈ Ideal.span {ξ} := by
    intro a; rw [← hker, RingHom.mem_ker]
  refine ⟨hnzd, θ₂, hθ₂, ?_, ?_⟩
  · apply le_antisymm
    · intro q hq
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [RingHom.mem_ker, hθ₂, hmemker] at hq
      exact Ideal.mem_map_of_mem _ hq
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap, RingHom.mem_ker, hθ₂]
      exact (hmemker a).mpr ha
  ·
    have hK : ∀ a b, fontaineTheta R p a = fontaineTheta R p b →
        (Ideal.Quotient.mk (Ideal.span {ξ ^ 2}) (ξ * a)) =
          Ideal.Quotient.mk (Ideal.span {ξ ^ 2}) (ξ * b) := by
      intro a b hab
      have : a - b ∈ Ideal.span {ξ} := (hmemker _).mp (by rw [map_sub, hab, sub_self])
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp this
      rw [Ideal.Quotient.eq]
      exact Ideal.mem_span_singleton'.mpr ⟨c, by rw [← mul_sub, ← hc]; ring⟩
    have hin : ∀ a, Ideal.Quotient.mk (Ideal.span {ξ ^ 2}) (ξ * a) ∈ RingHom.ker θ₂ := by
      intro a
      rw [RingHom.mem_ker, hθ₂, map_mul, hξ.1, zero_mul]
    let s := Function.surjInv hsurj
    have hs : ∀ r, fontaineTheta R p (s r) = r := Function.surjInv_eq hsurj
    let f : R → RingHom.ker θ₂ := fun r => ⟨_, hin (s r)⟩
    have hf : ∀ a, f (fontaineTheta R p a) = ⟨_, hin a⟩ := by
      intro a
      apply Subtype.ext
      exact hK _ _ (hs _)
    let F : R →+ RingHom.ker θ₂ :=
      { toFun := f
        map_zero' := by
          apply Subtype.ext
          show Ideal.Quotient.mk _ (ξ * s 0) = 0
          rw [hK (s 0) 0 (by rw [hs, map_zero]), mul_zero, map_zero]
        map_add' := by
          intro r r'
          apply Subtype.ext
          show Ideal.Quotient.mk _ (ξ * s (r + r')) =
            Ideal.Quotient.mk _ (ξ * s r) + Ideal.Quotient.mk _ (ξ * s r')
          rw [← map_add, ← mul_add]
          exact hK _ _ (by rw [hs, map_add, hs, hs]) }
    have hinj : Function.Injective F := by
      rw [injective_iff_map_eq_zero]
      intro r hr
      have h1 : Ideal.Quotient.mk (Ideal.span {ξ ^ 2}) (ξ * s r) = 0 := congrArg Subtype.val hr
      rw [Ideal.Quotient.eq_zero_iff_mem] at h1
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h1
      have h2 : (s r - c * ξ) * ξ = 0 := by linear_combination (-1 : WittVector p (PreTilt R p)) * hc
      have h3 : s r = c * ξ := sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hnzd).2 _ h2)
      rw [← hs r, h3, map_mul, hξ.1, mul_zero]
    have hsur : Function.Surjective F := by
      rintro ⟨q, hq⟩
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [RingHom.mem_ker, hθ₂, hmemker] at hq
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hq
      refine ⟨fontaineTheta R p c, ?_⟩
      show f (fontaineTheta R p c) = _
      rw [hf]
      apply Subtype.ext
      show Ideal.Quotient.mk _ (ξ * c) = Ideal.Quotient.mk _ (c * ξ)
      rw [mul_comm]
    let E := Equiv.ofBijective F ⟨hinj, hsur⟩
    refine ⟨{ E with map_add' := F.map_add }, fun a => ?_⟩
    exact congrArg Subtype.val (hf a)

theorem af1_isUnit_of_coeff_zero (x : PreTilt R p) (hx : IsUnit (PreTilt.coeff 0 x)) :
    IsUnit x := by
  have hu : ∀ n, IsUnit (PreTilt.coeff n x) := by
    intro n
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [← PreTilt.coeff_pow_p x n] at ih
      exact (isUnit_pow_iff (Fact.out : p.Prime).ne_zero).mp ih
  let y : PreTilt R p := (⟨fun n => Ring.inverse (PreTilt.coeff n x), fun n => by
    rw [Ring.inverse_pow, PreTilt.coeff_pow_p]⟩ : Perfection (ModP R p) p)
  have hy : ∀ n, PreTilt.coeff n y = Ring.inverse (PreTilt.coeff n x) := fun n => rfl
  refine isUnit_iff_exists_inv.mpr ⟨y, ?_⟩
  apply Perfection.ext
  intro n
  have : PreTilt.coeff n (x * y) = PreTilt.coeff n 1 := by
    rw [map_mul, map_one, hy]
    exact Ring.mul_inverse_cancel _ (hu n)
  exact this

theorem af1_KerGenExists_thm : af1_KerGenExists R p := by
  intro ϖ u hF hϖ hgen
  obtain ⟨v, hv⟩ := surjective_fontaineTheta (R := R) (p := p) hF ((u⁻¹ : Rˣ) : R)
  have hv0 : IsUnit (v.coeff 0) := by
    apply af1_isUnit_of_coeff_zero
    rw [← mk_fontaineTheta, hv]
    exact (Units.isUnit _).map _
  refine ⟨v, hv, hv0, ?_, ?_⟩
  · rw [map_sub, map_mul, map_natCast, fontaineTheta_teichmuller, hϖ, hv, mul_assoc,
      Units.mul_inv, mul_one, sub_self]
  · intro x hx
    obtain ⟨y, rfl⟩ := hgen x hx
    obtain ⟨w, hw⟩ := hv0.exists_right_inv
    have hc : ((p : WittVector p (PreTilt R p)) - teichmuller p ϖ * v).coeff 0 =
        -(ϖ * v.coeff 0) := by
      rw [← constantCoeff_apply, map_sub, map_mul, constantCoeff_apply, constantCoeff_apply,
        constantCoeff_apply, coeff_p_zero, teichmuller_coeff_zero, zero_sub]
    refine ⟨-(w * y), ?_⟩
    rw [hc]
    linear_combination (-(ϖ * y)) * hw

theorem af1_Teich_thm : af1_Teich R p := by
  refine ⟨fun ε hε h => hε ?_, fun ε hε => ?_, fun x => fontaineTheta_teichmuller x⟩
  · have := congrArg (fun w : WittVector p (PreTilt R p) => w.coeff 0) (sub_eq_zero.mp h)
    simpa [teichmuller_coeff_zero] using this
  · rw [map_sub, fontaineTheta_teichmuller, hε, map_one, sub_self]

end

end AbsoluteGrothendieck.GaussFields.H1
