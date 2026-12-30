import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.FontaineTheta.KernelGeneratorExistence

namespace AbsoluteGrothendieck.GaussFields.H1

open WittVector Ideal

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem af1_untilt_natural {R S : Type*} [CommRing R] [CommRing S] [Fact ¬IsUnit (p : R)]
    [Fact ¬IsUnit (p : S)] [IsAdicComplete (span {(p : R)}) R]
    [IsAdicComplete (span {(p : S)}) S] (f : R →+* S) (y : PreTilt R p) :
    (af1_tiltMap p f y).untilt = f y.untilt := by
  show Perfection.teichmuller p (span {(p : S)}) (af1_tiltMap p f y) = _
  apply Perfection.teichmuller_spec
  intro n
  obtain ⟨z₀, hz₀⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n y)
  refine ⟨f z₀, ?_, ?_⟩
  · show Ideal.Quotient.mk _ (f z₀) = PreTilt.coeff n (af1_tiltMap p f y)
    show _ = af1_modPMap p f (PreTilt.coeff n y)
    rw [← hz₀]
    rfl
  · have h := Perfection.teichmuller_sModEq (p := p) (I := span {(p : R)}) (x := y) (n := n)
      (y := z₀) hz₀
    have h' : y.untilt - z₀ ^ p ^ n ∈ span {(p : R)} ^ (n + 1) := by
      have := SModEq.sub_mem.mp h
      exact this
    rw [SModEq.sub_mem]
    have hm : f (y.untilt - z₀ ^ p ^ n) ∈ span {(p : S)} ^ (n + 1) := by
      have := Ideal.mem_map_of_mem f h'
      rwa [Ideal.map_pow, Ideal.map_span, Set.image_singleton, map_natCast] at this
    have : f z₀ ^ p ^ n - f y.untilt = -f (y.untilt - z₀ ^ p ^ n) := by
      rw [map_sub, map_pow]; ring
    rw [this]
    exact neg_mem hm

theorem af1_ThetaNatural_thm : af1_ThetaNatural p := by
  intro R S _ _ _ _ _ _ f
  ext x
  have key : ∀ n : ℕ, (Ideal.Quotient.mk (span {(p : S)} ^ (n + 1))).comp
      ((fontaineTheta S p).comp (WittVector.map (af1_tiltMap p f))) =
      (Ideal.Quotient.mk (span {(p : S)} ^ (n + 1))).comp (f.comp (fontaineTheta R p)) := by
    intro n
    apply eq_of_apply_teichmuller_eq
    · refine ⟨n + 1, ?_⟩
      rw [← map_natCast (Ideal.Quotient.mk (span {(p : S)} ^ (n + 1))), ← map_pow,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _
    · intro y
      simp only [RingHom.coe_comp, Function.comp_apply, map_teichmuller,
        fontaineTheta_teichmuller, af1_untilt_natural]
  refine sub_eq_zero.mp (IsHausdorff.haus (I := span {(p : S)}) inferInstance _ fun n => ?_)
  rw [SModEq.sub_mem, sub_zero]
  simp only [smul_eq_mul, Ideal.mul_top]
  cases n with
  | zero => simp
  | succ n =>
    rw [← Ideal.Quotient.eq]
    exact RingHom.congr_fun (key n) x

end

end AbsoluteGrothendieck.GaussFields.H1
