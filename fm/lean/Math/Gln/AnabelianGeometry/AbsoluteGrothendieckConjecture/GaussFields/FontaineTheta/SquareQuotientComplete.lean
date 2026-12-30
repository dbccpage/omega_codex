import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.FontaineTheta.SquareQuotientStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.FontaineTheta.Period

namespace AbsoluteGrothendieck.GaussFields.H1

open WittVector Ideal

noncomputable section

theorem af1_A2Functorial_thm (p : ℕ) [Fact p.Prime] : af1_A2Functorial p := by
  intro R S _ _ _ _ _ _ f ξR ξS hT hξS hξR
  have hker := af1_KerTheta_thm S p ξS hT hξS
  have hmap : WittVector.map (af1_tiltMap p f) ξR ∈ span {ξS} := by
    rw [← hker, RingHom.mem_ker]
    have := RingHom.congr_fun (af1_ThetaNatural_thm p R S f) ξR
    simp only [RingHom.coe_comp, Function.comp_apply] at this
    rw [this, hξR, map_zero]
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hmap
  refine ⟨Ideal.Quotient.lift (span {ξR ^ 2})
    ((Ideal.Quotient.mk (span {ξS ^ 2})).comp (WittVector.map (af1_tiltMap p f))) ?_, fun a => ?_⟩
  · intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow, ← hd]
    exact Ideal.mem_span_singleton'.mpr ⟨WittVector.map (af1_tiltMap p f) c * d ^ 2, by ring⟩
  · rw [Ideal.Quotient.lift_mk, RingHom.comp_apply]

variable (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (span {(p : R)}) R]

theorem af1_noPTorsion_pow (hT : af1_NoPTorsion R p) (n : ℕ) (r : R) (h : (p : R) ^ n * r = 0) :
    r = 0 := by
  induction n generalizing r with
  | zero => simpa using h
  | succ n ih =>
    apply ih
    apply hT
    rw [← mul_assoc, ← pow_succ']
    exact h

theorem af1_mem_pow_of_forall {r : R} (h : ∀ n, ∃ y, r = (p : R) ^ n * y) : r = 0 := by
  refine IsHausdorff.haus (I := span {(p : R)}) inferInstance r fun n => ?_
  simp only [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, sub_zero, Ideal.span_singleton_pow]
  obtain ⟨y, hy⟩ := h n
  exact Ideal.mem_span_singleton'.mpr ⟨y, by rw [hy, mul_comm]⟩

theorem af1_A2Complete_thm : af1_A2Complete R p := by
  intro ξ hT hξ h0
  have hker := af1_KerTheta_thm R p ξ hT hξ
  have hnzd := wittVector_mem_nonZeroDivisors_of_coeff_zero R p ξ h0
  have hmem : ∀ a, fontaineTheta R p a = 0 → ∃ b, a = b * ξ := by
    intro a ha
    have : a ∈ span {ξ} := by rw [← hker, RingHom.mem_ker]; exact ha
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp this
    exact ⟨b, hb.symm⟩
  have hpA : (p : WittVector p (PreTilt R p) ⧸ span {ξ ^ 2}) =
      Ideal.Quotient.mk _ (p : WittVector p (PreTilt R p)) := (map_natCast _ p).symm
  have hsep : ∀ a : WittVector p (PreTilt R p), (∀ n, ∃ y c : WittVector p (PreTilt R p), a - (p : WittVector p (PreTilt R p)) ^ n * y = c * ξ ^ 2) → a ∈ span {ξ ^ 2} := by
    intro a ha
    have hθa : fontaineTheta R p a = 0 := by
      apply af1_mem_pow_of_forall R p
      intro n
      obtain ⟨y, c, hyc⟩ := ha n
      refine ⟨fontaineTheta R p y, ?_⟩
      have := congrArg (fontaineTheta R p) hyc
      rw [map_sub, map_mul, map_mul, map_pow, map_pow, map_natCast, hξ.1] at this
      linear_combination this
    obtain ⟨b, rfl⟩ := hmem a hθa
    have hθb : fontaineTheta R p b = 0 := by
      apply af1_mem_pow_of_forall R p
      intro n
      obtain ⟨y, c, hyc⟩ := ha n
      have hθy : fontaineTheta R p y = 0 := by
        apply af1_noPTorsion_pow R p hT n
        have := congrArg (fontaineTheta R p) hyc
        rw [map_sub, map_mul, map_mul, map_mul, map_pow, map_pow, map_natCast, hξ.1] at this
        linear_combination -this
      obtain ⟨d, rfl⟩ := hmem y hθy
      have h2 : (b - (p : WittVector p (PreTilt R p)) ^ n * d - c * ξ) * ξ = 0 := by linear_combination hyc
      have h3 : b = (p : WittVector p (PreTilt R p)) ^ n * d + c * ξ :=
        by linear_combination (mem_nonZeroDivisors_iff.mp hnzd).2 _ h2
      refine ⟨fontaineTheta R p d, ?_⟩
      rw [h3, map_add, map_mul, map_mul, map_pow, map_natCast, hξ.1, mul_zero, add_zero]
    obtain ⟨e, rfl⟩ := hmem b hθb
    exact Ideal.mem_span_singleton'.mpr ⟨e, by ring⟩
  refine ⟨?_, { haus' := ?_, prec' := ?_ }⟩
  · intro q hq
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [hpA, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hq
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hq
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have hθa : fontaineTheta R p a = 0 := by
      apply hT
      have := congrArg (fontaineTheta R p) hc
      rw [map_mul, map_mul, map_pow, map_natCast, hξ.1] at this
      linear_combination -this
    obtain ⟨b, rfl⟩ := hmem a hθa
    have h2 : ((p : WittVector p (PreTilt R p)) * b - c * ξ) * ξ = 0 := by linear_combination -hc
    have h3 := (mem_nonZeroDivisors_iff.mp hnzd).2 _ h2
    have hθb : fontaineTheta R p b = 0 := by
      apply hT
      have := congrArg (fontaineTheta R p) h3
      rw [map_sub, map_mul, map_mul, map_natCast, hξ.1, mul_zero, sub_zero, map_zero] at this
      exact this
    obtain ⟨e, rfl⟩ := hmem b hθb
    exact Ideal.mem_span_singleton'.mpr ⟨e, by ring⟩
  · intro q hq
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Ideal.Quotient.eq_zero_iff_mem]
    apply hsep
    intro n
    have hn := hq n
    simp only [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, sub_zero, Ideal.span_singleton_pow] at hn
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hn
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [hpA, ← map_pow, ← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hz
    obtain ⟨c, hc⟩ := hz
    exact ⟨y, -c, by linear_combination hc⟩
  · intro f hf
    have step : ∀ (n : ℕ) (x : WittVector p (PreTilt R p)), Ideal.Quotient.mk (span {ξ ^ 2}) x = f n →
        ∃ w : WittVector p (PreTilt R p), Ideal.Quotient.mk (span {ξ ^ 2}) (x + (p : WittVector p (PreTilt R p)) ^ n * w) = f (n + 1) := by
      intro n x hx
      have h1 := hf (Nat.le_succ n)
      simp only [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, Ideal.span_singleton_pow] at h1
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp h1
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
      refine ⟨-w, ?_⟩
      rw [map_add, map_mul, map_pow, map_neg, ← hpA, hx]
      linear_combination -hz
    choose! Wn hWn using step
    obtain ⟨x0, hx0⟩ := Ideal.Quotient.mk_surjective (f 0)
    let g : ℕ → WittVector p (PreTilt R p) := fun n => Nat.rec (motive := fun _ => WittVector p (PreTilt R p)) x0
      (fun n x => x + (p : WittVector p (PreTilt R p)) ^ n * Wn n x) n
    have hg0 : g 0 = x0 := rfl
    have hgs : ∀ n, g (n + 1) = g n + (p : WittVector p (PreTilt R p)) ^ n * Wn n (g n) := fun n => rfl
    have hgf : ∀ n, Ideal.Quotient.mk (span {ξ ^ 2}) (g n) = f n := by
      intro n
      induction n with
      | zero => rw [hg0, hx0]
      | succ n ih => rw [hgs]; exact hWn n (g n) ih
    have hgc : ∀ {m n : ℕ}, m ≤ n → g m ≡ g n
        [SMOD ((span {(p : WittVector p (PreTilt R p))}) ^ m • (⊤ : Submodule (WittVector p (PreTilt R p)) (WittVector p (PreTilt R p))))] := by
      intro m n hmn
      simp only [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, Ideal.span_singleton_pow]
      induction n, hmn using Nat.le_induction with
      | base => simp
      | succ n hmn ih =>
        rw [hgs, show g m - (g n + (p : WittVector p (PreTilt R p)) ^ n * Wn n (g n)) =
          (g m - g n) - (p : WittVector p (PreTilt R p)) ^ n * Wn n (g n) by ring]
        refine Ideal.sub_mem _ ih ?_
        rw [Ideal.mem_span_singleton]
        exact Dvd.dvd.mul_right (pow_dvd_pow _ hmn) _
    obtain ⟨L, hL⟩ := IsPrecomplete.prec inferInstance hgc
    refine ⟨Ideal.Quotient.mk _ L, fun n => ?_⟩
    have h1 := hL n
    simp only [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, Ideal.span_singleton_pow] at h1 ⊢
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp h1
    refine Ideal.mem_span_singleton'.mpr ⟨Ideal.Quotient.mk _ z, ?_⟩
    rw [← hgf n, hpA, ← map_pow, ← map_mul, ← map_sub, hz]

end

end AbsoluteGrothendieck.GaussFields.H1
