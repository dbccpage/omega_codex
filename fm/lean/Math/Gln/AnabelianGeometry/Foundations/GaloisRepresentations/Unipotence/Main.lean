import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Unipotence.Defs
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Unipotence.MatrixIdentities
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Unipotence.InertiaFrobenius

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open FunctionFieldLFunctionRoots Matrix

theorem trace_inertia_mul_frobenius_pow (hT : TameInertiaRelation) (hU : UnipotentOfConjPow) {l p : ℕ} [Fact l.Prime] (hp : p.Prime)
    (hlp : l ≠ p) {ka K : Type} [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (hF : B.IsFunField ka K) {E : Type} [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
    [TopologicalSpace E] [IsModuleTopology ℚ_[l] E] [CharZero E]
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E)
    (hc : ∀ i j, Continuous fun g => (W g : Matrix (Fin 2) (Fin 2) E) i j)
    (hl3 : ∀ g i j, InPowMulIntegralClosure l 3 ((W g : Matrix (Fin 2) (Fin 2) E) i j - (1 : Matrix (Fin 2) (Fin 2) E) i j))
    (hdet : ∀ g, det (W g : Matrix (Fin 2) (Fin 2) E) = 1)
    (x : B.HPlace ka K) (w : ValuationSubring (HE.Cl K)) (hw : HE.below w = x.1)
    (F : HE.GK K) (hFr : HE.FrobAt F w) (i0 : HE.GK K) (hi0 : HE.InertAt i0 w) (hW0 : W i0 ≠ 1) :
    ∃ δ : E, (qw w : E) * δ ^ 2 = 1 ∧ ∀ i, HE.InertAt i w → ∀ m : ℕ,
      trace (W (i * F ^ m) : Matrix (Fin 2) (Fin 2) E) = δ ^ m + δ⁻¹ ^ m := by
  have hq2 : 2 ≤ qw w := two_le_card_residueField_of_frobAt hFr
  have hN : ∀ i, HE.InertAt i w →
      ((W i : Matrix (Fin 2) (Fin 2) E) - 1) ^ 2 = 0 ∧
      (W F : Matrix (Fin 2) (Fin 2) E) * ((W i : Matrix (Fin 2) (Fin 2) E) - 1) =
        (qw w : E) • (((W i : Matrix (Fin 2) (Fin 2) E) - 1) * (W F : Matrix (Fin 2) (Fin 2) E)) := by
    intro i hi
    have ht := hT l p hp hlp ka K hF E W hc hl3 x w hw F hFr i hi
    rw [map_mul, map_mul, map_inv] at ht
    have hun := hU l E (qw w) hq2 (W i) (W F) (hdet i) (hl3 i) ht
    refine ⟨hun, ?_⟩
    set A : Matrix (Fin 2) (Fin 2) E := (W i : Matrix (Fin 2) (Fin 2) E) with hA
    set Bm : Matrix (Fin 2) (Fin 2) E := (W F : Matrix (Fin 2) (Fin 2) E) with hB
    have hm : Bm * A * ((W F)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) E) = A ^ qw w := by
      have := congrArg Units.val ht
      simpa [Units.val_mul, Units.val_pow_eq_pow_val] using this
    have hBA : Bm * A = A ^ qw w * Bm := by
      calc Bm * A = Bm * A * (((W F)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) E) * Bm) := by
            rw [hB, Units.inv_mul, mul_one]
        _ = Bm * A * ((W F)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) E) * Bm := by
            simp only [mul_assoc]
        _ = A ^ qw w * Bm := by rw [hm]
    have hA1 : A = 1 + (A - 1) := by abel
    rw [hA1, one_add_pow_of_sq_eq_zero (A - 1) hun, mul_add, add_mul, mul_one, one_mul,
      smul_mul_assoc] at hBA
    exact add_left_cancel hBA
  have hN0 : (W i0 : Matrix (Fin 2) (Fin 2) E) - 1 ≠ 0 := by
    intro h
    apply hW0
    ext1
    rw [sub_eq_zero] at h
    simpa using h
  obtain ⟨δ, hqδ, htr⟩ := key_trace_eq_of_nilpotent_commutation _ _ (qw w) hN0 (hN i0 hi0).1 (hN i0 hi0).2 (hdet F)
  have hδ0 : δ ≠ 0 := by rintro rfl; simp at hqδ
  refine ⟨δ, hqδ, fun i hi m => ?_⟩
  have e : (W (i * F ^ m) : Matrix (Fin 2) (Fin 2) E) =
      (W F : Matrix (Fin 2) (Fin 2) E) ^ m +
        ((W i : Matrix (Fin 2) (Fin 2) E) - 1) * (W F : Matrix (Fin 2) (Fin 2) E) ^ m := by
    rw [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val, sub_mul, one_mul]; abel
  rw [e, trace_add, trace_pow_eq_pow_add_inv_pow _ δ hδ0 (hdet F) htr m,
    trace_nilpotent_mul_pow_eq_zero _ _ _ (hN i hi).1 (hN i hi).2 m, add_zero]

theorem unipotentInertiaLevel_of (hC : PlacesOverConjugate) (hQ : ResidueFieldCardOverPlace) (hT : TameInertiaRelation) (hU : UnipotentOfConjPow) : UnipotentInertiaLevel := by
  intro l p _ hp hlp ka K _ _ _ _ _ hF S E _ _ _ _ _ j W hctx
  obtain ⟨⟨hc, -, hl3⟩, hdet, hmin, -⟩ := hctx
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ_[l] E).injective
  have hnt : ∀ x ∈ S, ∀ w : ValuationSubring (HE.Cl K), HE.below w = x.1 →
      ∃ i, HE.InertAt i w ∧ W i ≠ 1 := by
    intro x hx w hw
    obtain ⟨w1, -, hw1, i1, hi1, hW1⟩ := hmin x hx
    obtain ⟨g, hg⟩ := hC K w1 w (hw1.trans hw.symm)
    refine ⟨g * i1 * g⁻¹, hg ▸ inertAt_conj g hi1, fun h => hW1 ?_⟩
    rw [map_mul, map_mul, map_inv] at h
    have h2 : W i1 = (W g)⁻¹ * (W g * W i1 * (W g)⁻¹) * W g := by group
    rw [h2, h]; group
  have hx : ∀ x ∈ S, ∃ mu : EllAdicAlgClosure l, IsUnipotentTypeAt j W x mu := by
    intro x hx
    by_cases hex : ∃ (w : ValuationSubring (HE.Cl K)) (F : HE.GK K), HE.below w = x.1 ∧ HE.FrobAt F w
    · obtain ⟨w0, F0, hw0, hF0⟩ := hex
      obtain ⟨i0, hi0, hW0⟩ := hnt x hx w0 hw0
      obtain ⟨δ0, hq0, htr0⟩ :=
        trace_inertia_mul_frobenius_pow hT hU hp hlp hF W hc hl3 hdet x w0 hw0 F0 hF0 i0 hi0 hW0
      have hδ00 : δ0 ≠ 0 := by rintro rfl; simp at hq0
      refine ⟨j δ0, ?_, ?_⟩
      · have hQ' := hQ ka K hF x w0 hw0
        rw [hQ'] at hq0
        push_cast at hq0
        have := congrArg j hq0
        simp only [map_mul, map_pow, map_natCast, map_one] at this
        linear_combination this
      · intro w i gg m hw hi hgg
        obtain ⟨i1, hi1, hW1⟩ := hnt x hx w hw
        obtain ⟨δ, hq, htr⟩ := trace_inertia_mul_frobenius_pow hT hU hp hlp hF W hc hl3 hdet x w hw gg hgg i1 hi1 hW1
        have hqeq : qw w = qw w0 := congrArg (fun u : ValuationSubring K =>
          Nat.card (IsLocalRing.ResidueField u)) (hw.trans hw0.symm)
        rw [hqeq] at hq
        have hqne : (qw w0 : E) ≠ 0 := by rintro h; rw [h, zero_mul] at hq0; exact zero_ne_one hq0
        have hsq : δ ^ 2 = δ0 ^ 2 := by
          have : (qw w0 : E) * (δ ^ 2 - δ0 ^ 2) = 0 := by linear_combination hq - hq0
          exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hqne)
        have hmain : δ = δ0 := by
          rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
          · exact h
          exfalso
          obtain ⟨g, hg⟩ := hC K w0 w (hw0.trans hw.symm)
          have hF1 : HE.FrobAt (g * F0 * g⁻¹) w := hg ▸ frobAt_conj₂ g hF0
          have hI := inertAt_mul_inv_of_frobAt hgg hF1
          have e1 := htr _ hI 1
          have e0 := htr0 1 ⟨fun _ => Iff.rfl, fun a _ => by simp⟩ 1
          rw [show g * F0 * g⁻¹ * gg⁻¹ * gg ^ 1 = g * F0 * g⁻¹ by group, map_mul, map_mul,
            map_inv, Units.val_mul, Units.val_mul, Matrix.trace_units_conj] at e1
          rw [one_mul, pow_one] at e0
          rw [e0, h, pow_one, pow_one] at e1
          have hne : δ0 + δ0⁻¹ = 0 := by
            have : (2 : E) * (δ0 + δ0⁻¹) = 0 := by rw [inv_neg] at e1; linear_combination e1
            exact (mul_eq_zero.1 this).resolve_left two_ne_zero
          have hsq1 : δ0 ^ 2 = -1 := by
            have := congrArg (· * δ0) hne
            simp only [add_mul, inv_mul_cancel₀ hδ00, zero_mul] at this
            linear_combination this
          rw [hsq1] at hq0
          have : ((qw w0 : ℕ) : E) + 1 = 0 := by linear_combination -hq0
          exact (Nat.cast_add_one_ne_zero (qw w0)) this
        subst hmain
        simp only [y0, MonoidHom.one_apply, Units.val_one, div_one]
        rw [htr i hi m, map_add, map_pow, map_pow, map_inv₀]
    · have hc0 : ((Nat.card ka : EllAdicAlgClosure l)) ^ x.deg ≠ 0 := by
        apply pow_ne_zero
        exact_mod_cast (Nat.card_pos (α := ka)).ne'
      obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((Nat.card ka : EllAdicAlgClosure l) ^ x.deg) (by norm_num : 0 < 2)
      have hs0 : s ≠ 0 := by rintro rfl; rw [zero_pow two_ne_zero] at hs; exact hc0 hs.symm
      refine ⟨s⁻¹, ?_, fun w i gg m hw _ hgg => absurd ⟨w, gg, hw, hgg⟩ hex⟩
      rw [← hs]
      field_simp
  choose! mu hmu using hx
  exact ⟨mu, hmu⟩

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
