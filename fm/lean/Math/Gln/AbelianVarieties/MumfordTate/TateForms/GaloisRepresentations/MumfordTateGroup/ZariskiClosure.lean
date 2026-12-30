import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.MumfordTateGroup.IdealSpan
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.MumfordTateGroup.IdealZeros
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.MumfordTateGroup.StableLines
import Gln.AbelianVarieties.MumfordTate.TateForms.Motives.TateHodgeTensors.TateIffHodge
import Gln.AbelianVarieties.MumfordTate.TateForms.Motives.HodgeTensors.HodgeFormCriterion

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

theorem gt_pos (z : Pt g) : 0 < g := by
  rcases Nat.eq_zero_or_pos g with rfl | h
  · exact absurd (Matrix.ext fun i _ => i.elim0) z.X.ψ_ne
  · exact h

theorem gt_int {I : Type} [Fintype I] (w : I → ℚ) :
    ∃ (d : ℚ) (u : I → ℤ), d ≠ 0 ∧ (fun i => (u i : ℚ)) = d • w := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) w
  choose u hu using hb
  refine ⟨(b : ℤ), u, by exact_mod_cast nonZeroDivisors.coe_ne_zero b, funext fun i => ?_⟩
  simpa using hu i

theorem mem_hodge_iff_der_eq_zero {ξ : Mat ℝ n} {J : Type} [Fintype J] [DecidableEq J] {w : Ten ℚ J n} :
    w ∈ Hdg ξ J ↔ der ξ (fun i => (w i : ℝ)) = 0 := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  obtain ⟨L, hL⟩ := exists_derLin (S := ℝ) (J := J) (n := n)
  rw [← hL]
  exact (Submodule.span_le (p := LinearMap.ker (((L ξ).restrictScalars ℚ) ∘ₗ
    (Algebra.linearMap ℚ ℝ).compLeft _))).2 (fun y hy => (hL _ _).trans hy) h

theorem Pt.tensorAll (z : Pt g) (hF : Facts g) (rat : ∀ y : Pt g, RatAll y.X)
    (hC : ∀ (m : ℕ) (k : Mat ℝ (g + g)), IsSymplecticMatrix k → Special k → ∃ (P : Pt g) (p : ℕ), P.k = k ∧
      p.Prime ∧ ∀ (j : ℕ) (w : Ten ℤ (Fin m) (g + g)), TateAt P.X p j w ↔ IsHodgeTensor (FrameComplexStructure₅ k) j w) :
    TensorAll z.X (FrameComplexStructure₅ z.k) := by
  intro m j l _ e
  have A : ∀ (P : Pt g) (W : Submodule ℚ (Ten ℚ (Fin m) (g + g))), TateAll P.X j W →
      (∀ (l : ℕ) [Fact l.Prime] e, IsTateTensorAt P.X l j e ↔ e ∈ bc ℚ_[l] W) → IsTate P.X j W := by
    refine fun P W h1 h2 => ⟨h1, fun p hp w ⟨F, hF, h⟩ => ?_⟩
    haveI := Fact.mk hp
    have : IsTateTensorAt P.X p j fun i => (w i : ℚ_[p]) := ⟨F, hF, fun γ hγ R ⟨R₀, hR, k⟩ =>
      hR ▸ (fixMod_iff P.X k j w).1 (h γ hγ)⟩
    refine (algebraMap_mem_baseChange_iff (S := ℚ_[p])).1 ?_
    simpa using (h2 p _).1 this
  obtain ⟨W, h1, h2⟩ := rat z m j
  have B := tate_iff_isHodgeTensor (J := Fin m) (j := j) hF (gt_pos z)
    (fun P => (rat P m j).imp fun W h => A P W h.1 h.2)
    (fun k hk h => by
      obtain ⟨P, p, a, b, c⟩ := hC m k hk h
      exact ⟨P, p, a, b, c j⟩) z Nat.prime_two
  have C : ∀ w, w ∈ W ↔ w = 0 ∨ m = 2 * j ∧ w ∈ Hdg (FrameComplexStructure₅ z.k) (Fin m) := fun w => by
    obtain ⟨d, u, hd, hu⟩ := gt_int w
    have e1 : (fun i => (u i : ℚ)) ∈ W ↔ TateAt z.X 2 j u :=
      ⟨fun h => h1.imp fun F k => ⟨k.1, fun γ hγ ν => k.2 γ hγ u h _ (by positivity)⟩,
        (A z W h1 h2).2 2 Nat.prime_two u⟩
    rw [← W.smul_mem_iff hd, ← (Hdg _ _).smul_mem_iff hd, ← smul_eq_zero_iff_right hd, ← hu, e1, B,
      IsHodgeTensor, mem_hodge_iff_der_eq_zero, Fintype.card_fin]
    simp [funext_iff]
  rw [h2]
  by_cases h : m = 2 * j
  · have : W = Hdg (FrameComplexStructure₅ z.k) (Fin m) := Submodule.ext fun w => (C w).trans
      ⟨fun k => k.elim (fun k => k ▸ zero_mem _) fun k => k.2, fun k => .inr ⟨h, k⟩⟩
    rw [this]
    exact ⟨fun k => .inr ⟨h, k⟩, fun k => k.elim (fun k => k ▸ zero_mem _) fun k => k.2⟩
  · have : bc ℚ_[l] W = ⊥ := Submodule.span_eq_bot.2 (by
      rintro _ ⟨w, hw, rfl⟩
      rw [((C w).1 hw).resolve_right fun k => h k.1]
      funext i; simp)
    simp [this, h]

theorem Pt.group (all : ∀ (g : ℕ) (y : Pt g), TensorAll y.X (FrameComplexStructure₅ y.k))
    (ht : ∀ (g : ℕ) (y : Pt g), HodgeTateValue y) (z : Pt g) (hz : HasConj z) (l : ℕ) [Fact l.Prime] :
    ∃ F₀ : IntermediateField ℚ ℂ, FiniteDimensional ℚ F₀ ∧
      ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → F₀ ≤ F → ∀ p,
        p ∈ Ideal.span (MvPolynomial.map (algebraMap ℚ ℚ_[l]) '' MumfordTateVanishingIdeal (FrameComplexStructure₅ z.k)) ↔
          ∀ γ, Opn F γ → ∀ R, Lim z.X l γ R → MvPolynomial.eval (fun s => R s.1 s.2) p = 0 := by
  have hξ : FrameComplexStructure₅ z.k * FrameComplexStructure₅ z.k = -1 := by
    have hu := (Matrix.isUnit_iff_isUnit_det _).1 z.sp.isUnit
    rw [FrameComplexStructure₅, mul_assoc _ (StandardAlternatingMatrix₂ ℝ g), mul_assoc, mul_assoc, ← mul_assoc z.k, mul_nonsing_inv _ hu,
      one_mul, ← mul_assoc (StandardAlternatingMatrix₂ ℝ g), symplecticForm_mul_self, neg_one_mul, mul_neg, nonsing_inv_mul _ hu]
  obtain ⟨j, hj⟩ := aeval_mumfordTateIdeal_eq_zero_of_hodge_scaling hξ
  obtain ⟨G, hG⟩ := IsNoetherian.noetherian (bc ℚ_[l] (Hdg (FrameComplexStructure₅ z.k) (Fin (2 * j))))
  have : ∀ e : G, IsTateTensorAt z.X l j e.1 := fun e =>
    (all g z _ j l _).2 (.inr ⟨rfl, hG ▸ Submodule.subset_span e.2⟩)
  choose F hF h using this
  refine ⟨⨆ e, F e, IntermediateField.finiteDimensional_iSup_of_finite, fun F' hF' le p =>
    ⟨fun hp γ hγ R hR => ?_, fun hp => ?_⟩⟩
  · obtain ⟨L, hL⟩ := exists_evLin (J := Fin (2 * j)) R
    have k := hj ℚ_[l] R (chi l γ ^ j)
      (pow_ne_zero _ (PadicInt.coe_ne_zero.2 (Units.ne_zero _))) fun w hw => by
        rw [← hG] at hw
        rw [← hL]
        exact (Submodule.span_le (p := LinearMap.eqLocus L (chi l γ ^ j • LinearMap.id))).2
          (fun e he => (hL e).trans
            (h ⟨e, he⟩ γ (fun x hx => hγ x (le (le_iSup F ⟨e, he⟩ hx))) R hR)) hw
    refine (Ideal.span_le (I := RingHom.ker (MvPolynomial.eval
      fun s : Fin (g + g) × Fin (g + g) => R s.1 s.2))).2 ?_ hp
    rintro _ ⟨q, hq, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
    convert k q hq
  · let P : Submonoid (Mat ℚ_[l] (g + g)) :=
      { carrier := {R | ∃ γ, Opn F' γ ∧ Lim z.X l γ R}
        one_mem' := ⟨1, fun _ _ => rfl, 1, Matrix.map_one _ rfl rfl, fun ν => by
          rw [map_one, Matrix.map_one _ (map_zero _) (map_one _)]⟩
        mul_mem' := by
          rintro _ _ ⟨γ, a, R, rfl, b⟩ ⟨γ', a', R', rfl, b'⟩
          refine ⟨γ * γ', fun x hx => by rw [AlgEquiv.mul_apply, a' x hx, a x hx], R * R',
            Matrix.map_mul (f := PadicInt.Coe.ringHom), fun ν => ?_⟩
          rw [map_mul, Matrix.map_mul, b, b'] }
    exact mem_span_mumfordTateIdeal_of_eval_eq_zero hξ P (Pt.line all ht z hz l F') p fun R ⟨γ, a, b⟩ => hp γ a R b

end MumfordTateTateForms
