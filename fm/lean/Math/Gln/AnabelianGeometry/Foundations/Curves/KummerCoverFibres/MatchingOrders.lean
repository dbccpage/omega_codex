import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverFibres.RiemannRochSpace

namespace PadicSections
namespace G

open PadicSections.B

variable {k L k' L' L₁ L₁' : Type} [Field k] [Field L] [Algebra k L] [Field k'] [Field L']
  [Algebra k' L'] [Field L₁] [Field L₁'] [Algebra L L₁] [Algebra L' L₁'] [Algebra k L₁]
  [Algebra k' L₁'] [IsScalarTower k L L₁] [IsScalarTower k' L' L₁']

structure KummerCoverMatchHypotheses (l : ℕ) (be : HPlace k L ≃ HPlace k' L') (be₁ : HPlace k L₁ ≃ HPlace k' L₁')
    (h : L) (E : HDiv k L) (h' : L') (y : L₁) (y' : L₁') : Prop where
  prime : l.Prime
  lk : (l : k) ≠ 0
  lk' : (l : k') ≠ 0
  u : ∀ V : HPlace k L, ∃ t : L, IsUnif V t
  u' : ∀ V : HPlace k' L', ∃ t : L', IsUnif V t
  u₁ : ∀ W : HPlace k L₁, ∃ t : L₁, IsUnif W t
  u₁' : ∀ W : HPlace k' L₁', ∃ t : L₁', IsUnif W t
  dv : ∀ x : L, x ≠ 0 → ∃ D : HDiv k L, IsDivOf k L x D
  dv' : ∀ x : L', x ≠ 0 → ∃ D : HDiv k' L', IsDivOf k' L' x D
  dv₁ : ∀ x : L₁, x ≠ 0 → ∃ D : HDiv k L₁, IsDivOf k L₁ x D
  dv₁' : ∀ x : L₁', x ≠ 0 → ∃ D : HDiv k' L₁', IsDivOf k' L₁' x D
  deg₁ : ∀ W : HPlace k L₁, W.deg = 1
  deg₁' : ∀ W : HPlace k' L₁', W.deg = 1
  L0₁ : Module.finrank k (LSp (0 : HDiv k L₁)) = 1
  L0₁' : Module.finrank k' (LSp (0 : HDiv k' L₁')) = 1
  ne : Nonempty (HPlace k L)
  ne' : Nonempty (HPlace k' L')
  hE : IsDivOf k L h E
  hE' : IsDivOf k' L' h' (DivisorPushforward be E)
  red : IsReducedDivisor E
  E0 : E ≠ 0
  hy : y ^ l = algebraMap L L₁ h
  hy' : y' ^ l = algebraMap L' L₁' h'
  dim : Module.finrank L L₁ = l
  dim' : Module.finrank L' L₁' = l
  placeLiesOverIff : ∀ (V : HPlace k L) (W : HPlace k L₁), PlaceLiesOver₂ W V ↔ PlaceLiesOver₂ (be₁ W) (be V)
  principal_iff_push : ∀ D : HDiv k L₁, D ∈ Prin k L₁ ↔ DivisorPushforward be₁ D ∈ Prin k' L₁'

theorem divisorPushforward_apply (be : HPlace k L ≃ HPlace k' L') (D : HDiv k L) (V : HPlace k L) :
    DivisorPushforward be D (be V) = D V := by
  simp only [DivisorPushforward, Finsupp.mapDomain.addMonoidHom_apply]
  exact Finsupp.mapDomain_apply_of_injective be.injective D V

theorem isReducedDivisor_divisorPushforward {be : HPlace k L ≃ HPlace k' L'} {E : HDiv k L} (hE : IsReducedDivisor E) :
    IsReducedDivisor (DivisorPushforward be E) := fun V' => by
  rw [← be.apply_symm_apply V', divisorPushforward_apply]; exact hE _

theorem divisorPushforward_ne_zero {be : HPlace k L ≃ HPlace k' L'} {E : HDiv k L} (hE : E ≠ 0) :
    DivisorPushforward be E ≠ 0 := fun h0 => hE (by
  ext V; rw [← divisorPushforward_apply be E V, h0]; rfl)


section H

variable {l : ℕ} {be : HPlace k L ≃ HPlace k' L'} {be₁ : HPlace k L₁ ≃ HPlace k' L₁'} {h : L}
  {E : HDiv k L} {h' : L'} {y : L₁} {y' : L₁'}

theorem KummerCoverMatchHypotheses.hf (H : KummerCoverMatchHypotheses l be be₁ h E h' y y') : ∀ b : L, b ^ l ≠ h :=
  pow_ne_of_reduced_divisor H.u H.dv H.prime H.hE H.red H.E0

theorem KummerCoverMatchHypotheses.hf' (H : KummerCoverMatchHypotheses l be be₁ h E h' y y') : ∀ b : L', b ^ l ≠ h' :=
  pow_ne_of_reduced_divisor H.u' H.dv' H.prime H.hE' (isReducedDivisor_divisorPushforward H.red) (divisorPushforward_ne_zero H.E0)

theorem KummerCoverMatchHypotheses.adj (H : KummerCoverMatchHypotheses l be be₁ h E h' y y') : IntermediateField.adjoin L {y} = ⊤ :=
  adjoin_kummerRoot_eq_top_of_finrank H.prime H.hy H.hf H.dim

theorem KummerCoverMatchHypotheses.adj' (H : KummerCoverMatchHypotheses l be be₁ h E h' y y') : IntermediateField.adjoin L' {y'} = ⊤ :=
  adjoin_kummerRoot_eq_top_of_finrank H.prime H.hy' H.hf' H.dim'

theorem cover_ramificationIdx_match (H : KummerCoverMatchHypotheses l be be₁ h E h' y y') {W : HPlace k L₁} {V : HPlace k L}
    (hO : PlaceLiesOver₂ W V) : ∃ e : ℤ,
      (∀ t t₁, IsUnif V t → IsUnif W t₁ →
        W.1.valuation (algebraMap L L₁ t) = W.1.valuation t₁ ^ e) ∧
      (∀ t t₁, IsUnif (be V) t → IsUnif (be₁ W) t₁ →
        (be₁ W).1.valuation (algebraMap L' L₁' t) = (be₁ W).1.valuation t₁ ^ e) := by
  have hO' := (H.placeLiesOverIff V W).1 hO
  have hE'V : ∀ t, IsUnif (be V) t → (be V).1.valuation h' = (be V).1.valuation t ^ E V :=
    fun t ht => by rw [H.hE' (be V) t ht, divisorPushforward_apply]
  rcases H.red V with h1 | h1 | h1
  · refine ⟨l, fun t t₁ ht ht₁ => ?_, fun t t₁ ht ht₁ => ?_⟩
    · exact (kummer_totallyRamified_valuation_eq H.dv H.dv₁ hO H.prime H.hy H.dim ht ht₁ (s := -1) (Or.inr rfl)
        (by rw [H.hE V t ht, h1])).1
    · exact (kummer_totallyRamified_valuation_eq H.dv' H.dv₁' hO' H.prime H.hy' H.dim' ht ht₁ (s := -1) (Or.inr rfl)
        (by rw [hE'V t ht, h1])).1
  · refine ⟨1, fun t t₁ ht ht₁ => ?_, fun t t₁ ht ht₁ => ?_⟩
    · rw [zpow_one]
      exact kummer_unramified_of_valuation_eq_one H.dv₁ (H.deg₁ W) hO H.prime.pos H.lk H.hy H.adj
        (by rw [H.hE V t ht, h1, zpow_zero]) ht ht₁
    · rw [zpow_one]
      exact kummer_unramified_of_valuation_eq_one H.dv₁' (H.deg₁' _) hO' H.prime.pos H.lk' H.hy' H.adj'
        (by rw [hE'V t ht, h1, zpow_zero]) ht ht₁
  · refine ⟨l, fun t t₁ ht ht₁ => ?_, fun t t₁ ht ht₁ => ?_⟩
    · exact (kummer_totallyRamified_valuation_eq H.dv H.dv₁ hO H.prime H.hy H.dim ht ht₁ (s := 1) (Or.inl rfl)
        (by rw [H.hE V t ht, h1])).1
    · exact (kummer_totallyRamified_valuation_eq H.dv' H.dv₁' hO' H.prime H.hy' H.dim' ht ht₁ (s := 1) (Or.inl rfl)
        (by rw [hE'V t ht, h1])).1

theorem divisor_algebraMap_eq_divisorPushforward (H : KummerCoverMatchHypotheses l be be₁ h E h' y y') {g : L} {D : HDiv k L}
    (hg : IsDivOf k L g D) {g' : L'} (hg' : IsDivOf k' L' g' (DivisorPushforward be D)) {D₁ : HDiv k L₁}
    (hD₁ : IsDivOf k L₁ (algebraMap L L₁ g) D₁) {D₁' : HDiv k' L₁'}
    (hD₁' : IsDivOf k' L₁' (algebraMap L' L₁' g') D₁') : D₁' = DivisorPushforward be₁ D₁ := by
  ext W'
  rw [← be₁.apply_symm_apply W', divisorPushforward_apply]
  set W := be₁.symm W'
  have hne := PadicSections.H.kummer_place_comap_ne_top W H.prime.pos H.hy H.adj
  set V := PadicSections.H.PlaceTrace W hne
  have hO : PlaceLiesOver₂ W V := fun x => Iff.rfl
  obtain ⟨e, he, he'⟩ := cover_ramificationIdx_match H hO
  obtain ⟨t, ht⟩ := H.u V
  obtain ⟨t₁, ht₁⟩ := H.u₁ W
  obtain ⟨t', ht'⟩ := H.u' (be V)
  obtain ⟨t₁', ht₁'⟩ := H.u₁' (be₁ W)
  rw [isDivOf_algebraMap_apply_eq_ramificationIdx_mul ((H.placeLiesOverIff V W).1 hO) ht' ht₁' (he' t' t₁' ht' ht₁') hg' hD₁',
    isDivOf_algebraMap_apply_eq_ramificationIdx_mul hO ht ht₁ (he t t₁ ht ht₁) hg hD₁, divisorPushforward_apply]

end H

end G
end PadicSections
