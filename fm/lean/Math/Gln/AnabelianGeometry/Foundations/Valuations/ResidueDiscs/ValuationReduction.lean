import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueDiscs.GoodReductionStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionResidues.KummerNormalisation
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristic

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusTraceConstantExtension

open B V UnramifiedGaloisCover

def ConstantReductionData (k K Om F : Type) [Field k] [Field K] [Algebra k K] [Field Om]
    [Algebra K Om] [Algebra k Om] [Field F] [Algebra Om F] [Algebra K F] (O : ValuationSubring Om)
    [Algebra (IsLocalRing.ResidueField O) K] (R : GoodReductionWithPlaces Om O F K ∅) : Prop :=
  (∀ (c : k) (h : algebraMap k Om c ∈ O),
      algebraMap (IsLocalRing.ResidueField O) K (IsLocalRing.residue O ⟨_, h⟩) = algebraMap k K c) ∧
    (∀ a : K, ∃ h : algebraMap K F a ∈ R.Gr.A, R.Gr.res ⟨_, h⟩ = a) ∧
    (∀ (ι : Type) (b : ι → K), LinearIndependent k b → ∀ (s : Finset ι) (c : ι → Om),
      (∑ i ∈ s, algebraMap Om F (c i) * algebraMap K F (b i)) ∈ R.Gr.A ↔ ∀ i ∈ s, c i ∈ O) ∧
    (∀ (xi : K →ₐ[k] Om) (P : HPlace Om F),
      (∀ a : K, P.1.valuation (algebraMap K F a - algebraMap Om F (xi a)) < 1) →
      ∀ W : HPlace (IsLocalRing.ResidueField O) K, W.1 = O.comap xi.toRingHom → R.Gr.RedAt P W) ∧
    (∀ (P : HPlace Om F) (W : HPlace (IsLocalRing.ResidueField O) K),
      P.1.comap (algebraMap K F) = W.1 → R.Gr.RedAt P W)

def ResidueDiscFunctionData {Om F K : Type} [Field Om] [Field F] [Algebra Om F] [Field K]
    {O : ValuationSubring Om} [Algebra (IsLocalRing.ResidueField O) K] (R : GoodReductionWithPlaces Om O F K ∅)
    (n : ℕ) (g : F) (H : HDiv Om F) (W1 W2 : HPlace (IsLocalRing.ResidueField O) K)
    (u1 u2 : F) (D1 D2 : HDiv Om F) : Prop :=
  u1 ≠ 0 ∧ R.Gr.A.valuation (g * u1 ^ n) = 1 ∧ IsDivOf Om F (g * u1 ^ n) (H + (n : ℤ) • D1) ∧
    (∀ P : HPlace Om F, R.Gr.RedAt P W1 → D1 P = 0) ∧
  u2 ≠ 0 ∧ R.Gr.A.valuation (g * u2 ^ n) = 1 ∧ IsDivOf Om F (g * u2 ^ n) (H + (n : ℤ) • D2) ∧
    (∀ P : HPlace Om F, R.Gr.RedAt P W2 → D2 P = 0)

def ConstantReductionExists : Prop :=
  ConstantPlacesFixed →
  ∀ (k K : Type) [Field k] [IsAlgClosed k] [Field K] [Algebra k K], IsFunField k K →
    ∀ (Q : ℕ) (s : ConstantPreservingAut₃ k K), IsFrobeniusSemilinearFiniteOrbits Q s →
    ∀ l c : ℕ, l.Prime → 1 ≤ c → (l : k) ≠ 0 →
    ∀ (Om : Type) [Field Om] [Algebra K Om] [IsAlgClosure K Om] [Algebra k Om]
      [IsScalarTower k K Om] (F : Type) [Field F] [Algebra Om F] [Algebra K F]
      (act : (Om ≃ₐ[K] Om) → ConstantPreservingAut₃ Om F) (eta xP : HPlace Om F) (cP : HPlace k K → HPlace Om F)
      (ev : F → Om) (P0 P1 : HPlace k K) (g : F) (E : HDiv Om F)
      (Tl : Pic0Tors k K (l ^ c) → DegreeZeroDivisors k K) (tl : Pic0Tors k K (l ^ c) → K),
      SetDat k K Om F s Q act eta xP cP → TorsionEvaluationData (l ^ c) act eta xP cP ev P0 P1 g E Tl tl →
    ∀ (T : (Om ≃ₐ[K] Om) → Pic0Tors k K (l ^ c)) (v : (Om ≃ₐ[K] Om) → F),
      (∀ σ τ, T (σ * τ) = T σ + T τ) → (∀ σ, v σ ≠ 0 ∧
        IsDivOf Om F (v σ) (HDiv.push (act σ) E - E - conDiv cP (Tl (T σ) : HDiv k K))) →
      ∀ (O : ValuationSubring Om) (V : HPlace k K), O.comap (algebraMap K Om) = V.1 →
        ∀ t : K, IsUnif V t →
        ∃ (_ : Algebra (IsLocalRing.ResidueField O) K) (R : GoodReductionWithPlaces Om O F K ∅)
          (W1 W2 : HPlace (IsLocalRing.ResidueField O) K), IsClosedEquicharRankOneValuedField Om O ∧
          ConstantReductionData k K Om F O R ∧ W1.1 = V.1 ∧ W2.1 = P0.1

def ResidueDiscValueValuation : Prop :=
  ConstantPlacesFixed →
  ∀ (k K : Type) [Field k] [IsAlgClosed k] [Field K] [Algebra k K], IsFunField k K →
    ∀ (Q : ℕ) (s : ConstantPreservingAut₃ k K), IsFrobeniusSemilinearFiniteOrbits Q s →
    ∀ l c : ℕ, l.Prime → 1 ≤ c → (l : k) ≠ 0 →
    ∀ (Om : Type) [Field Om] [Algebra K Om] [IsAlgClosure K Om] [Algebra k Om]
      [IsScalarTower k K Om] (F : Type) [Field F] [Algebra Om F] [Algebra K F]
      (act : (Om ≃ₐ[K] Om) → ConstantPreservingAut₃ Om F) (eta xP : HPlace Om F) (cP : HPlace k K → HPlace Om F)
      (ev : F → Om) (P0 P1 : HPlace k K) (g : F) (E : HDiv Om F)
      (Tl : Pic0Tors k K (l ^ c) → DegreeZeroDivisors k K) (tl : Pic0Tors k K (l ^ c) → K),
      SetDat k K Om F s Q act eta xP cP → TorsionEvaluationData (l ^ c) act eta xP cP ev P0 P1 g E Tl tl →
    ∀ (T : (Om ≃ₐ[K] Om) → Pic0Tors k K (l ^ c)) (v : (Om ≃ₐ[K] Om) → F),
      (∀ σ τ, T (σ * τ) = T σ + T τ) → (∀ σ, v σ ≠ 0 ∧
        IsDivOf Om F (v σ) (HDiv.push (act σ) E - E - conDiv cP (Tl (T σ) : HDiv k K))) →
      ∀ (O : ValuationSubring Om) (V : HPlace k K), O.comap (algebraMap K Om) = V.1 →
        ∀ t : K, IsUnif V t →
        ∀ (_ : Algebra (IsLocalRing.ResidueField O) K) (R : GoodReductionWithPlaces Om O F K ∅)
          (W1 W2 : HPlace (IsLocalRing.ResidueField O) K), IsClosedEquicharRankOneValuedField Om O →
          ConstantReductionData k K Om F O R → W1.1 = V.1 → W2.1 = P0.1 →
        ∀ (u1 u2 : F) (D1 D2 : HDiv Om F), ResidueDiscFunctionData R (l ^ c) g
          (Finsupp.single xP 1 - Finsupp.single (cP P1) 1) W1 W2 u1 u2 D1 D2 →
          ∃ z1 z2 : Om, z1 ≠ 0 ∧ z2 ≠ 0 ∧ eta.1.valuation (u1 - algebraMap Om F z1) < 1 ∧
            (cP P0).1.valuation (u2 - algebraMap Om F z2) < 1 ∧
            O.valuation (ev g * z1 ^ (l ^ c) / z2 ^ (l ^ c)) =
              O.valuation (algebraMap K Om t) ^ iV s Q P0 P1 V

def InertiaValueCongruence : Prop :=
  ConstantPlacesFixed →
  ∀ (k K : Type) [Field k] [IsAlgClosed k] [Field K] [Algebra k K], IsFunField k K →
    ∀ (Q : ℕ) (s : ConstantPreservingAut₃ k K), IsFrobeniusSemilinearFiniteOrbits Q s →
    ∀ l c : ℕ, l.Prime → 1 ≤ c → (l : k) ≠ 0 →
    ∀ (Om : Type) [Field Om] [Algebra K Om] [IsAlgClosure K Om] [Algebra k Om]
      [IsScalarTower k K Om] (F : Type) [Field F] [Algebra Om F] [Algebra K F]
      (act : (Om ≃ₐ[K] Om) → ConstantPreservingAut₃ Om F) (eta xP : HPlace Om F) (cP : HPlace k K → HPlace Om F)
      (ev : F → Om) (P0 P1 : HPlace k K) (g : F) (E : HDiv Om F)
      (Tl : Pic0Tors k K (l ^ c) → DegreeZeroDivisors k K) (tl : Pic0Tors k K (l ^ c) → K),
      SetDat k K Om F s Q act eta xP cP → TorsionEvaluationData (l ^ c) act eta xP cP ev P0 P1 g E Tl tl →
    ∀ (T : (Om ≃ₐ[K] Om) → Pic0Tors k K (l ^ c)) (v : (Om ≃ₐ[K] Om) → F),
      (∀ σ τ, T (σ * τ) = T σ + T τ) → (∀ σ, v σ ≠ 0 ∧
        IsDivOf Om F (v σ) (HDiv.push (act σ) E - E - conDiv cP (Tl (T σ) : HDiv k K))) →
      ∀ (O : ValuationSubring Om) (V : HPlace k K), O.comap (algebraMap K Om) = V.1 →
        ∀ t : K, IsUnif V t →
        ∀ (_ : Algebra (IsLocalRing.ResidueField O) K) (R : GoodReductionWithPlaces Om O F K ∅)
          (W1 W2 : HPlace (IsLocalRing.ResidueField O) K), IsClosedEquicharRankOneValuedField Om O →
          ConstantReductionData k K Om F O R → W1.1 = V.1 → W2.1 = P0.1 →
        ∀ (u1 u2 : F) (D1 D2 : HDiv Om F), ResidueDiscFunctionData R (l ^ c) g
          (Finsupp.single xP 1 - Finsupp.single (cP P1) 1) W1 W2 u1 u2 D1 D2 →
        ∀ z1 z2 : Om, z1 ≠ 0 → z2 ≠ 0 → eta.1.valuation (u1 - algebraMap Om F z1) < 1 →
            (cP P0).1.valuation (u2 - algebraMap Om F z2) < 1 →
          ∀ τ : Om ≃ₐ[K] Om, MemInertiaGroupOfValuation O τ → T τ = 0 →
            O.valuation (τ (z2 / z1) * ev (v τ) - z2 / z1) < O.valuation (z2 / z1)

end FrobeniusTraceConstantExtension
end G
end PadicSections

namespace PadicSections
namespace G
namespace FrobeniusTraceConstantExtension

open B UnramifiedGaloisCover

theorem inertiaCongruenceCore_of_steps (hS : ConstantReductionExists) (hVa : ResidueDiscValueValuation)
    (hI : InertiaValueCongruence) : InertiaCongruenceCore := by
  intro hC k K _ _ _ _ hK Q s hs l c hl hc hlk Om _ _ _ _ _ F _ _ _ act eta xP cP ev P0 P1 g E Tl tl
    hSet hE T v hTadd hv O V hOV t ht
  obtain ⟨inst, R, W1, W2, hset, hRD, hW1, hW2⟩ := hS hC k K hK Q s hs l c hl hc hlk Om F act eta xP
    cP ev P0 P1 g E Tl tl hSet hE T v hTadd hv O V hOV t ht
  have hV3 := CRdSixC2SecResValV3_main F0_holds.2.1
  have hn : 0 < l ^ c := pow_pos hl.pos c
  have hdiv : IsDivOf Om F g (Finsupp.single xP 1 - Finsupp.single (cP P1) 1 + ((l ^ c : ℕ) : ℤ) • (-E)) := by
    rw [smul_neg, ← sub_eq_add_neg, natCast_zsmul]; exact hE.2.2.2.2.2.2.1
  have hg0 : g ≠ 0 := hE.2.2.2.2.2.1
  obtain ⟨u1, hu1, D1, h1a, h1b, h1c⟩ := hV3 Om F K O ∅ hset R (l ^ c) hn g _ _ hg0 hdiv W1
  obtain ⟨u2, hu2, D2, h2a, h2b, h2c⟩ := hV3 Om F K O ∅ hset R (l ^ c) hn g _ _ hg0 hdiv W2
  have hout : ResidueDiscFunctionData R (l ^ c) g (Finsupp.single xP 1 - Finsupp.single (cP P1) 1) W1 W2
      u1 u2 D1 D2 := ⟨hu1, h1a, h1b, h1c, hu2, h2a, h2b, h2c⟩
  obtain ⟨z1, z2, hz1, hz2, hv1, hv2, hval⟩ := hVa hC k K hK Q s hs l c hl hc hlk Om F act eta xP
    cP ev P0 P1 g E Tl tl hSet hE T v hTadd hv O V hOV t ht inst R W1 W2 hset hRD hW1 hW2
    u1 u2 D1 D2 hout
  refine ⟨z2 / z1, div_ne_zero hz2 hz1, ⟨0, 0, ?_⟩, hI hC k K hK Q s hs l c hl hc hlk Om F act eta xP
    cP ev P0 P1 g E Tl tl hSet hE T v hTadd hv O V hOV t ht inst R W1 W2 hset hRD hW1 hW2
    u1 u2 D1 D2 hout z1 z2 hz1 hz2 hv1 hv2⟩
  rw [← map_pow, ← map_div₀, div_pow, div_div_eq_mul_div, hval]
  simp

end FrobeniusTraceConstantExtension
end G
end PadicSections
