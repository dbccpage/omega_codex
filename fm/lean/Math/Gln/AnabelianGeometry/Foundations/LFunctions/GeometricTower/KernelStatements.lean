import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FourPuncturedLine.FixedField

noncomputable section

namespace PadicSections
namespace G
namespace InertiaKernelSplit

open B CurveTraceFormula EigenvalueRatioUnit GeometricTowerFields

abbrev restrictScalarsToBase {p : ℕ} {K : Type} [Field K] (g : HE.Cl K ≃ₐ[LL p K] HE.Cl K) : HE.GK K :=
  AlgEquiv.restrictScalars K g

def InfinitelyDivisibleIntegralEqZero : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
    (x : E), (∀ c : ℕ, HR.IsIntegralOverPadicInt l (x / (l : E) ^ (c + 2))) → x = 0

def CongruenceSubgroupOpenNormal : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E],
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (n : ℕ) (R : HE.GK K →* Matrix.GeneralLinearGroup (Fin n) E),
    (∀ i j, Continuous fun g => (R g : Matrix (Fin n) (Fin n) E) i j) →
    (∀ g i j, HR.IsIntegralOverPadicInt l ((R g : Matrix (Fin n) (Fin n) E) i j)) →
    (∀ g i j, HE.InPrimeSqIntegralClosure l ((R g : Matrix (Fin n) (Fin n) E) i j - (1 : Matrix (Fin n) (Fin n) E) i j)) →
  ∀ c : ℕ, ∃ N : Subgroup (HE.Cl K ≃ₐ[LL p K] HE.Cl K), N.Normal ∧
    (∃ T : Set (HE.Cl K), T.Finite ∧
      ∀ g : HE.Cl K ≃ₐ[LL p K] HE.Cl K, (∀ t ∈ T, g t = t) → g ∈ N) ∧
    Finite ((HE.Cl K ≃ₐ[LL p K] HE.Cl K) ⧸ N) ∧
    (∃ a : ℕ, Nat.card ((HE.Cl K ≃ₐ[LL p K] HE.Cl K) ⧸ N) = l ^ a) ∧
    (∀ g : HE.Cl K ≃ₐ[LL p K] HE.Cl K, R (restrictScalarsToBase g) = 1 → g ∈ N) ∧
    ∀ g ∈ N, ∀ i j, HR.IsIntegralOverPadicInt l (((R (restrictScalarsToBase g) : Matrix (Fin n) (Fin n) E) i j -
      (1 : Matrix (Fin n) (Fin n) E) i j) / (l : E) ^ (c + 2))

def LiftInP : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    [Algebra ka K], B.IsFunField ka K →
  ∀ (F : IntermediateField (LL p K) (HE.Cl K)), FiniteDimensional (LL p K) F →
    IsGalois (LL p K) F →
  ∀ W : ValuationSubring F, W ≠ ⊤ → ∀ τ ∈ galoisInertiaSet (LL p K) F W,
  ∃ (g : HE.Cl K ≃ₐ[LL p K] HE.Cl K) (s : ValuationSubring (HE.Cl K)),
    s.comap (algebraMap F (HE.Cl K)) = W ∧ HE.InertAt (restrictScalarsToBase g) s ∧
    ∀ y : F, g (y : HE.Cl K) = ((τ y : F) : HE.Cl K)

end InertiaKernelSplit
end G
end PadicSections

namespace PadicSections
namespace G
namespace InertiaKernelSplit

open B CurveTraceFormula EigenvalueRatioUnit GeometricTowerFields

theorem kerP_of (hZ : InfinitelyDivisibleIntegralEqZero) (hG : CongruenceSubgroupOpenNormal) (hL : LiftInP) : RepTrivialOverTower := by
  intro l p _ hp hlp E _ _ _ _ _ ka K _ _ _ _ _ hfun n R hc hi hl2 S hSf htop h3 hin σ hσ
  have : ExpChar ka p := ExpChar.prime hp
  have : ExpChar K p := expChar_of_injective_algebraMap (algebraMap ka K).injective p
  have : ExpChar (LL p K) p :=
    expChar_of_injective_algebraMap (algebraMap K (LL p K)).injective p
  have : ExpChar (HE.Cl K) p :=
    expChar_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  have : Algebra.IsAlgebraic (LL p K) (HE.Cl K) := Algebra.IsAlgebraic.tower_top (K := K) (LL p K)
  have : IsAlgClosure (LL p K) (HE.Cl K) := ⟨inferInstance, inferInstance⟩
  have hσL : ∀ x : LL p K, σ (x : HE.Cl K) = x := fun x => by
    have h := hσ (algebraMap (LL p K) (TT p K l S) x)
    exact h
  let σL : HE.Cl K ≃ₐ[LL p K] HE.Cl K := AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) hσL
  have hres : restrictScalarsToBase σL = σ := by ext; rfl
  have key : ∀ c : ℕ, ∀ i j, HR.IsIntegralOverPadicInt l (((R σ : Matrix (Fin n) (Fin n) E) i j -
      (1 : Matrix (Fin n) (Fin n) E) i j) / (l : E) ^ (c + 2)) := by
    intro c
    obtain ⟨N, hN, ⟨T, hTf, hT⟩, hfin, ⟨a, ha⟩, h1N, hNint⟩ :=
      hG l p hp hlp E ka K hfun n R hc hi hl2 c
    haveI := hN
    let F := FixedFieldOpenNormal.SeparableFixedField₃ N
    haveI : FiniteDimensional (LL p K) F := FixedFieldOpenNormal.finiteDimensional_EN_of_finite p N T hTf hT
    haveI : IsGalois (LL p K) F := FixedFieldOpenNormal.isGalois_EN_of_normal_subgroup N
    haveI : Normal (LL p K) F := FixedFieldOpenNormal.normal_EN_of_normal_subgroup N
    have hfix : ∀ g : HE.Cl K ≃ₐ[LL p K] HE.Cl K, (∀ x ∈ F, g x = x) → g ∈ N :=
      FixedFieldOpenNormal.mem_of_fixes_EN p N T hTf hT
    let φ : (HE.Cl K ≃ₐ[LL p K] HE.Cl K) →* (F ≃ₐ[LL p K] F) := AlgEquiv.restrictNormalHom F
    have hφs : Function.Surjective φ := AlgEquiv.restrictNormalHom_surjective (HE.Cl K)
    have hφ : ∀ (g : HE.Cl K ≃ₐ[LL p K] HE.Cl K) (y : F), ((φ g y : F) : HE.Cl K) = g y :=
      fun g y => AlgEquiv.restrictNormal_commutes g F y
    have hk : φ.ker = N := by
      ext g
      rw [MonoidHom.mem_ker]
      constructor
      · intro h
        apply hfix
        intro x hx
        have := hφ g ⟨x, hx⟩
        rw [h] at this
        exact this.symm
      · intro hg
        apply AlgEquiv.ext
        intro y
        apply Subtype.ext
        rw [hφ]
        exact (FixedFieldOpenNormal.mem_EN_iff_isSeparable_and_fixed.mp y.2).2 g hg
    have hdeg : ∃ a : ℕ, Module.finrank (LL p K) F = l ^ a := by
      refine ⟨a, ?_⟩
      rw [← IsGalois.card_aut_eq_finrank, ← ha,
        ← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφs).toEquiv, hk]
    have hun : twUnramOff (kk p K) (LL p K) (HE.Cl K) (SL p K S) F := by
      intro W hW hkW hnot
      ext τ
      rw [Set.mem_singleton_iff]
      constructor
      · intro hτ
        obtain ⟨g, s, hsW, hgs, hgτ⟩ := hL p hp ka K hfun F inferInstance inferInstance W hW τ hτ
        have hs : s ≠ ⊤ := by
          rintro rfl
          apply hW
          rw [← hsW]
          ext x
          simp
        have hcomp : HE.below s = (W.comap (algebraMap (LL p K) F)).comap (algebraMap K (LL p K)) := by
          unfold HE.below
          rw [← hsW, ValuationSubring.comap_comap, ValuationSubring.comap_comap]
          rfl
        have hbel : HE.below s ∉ S := by
          intro hb
          apply hnot
          have hne : W.comap (algebraMap (LL p K) F) ≠ ⊤ := by
            intro h
            apply htop
            rw [hcomp, h] at hb
            convert hb using 1
            ext x
            simp
          refine ⟨⟨W.comap (algebraMap (LL p K) F), fun c => hkW c, hne⟩, ?_, rfl⟩
          show (W.comap (algebraMap (LL p K) F)).comap (algebraMap K (LL p K)) ∈ S
          rw [← hcomp]
          exact hb
        have hR : R (restrictScalarsToBase g) = 1 := hin s hs hbel _ hgs
        have hgN : g ∈ N := h1N g hR
        apply AlgEquiv.ext
        intro y
        apply Subtype.ext
        rw [← hgτ y]
        exact (FixedFieldOpenNormal.mem_EN_iff_isSeparable_and_fixed.mp y.2).2 g hgN
      · rintro rfl
        refine ⟨fun a => Iff.rfl, fun a _ => ?_⟩
        simp
    have hFT : F ≤ TT p K l S := by
      show F ≤ twT (kk p K) (LL p K) (HE.Cl K) l (SL p K S)
      unfold twT
      exact le_iSup_of_le (⟨F, inferInstance, inferInstance, hdeg, hun⟩ :
        {E : IntermediateField (LL p K) (HE.Cl K) // FiniteDimensional (LL p K) E ∧
          IsGalois (LL p K) E ∧ (∃ a : ℕ, Module.finrank (LL p K) E = l ^ a) ∧
          twUnramOff (kk p K) (LL p K) (HE.Cl K) (SL p K S) E}) le_rfl
    have hσN : σL ∈ N := hfix σL (fun x hx => hσ ⟨x, hFT hx⟩)
    have := hNint σL hσN
    rw [hres] at this
    exact this
  apply Units.ext
  rw [Units.val_one]
  ext i j
  exact sub_eq_zero.mp (hZ l E _ (fun c => key c i j))

end InertiaKernelSplit
end G
end PadicSections
