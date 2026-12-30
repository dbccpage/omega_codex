import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.GoodReduction.DefectlessStatements

noncomputable section

namespace PadicSections
namespace G
namespace K

open PadicSections.K

open B V

def PlaceMultipleDivisor₂ {K L : Type} [Field K] [Field L] [Algebra K L] (V : HPlace K L) (n : ℕ) :
    HDiv K L :=
  Finsupp.single V (n : ℤ)

def KeyIntegralFunctionReduction {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F]
    [Algebra E F] {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) (V : HPlace E F) : Prop :=
  ∃ (W0 : HPlace (IsLocalRing.ResidueField O) Fb) (N0 : ℕ),
    (∀ N, N0 ≤ N → ∀ f ∈ LSp (PlaceMultipleDivisor₂ V N), f ∈ G.A →
      G.red f ∈ LSp (PlaceMultipleDivisor₂ W0 N)) ∧
    ∃ f ∈ LSp (PlaceMultipleDivisor₂ V N0), f ∈ G.A ∧ G.red f ∉ W0.1

def RPlaceCut_KeyG : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1G E O → ∀ G : GoodRed E O F Fb, G.NoDefect → ∀ V : HPlace E F, KeyIntegralFunctionReduction G V

def RegularOffPlaceMemRiemannRoch : Prop :=
  ∀ (K L : Type) [Field K] [IsAlgClosed K] [Field L] [Algebra K L], IsFunField K L →
    ∀ (V : HPlace K L) (f : L), (∀ V' : HPlace K L, V' ≠ V → f ∈ V'.1) →
      ∃ m : ℕ, f ∈ LSp (PlaceMultipleDivisor₂ V m)

def RiemannRochRegularOffPlace : Prop :=
  ∀ (K L : Type) [Field K] [IsAlgClosed K] [Field L] [Algebra K L], IsFunField K L →
    ∀ (V : HPlace K L) (n : ℕ) (f : L), f ∈ LSp (PlaceMultipleDivisor₂ V n) →
      ∀ V' : HPlace K L, V' ≠ V → f ∈ V'.1

def RiemannRochPowerMono : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (V : HPlace K L) (m m' j : ℕ) (f : L),
    m ≤ m' → f ∈ LSp (PlaceMultipleDivisor₂ V m) → f ^ j ∈ LSp (PlaceMultipleDivisor₂ V (j * m'))

def PlacesDegreeOneOverAlgClosed : Prop :=
  ∀ (K L : Type) [Field K] [IsAlgClosed K] [Field L] [Algebra K L], IsFunField K L →
    ∀ W : HPlace K L, W.deg = 1

theorem mem_valuationSubring_of_pow_succ_mem {L : Type} [Field L] (Vs : ValuationSubring L) {x : L} {n : ℕ}
    (h : x ^ (n + 1) ∈ Vs) : x ∈ Vs := by
  rw [← Vs.valuation_le_one_iff] at h ⊢
  rw [map_pow] at h
  by_contra hx
  push_neg at hx
  exact absurd h (not_le.2 (one_lt_pow' hx (Nat.succ_ne_zero n)))

theorem reductionOfPlaces_of_regularity (hK : RPlaceCut_KeyG) (hR : RegularOffPlaceMemRiemannRoch) (hO : RiemannRochRegularOffPlace)
    (hP : RiemannRochPowerMono) (hD : PlacesDegreeOneOverAlgClosed) : Api_RedPlace5G.{0} := by
  intro E _ O F _ _ Fb _ _ hc _ G hG V _
  have hkc : IsAlgClosed (IsLocalRing.ResidueField O) := hc.2.2.2.1
  have hEc : IsAlgClosed E := hc.1
  obtain ⟨W0, N0, hin, f0, hf0L, hf0A, hf0W⟩ := hK E O F Fb hc G hG V
  have hU : ∀ W, G.RedAt V W → W = W0 := by
    rintro W ⟨f, hfA, hfoff, hfW⟩
    by_contra hne
    obtain ⟨m, hm⟩ := hR E F G.fun_F V f hfoff
    have hpow := hP E F V m (max m 1) (N0 + 1) f (le_max_left _ _) hm
    have hN : N0 ≤ (N0 + 1) * max m 1 := by
      have : 1 ≤ max m 1 := le_max_right _ _
      nlinarith
    have hred := hin _ hN _ hpow (G.A.pow_mem hfA _)
    have hjW := hO _ Fb G.isFunField_reduction W0 _ _ hred W hne
    have hrp : G.red (f ^ (N0 + 1)) = G.red f ^ (N0 + 1) := by
      rw [Defs_red_mem G (G.A.pow_mem hfA _), Defs_red_mem G hfA, ← map_pow]; rfl
    rw [hrp] at hjW
    exact hfW (mem_valuationSubring_of_pow_succ_mem W.1 hjW)
  refine ⟨⟨W0, ⟨f0, hf0A, hO E F G.fun_F V N0 f0 hf0L, hf0W⟩, hD _ Fb G.isFunField_reduction W0⟩, ?_⟩
  intro W W' hW hW'
  rw [hU W hW, hU W' hW']
