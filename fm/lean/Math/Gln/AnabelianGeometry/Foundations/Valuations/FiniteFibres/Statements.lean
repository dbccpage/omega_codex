import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProjectiveLineHomomorphism.PointCounts
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.MobiusCoordinateStatement

noncomputable section

namespace PadicSections
namespace G

def TraceSqDivDet {E : Type} [Field E] (x : Matrix.GeneralLinearGroup (Fin 2) E) : E :=
  (Matrix.trace (x : Matrix (Fin 2) (Fin 2) E)) ^ 2 / Matrix.det (x : Matrix (Fin 2) (Fin 2) E)

def HasPositiveFrobeniusDegree (p : ℕ) [Fact p.Prime] (h : HE.GK (RatFunc (ZMod p)))
    (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))) : Prop :=
  (∀ x, h x ∈ W ↔ x ∈ W) ∧ ∃ d m : ℕ, 1 ≤ d ∧ 1 ≤ m ∧
    ∀ x ∈ W, W.valuation ((h ^ d) x - x ^ (p ^ m)) < 1

def TraceSqDivDetIntegralIffOfPowEq : Prop :=
  ∀ (E : Type) [Field E] (ι : AlgebraicClosure ℚ →+* AlgebraicClosure E)
    (PP : ValuationSubring (AlgebraicClosure ℚ)) (x y : Matrix.GeneralLinearGroup (Fin 2) E)
    (k k' : ℕ), 1 ≤ k → 1 ≤ k' → x ^ k = y ^ k' →
    (HE.IsAlgebraicIntegralAt ι PP (TraceSqDivDet x) ↔ HE.IsAlgebraicIntegralAt ι PP (TraceSqDivDet y))

def ExistsValuationSubringOverPrime : Prop :=
  ∀ p : ℕ, p.Prime → ∃ PP : ValuationSubring (AlgebraicClosure ℚ),
    PP.valuation (p : AlgebraicClosure ℚ) < 1

def NoHitOverTrivialValuation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K' : Type) [Field K'] (th : HE.GK K' →* HE.GK (RatFunc (ZMod p)))
    (r : ℕ) (s : ValuationSubring (HE.Cl K')) (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))),
    IsInertialPair p th r s W → W.comap (HE.kz (F := ZMod p) p).val.toRingHom ≠ ⊤

def ExistsHitOverOtherPoint : Prop :=
  InertialPairOfNontrivialImage →
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → ∀ w : ValuationSubring (HE.kz (F := ZMod p) p),
    ∃ (r : ℕ) (s : ValuationSubring (HE.Cl K')) (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))),
      r.Prime ∧ r ≠ p ∧ IsInertialPair p th r s W ∧ W.comap (HE.kz (F := ZMod p) p).val.toRingHom ≠ w

def TwoPointSeparatingRepresentation : Prop :=
  UnramifiedRankTwoRepExists → MoebiusCoordinateClosure → AlgebraicClosureTransport →
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime], l ≠ p →
  ∀ (PP : ValuationSubring (AlgebraicClosure ℚ)), PP.valuation (p : AlgebraicClosure ℚ) < 1 →
  ∀ w₀ w₁ : ValuationSubring (HE.kz (F := ZMod p) p), w₀ ≠ ⊤ → w₁ ≠ ⊤ → w₀ ≠ w₁ →
  ∃ H : Subgroup (HE.GK (RatFunc (ZMod p))), IsOpen (H : Set (HE.GK (RatFunc (ZMod p)))) ∧
  ∃ (E : Type) (_ : Field E) (_ : Algebra ℚ_[l] E) (_ : FiniteDimensional ℚ_[l] E)
    (_ : TopologicalSpace E) (_ : IsModuleTopology ℚ_[l] E)
    (ι : AlgebraicClosure ℚ →+* AlgebraicClosure E) (V : H →* Matrix.GeneralLinearGroup (Fin 2) E),
    (∀ i j, Continuous fun g => (V g : Matrix (Fin 2) (Fin 2) E) i j) ∧
    (∀ (g : H) (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))), W ≠ ⊤ →
      HE.InertAt (g : HE.GK (RatFunc (ZMod p))) W → V g = 1) ∧
    (∀ g i j, HE.InPrimeSqIntegralClosure l ((V g : Matrix (Fin 2) (Fin 2) E) i j - (1 : Matrix (Fin 2) (Fin 2) E) i j)) ∧
    (∀ W : ValuationSubring (HE.Cl (RatFunc (ZMod p))),
      W.comap (HE.kz (F := ZMod p) p).val.toRingHom = w₀ → ∀ τ h : H,
      HasPositiveFrobeniusDegree p h (HE.act (τ : HE.GK (RatFunc (ZMod p))) W) → HE.IsAlgebraicIntegralAt ι PP (TraceSqDivDet (V h))) ∧
    (∀ W : ValuationSubring (HE.Cl (RatFunc (ZMod p))),
      W.comap (HE.kz (F := ZMod p) p).val.toRingHom = w₁ → ∀ τ h : H,
      HasPositiveFrobeniusDegree p h (HE.act (τ : HE.GK (RatFunc (ZMod p))) W) → ¬ HE.IsAlgebraicIntegralAt ι PP (TraceSqDivDet (V h)))

def RepresentationPullback : Prop :=
  InertialPairOfNontrivialImage → InertiaImageInertialAtConjugate → AlgebraicClosureTransport →
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime], p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a →
  ∀ (H : Subgroup (HE.GK (RatFunc (ZMod p)))), IsOpen (H : Set (HE.GK (RatFunc (ZMod p)))) →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (V : H →* Matrix.GeneralLinearGroup (Fin 2) E),
    (∀ i j, Continuous fun g => (V g : Matrix (Fin 2) (Fin 2) E) i j) →
    (∀ (g : H) (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))), W ≠ ⊤ →
      HE.InertAt (g : HE.GK (RatFunc (ZMod p))) W → V g = 1) →
    (∀ g i j, HE.InPrimeSqIntegralClosure l ((V g : Matrix (Fin 2) (Fin 2) E) i j - (1 : Matrix (Fin 2) (Fin 2) E) i j)) →
  ∃ (ka Dd : Type) (_ : Field ka) (_ : Finite ka) (_ : CharP ka p) (_ : Field Dd) (_ : Algebra ka Dd),
    B.IsFunField ka Dd ∧ ∃ WW : HE.GK Dd →* Matrix.GeneralLinearGroup (Fin 2) E, HE.Unram WW ∧
    ∃ fp : ValuationSubring (HE.Cl K') → ValuationSubring Dd,
      (∀ v, {V : ValuationSubring (ConstantFieldCompositum₂ p (K' := K')) | ∃ s : ValuationSubring (HE.Cl K'),
        s.comap (ConstantFieldCompositum₂ p (K' := K')).val.toRingHom = V ∧ fp s = v}.Finite) ∧
      ∀ (r : ℕ) (s : ValuationSubring (HE.Cl K')) (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))),
        r.Prime → r ≠ p → IsInertialPair p th r s W →
        fp s ≠ ⊤ ∧ (∃ w' : ValuationSubring (HE.Cl Dd), HE.below w' = fp s ∧ ∃ g, HE.FrobAt g w') ∧
        ∀ w' : ValuationSubring (HE.Cl Dd), HE.below w' = fp s → ∀ g, HE.FrobAt g w' →
          ∃ τ h : H, HasPositiveFrobeniusDegree p h (HE.act (τ : HE.GK (RatFunc (ZMod p))) W) ∧
            ∃ k k' : ℕ, 1 ≤ k ∧ 1 ≤ k' ∧ WW g ^ k = V h ^ k'

theorem below_top_eq_top {K : Type} [Field K] : HE.below (⊤ : ValuationSubring (HE.Cl K)) = ⊤ := by
  ext x; simp [HE.below, ValuationSubring.mem_comap]

theorem inertialPairFiberFinite_of_parts (hPow : TraceSqDivDetIntegralIffOfPowEq) (hPP : ExistsValuationSubringOverPrime) (hNt : NoHitOverTrivialValuation)
    (hOth : ExistsHitOverOtherPoint) (hHc : TwoPointSeparatingRepresentation) (hSourceGaloisDataForLargePrimes : RepresentationPullback) (h1a : InertialPairOfNontrivialImage)
    (h1d : InertiaImageInertialAtConjugate) (hCo : MoebiusCoordinateClosure) (hTr : AlgebraicClosureTransport) : InertialPairFiberFinite := by
  intro hNP hHH p l _ hl hpl F K' _ _ _ _ _ hK th a hin w
  have : Fact l.Prime := ⟨hl⟩
  by_contra hinf
  obtain ⟨V0, hV0⟩ := Set.Infinite.nonempty hinf
  obtain ⟨r0, s0, W0, -, -, hh0, -, hW0⟩ := hV0
  have hw : w ≠ ⊤ := hW0 ▸ hNt p K' th r0 s0 W0 hh0
  obtain ⟨r1, s1, W1, hr1, hr1p, hh1, hW1⟩ := hOth h1a p l hl hpl F K' hK th a hin w
  have hw1 := hNt p K' th r1 s1 W1 hh1
  obtain ⟨PP, hPPv⟩ := hPP p (Fact.out)
  obtain ⟨H, hHo, E, _, _, _, _, _, ι, V, hVc, hVi, hVl, h0, h1⟩ :=
    hHc hHH hCo hTr p l (Ne.symm hpl) PP hPPv w _ hw hw1 (Ne.symm hW1)
  obtain ⟨ka, Dd, _, _, _, _, _, hDd, WW, hWW, fp, exists_place_above₆, hloc⟩ :=
    hSourceGaloisDataForLargePrimes h1a h1d hTr p l hpl F K' hK th a hin H hHo E V hVc hVi hVl
  let T : Set (ValuationSubring Dd) := {v | ∃ (r : ℕ) (s : ValuationSubring (HE.Cl K'))
    (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))), r.Prime ∧ r ≠ p ∧ IsInertialPair p th r s W ∧
      W.comap (HE.kz (F := ZMod p) p).val.toRingHom = w ∧ fp s = v}
  have hTinf : T.Infinite := by
    intro hTfin
    apply hinf
    refine (hTfin.biUnion (fun v _ => exists_place_above₆ v)).subset ?_
    rintro V ⟨r, s, W, hr, hrp, hh, hsV, hWw⟩
    exact Set.mem_biUnion (x := fp s) ⟨r, s, W, hr, hrp, hh, hWw, rfl⟩ ⟨s, hsV, rfl⟩
  have hsub : T ⊆ {s : ValuationSubring Dd | s ≠ ⊤ ∧ ∀ w' : ValuationSubring (HE.Cl Dd),
      HE.below w' = s → ∀ g, HE.FrobAt g w' → HE.IsAlgebraicIntegralAt ι PP (HE.tau WW g)} := by
    rintro v ⟨r, s, W, hr, hrp, hh, hWw, rfl⟩
    obtain ⟨hne, -, hl'⟩ := hloc r s W hr hrp hh
    refine ⟨hne, fun w' hw' g hg => ?_⟩
    obtain ⟨τ, h, hpos, k, k', hk, hk', heq⟩ := hl' w' hw' g hg
    exact (hPow E ι PP (WW g) (V h) k k' hk hk' heq).2 (h0 W hWw τ h hpos)
  have key := hNP l p (Fact.out) (Ne.symm hpl) E ι PP hPPv ka Dd hDd WW hWW (hTinf.mono hsub)
  obtain ⟨hne, ⟨w', hw', g, hg⟩, hl1⟩ := hloc r1 s1 W1 hr1 hr1p hh1
  have hw'ne : w' ≠ ⊤ := by
    rintro rfl
    exact hne (hw' ▸ below_top_eq_top)
  obtain ⟨τ, h, hpos, k, k', hk, hk', heq⟩ := hl1 w' hw' g hg
  exact h1 W1 rfl τ h hpos ((hPow E ι PP (WW g) (V h) k k' hk hk' heq).1 (key w' hw'ne g hg))

end G
end PadicSections
