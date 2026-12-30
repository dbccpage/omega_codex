import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenImage.ConditionalStatement

noncomputable section

namespace PadicSections
namespace G

def OpenImageHypotheses : Prop :=
  InertialPairOfNontrivialImage ∧ InertialPairUniqueUpToInertia ∧ InertialPairEquivariant ∧ InertiaImageInertialAtConjugate ∧ UnpairedPointSubsingleton ∧ InertialPairFiberFinite ∧ UnramifiedDegreeLeFiberCardAddOne ∧
    WeakChebotarevFunctionField ∧ LocalFieldExtensionStatement ∧ UnramifiedRankTwoRepExists ∧ FiniteFieldElementStatement

def OpenImageFinitePart : Prop :=
  OpenImageHypotheses →
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a →
  ∀ T : Finset (HE.Cl (RatFunc (ZMod p))),
    (∀ t ∈ T, t ≠ 0 ∧ t ∈ HE.kz (F := ZMod p) p) →
    ∃ L : IntermediateField (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p))),
      L ≤ MaximalSolvablePrimeToPExtension (F := ZMod p) p (T : Set _) ∧ FiniteDimensional (RatFunc (ZMod p)) L ∧
      ∀ s : HE.GK (RatFunc (ZMod p)), (∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, s x = x) →
        (∀ x ∈ L, s x = x) → ∀ x ∈ MaximalSolvablePrimeToPExtension (F := ZMod p) p (T : Set _),
          (∀ g ∈ HE.barPart (K := K') p ⊤, th g x = x) → s x = x

def OpenImageGaloisPart : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K' : Type) [Field K'] (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))),
    Continuous th →
    (∀ g : HE.GK K', (∀ c ∈ HE.kSet (K := K') p, g c = c) →
      ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, th g c = c) →
  ∀ T : Finset (HE.Cl (RatFunc (ZMod p))),
    (∀ t ∈ T, t ≠ 0 ∧ t ∈ HE.kz (F := ZMod p) p) →
    ∀ s : HE.GK (RatFunc (ZMod p)), (∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, s x = x) →
      (∀ x ∈ MaximalSolvablePrimeToPExtension (F := ZMod p) p (T : Set _),
        (∀ g ∈ HE.barPart (K := K') p ⊤, th g x = x) → s x = x) →
      ∃ g ∈ HE.barPart (K := K') p ⊤, ∀ x ∈ MaximalSolvablePrimeToPExtension (F := ZMod p) p (T : Set _), th g x = s x

def OpenImageInertiaPart : Prop :=
  OpenImageHypotheses →
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a →
  ∀ T : Finset (HE.Cl (RatFunc (ZMod p))),
    (∀ t ∈ T, t ≠ 0 ∧ t ∈ HE.kz (F := ZMod p) p) →
    ∃ S : Set (ValuationSubring K'), S.Finite ∧ ∀ w : ValuationSubring (HE.Cl K'), w ≠ ⊤ →
      HE.below w ∉ S → ∀ g, HE.InertAt g w →
        ∀ x ∈ MaximalSolvablePrimeToPExtension (F := ZMod p) p (T : Set _), th g x = x

theorem conditionalOpenImage_of_finite_galois_inertia (hF : OpenImageFinitePart) (hG : OpenImageGaloisPart) (hI : OpenImageInertiaPart) :
    ConditionalOpenImage := by
  intro h1a h1b h1c h1d h3 h4 h5 hC hN hH h0 p l _ hl hpl F K' _ _ _ _ _ hK th a hin T hT
  have hctx : OpenImageHypotheses := ⟨h1a, h1b, h1c, h1d, h3, h4, h5, hC, hN, hH, h0⟩
  refine ⟨?_, hI hctx p l hl hpl F K' hK th a hin T hT⟩
  obtain ⟨L, hLM, hLf, hLs⟩ := hF hctx p l hl hpl F K' hK th a hin T hT
  refine ⟨L, hLM, hLf, fun s hs hsL => ?_⟩
  exact hG p K' th hin.cont (fun g hg => (hin.ker g).mpr hg) T hT s hs (hLs s hs hsL)

end G
end PadicSections
