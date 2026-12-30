import Mathlib

namespace PadicSections.G.HR

open Polynomial

variable {k : Type} [Field k]

noncomputable def polyResidueReduction (O : ValuationSubring k) (f : Polynomial O) :
    Polynomial (IsLocalRing.ResidueField O) :=
  f.map (IsLocalRing.residue O)

noncomputable def polyEmbedRatFunc (O : ValuationSubring k) (f : Polynomial O) : RatFunc k :=
  algebraMap (Polynomial k) (RatFunc k) (f.map (algebraMap O k))

def gaussFractionSet (O : ValuationSubring k) : Set (RatFunc k) :=
  {h | ∃ f g : Polynomial O, polyResidueReduction O g ≠ 0 ∧ h = polyEmbedRatFunc O f / polyEmbedRatFunc O g}

def projLineLocalRing {F : Type} [Field F] : Option F → Set (RatFunc F)
  | some a => {r | ∃ p q : Polynomial F, q.eval a ≠ 0 ∧
      r = algebraMap (Polynomial F) (RatFunc F) p / algebraMap (Polynomial F) (RatFunc F) q}
  | none => {r | r = 0 ∨ r.intDegree ≤ 0}

noncomputable def projLineLocalParameter (O : ValuationSubring k) :
    Option (IsLocalRing.ResidueField O) → O → RatFunc k
  | some _, a => RatFunc.X - algebraMap k (RatFunc k) (a : k)
  | none, _ => (RatFunc.X)⁻¹

def gaussSetIsValuationRing (O : ValuationSubring k) : Prop :=
  ∃ G : ValuationSubring (RatFunc k),
    (G : Set (RatFunc k)) = gaussFractionSet O ∧
    ∃ e : IsLocalRing.ResidueField G ≃+* RatFunc (IsLocalRing.ResidueField O),
      (∀ (f : Polynomial O) (hf : polyEmbedRatFunc O f ∈ G),
        e (IsLocalRing.residue G ⟨_, hf⟩) =
          algebraMap (Polynomial _) (RatFunc _) (polyResidueReduction O f)) ∧
      (∀ h : RatFunc k, h ≠ 0 → ∃ c : k, ∃ u : G.unitGroup,
        h = algebraMap k (RatFunc k) c * ((u : (RatFunc k)ˣ) : RatFunc k)) ∧
      ∀ x : Option (IsLocalRing.ResidueField O),
        ∃ V : ValuationSubring (RatFunc k),
          (V : Set (RatFunc k)) =
            {h | ∃ hG : h ∈ G, e (IsLocalRing.residue G ⟨h, hG⟩) ∈ projLineLocalRing x} ∧
          (∃ e' : IsLocalRing.ResidueField V ≃+* IsLocalRing.ResidueField O,
            ∀ (c : O) (hc : algebraMap k (RatFunc k) (c : k) ∈ V),
              e' (IsLocalRing.residue V ⟨_, hc⟩) = IsLocalRing.residue O c) ∧
          ∀ a : O, (∀ b, x = some b → IsLocalRing.residue O a = b) →
            ∀ h : RatFunc k, h ≠ 0 → ∃ c : k, ∃ i : ℤ, ∃ u : V.unitGroup,
              h = algebraMap k (RatFunc k) c * projLineLocalParameter O x a ^ i *
                ((u : (RatFunc k)ˣ) : RatFunc k)

def gaussSetIsValuationRingAll : Prop :=
  ∀ (k : Type) [Field k] (O : ValuationSubring k), gaussSetIsValuationRing O

end PadicSections.G.HR
