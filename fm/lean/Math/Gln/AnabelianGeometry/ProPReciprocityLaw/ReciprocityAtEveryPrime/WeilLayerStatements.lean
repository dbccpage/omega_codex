import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.NodesAndBigMonodromy
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.Defs

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic

open Filter Topology AnabelianReciprocityLaw ProP.Count

open Eigenforms (Automorphism InInertia IsBig IsNodal memberMatrix HasNode)

structure IsWeil {K : Type} [Field K] [NumberField K] (p g : ℕ) [Fact p.Prime] (X : Extension K) : Prop where
  genus : 2 ≤ g
  surface : IsProSurfaceGroup p g X.Δ
  unmarked : X.cuspGroups = ∅
  layers : HasWeilLayers p X

variable (p : ℕ) [Fact p.Prime]

def CurveOfNoNode : Prop :=
  ∀ (g : ℕ) (K : Type) [Field K] [NumberField K] (X : Extension K) (ι : AlgebraicClosure K →+* PadicAlgCl p),
    IsWeil p g X → ¬HasNode X ι → ∃ Y : Curve p (PadicAlgCl p) X.Δ, (Marking.id X).Induces ι (localGalois p) Y.aut

def NodeSplitsMembers : Prop :=
  ∀ (g : ℕ) (K : Type) [Field K] [NumberField K] (X : Extension K) (ι : AlgebraicClosure K →+* PadicAlgCl p)
    (Ψ : Automorphism p → MulAut X.Δ), IsWeil p g X → (Marking.id X).Induces ι (globalGalois _) Ψ → HasNode X ι →
    ∃ᶠ V : OpenNormalSubgroup X.Δ in atBot, ∃ᶠ t in generic p V.toSubgroup,
      ∀ (r : ℕ) (b : Module.Basis (Fin r) (PadicAlgCl p) (Member t)), IsNodal (memberMatrix b Ψ)

def MembersAreBig : Prop :=
  ∀ (g : ℕ) (K : Type) [Field K] [NumberField K] (X : Extension K) (ι : AlgebraicClosure K →+* PadicAlgCl p)
    (Ψ : Automorphism p → MulAut X.Δ), IsWeil p g X → (Marking.id X).Induces ι (globalGalois _) Ψ →
    ∀ᶠ V : OpenNormalSubgroup X.Δ in atBot, ∃ (r : ℕ) (τ : Automorphism p), 2 ≤ r ∧ InInertia τ ∧
      ∀ e, ∀ᶠ t in generic p V.toSubgroup, ∃ b : Module.Basis (Fin r) (PadicAlgCl p) (Member t),
        IsBig (memberMatrix b Ψ) τ e

def BigMembersAreNotNodal : Prop :=
  ∀ r, 2 ≤ r → ∃ e, ∀ (g : ℕ) (K : Type) [Field K] [NumberField K] (X : Extension K)
    (ι : AlgebraicClosure K →+* PadicAlgCl p) (Ψ : Automorphism p → MulAut X.Δ) (V : OpenNormalSubgroup X.Δ)
    (t : Character p V.toSubgroup) (b : Module.Basis (Fin r) (PadicAlgCl p) (Member t)) (τ : Automorphism p),
    IsWeil p g X → (Marking.id X).Induces ι (globalGalois _) Ψ → IsOpen (t.ker : Set V.toSubgroup) →
    InInertia τ → IsBig (memberMatrix b Ψ) τ e → ¬IsNodal (memberMatrix b Ψ)

def WeilMembersAreParts : Prop :=
  ∀ (g : ℕ) (K : Type) [Field K] [NumberField K] (X : Extension K) (ι : AlgebraicClosure K →+* PadicAlgCl p)
    (Ψ : Automorphism p → MulAut X.Δ) (V : OpenNormalSubgroup X.Δ) (t : Character p V.toSubgroup)
    (j : PadicAlgCl p →+* ℂ), IsWeil p g X → (Marking.id X).Induces ι (globalGalois _) Ψ →
    IsOpen (t.ker : Set V.toSubgroup) → 0 < Module.finrank (PadicAlgCl p) (Member t) →
    ActsIrreducibly t (globalGalois _) (restrictAut V.toSubgroup ∘ Ψ) →
    Nonempty (Motives.Part j ∅ fun σ => memberAction t (restrictAut V.toSubgroup (Ψ σ)))

def CurveOfLocalCurve : Prop :=
  ∀ (g : ℕ) (K : Type) [Field K] [NumberField K] (X : Extension K) (ι : AlgebraicClosure K →+* PadicAlgCl p)
    (Y : Curve p (PadicAlgCl p) X.Δ), IsWeil p g X → (Marking.id X).Induces ι (localGalois p) Y.aut → IsCurve p X

end MainClauses.AnabelianReciprocity.ProP.Dyadic
